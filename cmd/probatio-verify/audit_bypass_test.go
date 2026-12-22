package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func replaceRegexOnce(t *testing.T, path, pattern, repl string) {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	re := regexp.MustCompile(pattern)
	loc := re.FindIndex(raw)
	if loc == nil {
		t.Fatalf("pattern %q not found in %s:\n%s", pattern, path, string(raw))
	}
	out := re.ReplaceAllStringFunc(string(raw), func(m string) string {
		if loc == nil {
			return m
		}
		loc = nil
		return re.ReplaceAllString(m, repl)
	})
	if err := os.WriteFile(path, []byte(out), 0o644); err != nil {
		t.Fatal(err)
	}
}

func TestAuditBypassHardening(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	// Base module containing string union, int union, pattern type, parameterized tag, bare tag, fn, and flow.
	baseSrc := `
type Mode = "ai_search" | "web"
type Code = 1 | 2
type Label = string where pattern("^[a-z]+$")

schema Cfg @ "cfg.json" {
  ok: string
}

tag Bare
tag Bound(item: Label)

extern pure fn strings.ToUpper(s: string) -> string as toUpper

fn pickMode(m: Mode, fallback: Label, alt: Label) -> Label {
  return match m {
    "ai_search" => fallback,
    "web" => alt,
  }
}

fn pickCode(c: Code, a: Label, b: Label) -> Label {
  return match c {
    1 => a,
    2 => b,
  }
}

fn helper(x: int) -> int {
  return x
}

flow producer(x: Label) -> Result<string, Error>
  read Cfg.ok
  produces Bare, Bound(x)
{
  let v = Cfg.ok.get()?
  return Ok(toUpper(v))
}

flow consumer(x: Label) -> Result<Unit, Error>
  requires Bare, Bound(x)
{
  let _ = x
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error>
  read Cfg.ok
{
  let a = Label.parse("alpha")?
  let b = Label.parse("beta")?
  let m = Mode.parse("web")?
  let c = Code.parse(1)?
  let _ = pickMode(m, a, b)
  let _ = pickCode(c, a, b)
  let _ = helper(1)
  let _ = producer(a)?
  consumer(a)?
  return Ok(unit())
}
`
	baseMod, baseManifest := emitInlineSource(t, compiler, baseSrc)
	if rep := verifyModule(baseMod, baseManifest); rep.Verdict != "PASS" {
		t.Fatalf("expected baseline PASS, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
	}

	// P1: --waivers without --purity-lock fails closed.
	t.Run("P1_WaiversWithoutLock", func(t *testing.T) {
		wPath := filepath.Join(t.TempDir(), "waivers.json")
		if err := os.WriteFile(wPath, []byte(`{"version":1,"waivers":[]}`), 0o644); err != nil {
			t.Fatal(err)
		}
		rep := verifyModuleWithConfig(baseMod, baseManifest, "", wPath)
		if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "WAIVERS_WITHOUT_LOCK") {
			t.Fatalf("expected FAIL/WAIVERS_WITHOUT_LOCK, got %s %+v", rep.Verdict, rep.Findings)
		}
	})

	// P1: --purity-lock does not fall through to knownPureStdlib when lockOK == false.
	t.Run("P1_PurityLockNoFallthroughToKnownPure", func(t *testing.T) {
		lockPath := filepath.Join(t.TempDir(), "utf8.lock.json")
		if out, err := exec.Command(compiler, "scan-purity", "--pkg", "unicode/utf8", "--out", lockPath).CombinedOutput(); err != nil {
			t.Fatalf("scan-purity failed: %v\n%s", err, out)
		}
		// strings.ToUpper is in knownPureStdlib but absent from utf8.lock.json -> FAIL/PURITY_LOCK_REJECTED.
		rep := verifyModuleWithOptions(baseMod, baseManifest, lockPath)
		if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "PURITY_LOCK_REJECTED") {
			t.Fatalf("expected FAIL/PURITY_LOCK_REJECTED, got %s %+v", rep.Verdict, rep.Findings)
		}
	})

	// P1: loadWaiversStrict rejects missing/null read_only_params and accepts explicit [].
	t.Run("P1_LoadWaiversStrict", func(t *testing.T) {
		digest := strings.Repeat("a", 64)
		writeW := func(body string) string {
			p := filepath.Join(t.TempDir(), "w.json")
			if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
				t.Fatal(err)
			}
			return p
		}
		missing := writeW(`{"version":1,"waivers":[{"symbol":"x.F","go_version":"go1.27.5","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","file_sha256":{"a.go":"` + digest + `"},"justification":"ok"}]}`)
		if _, err := loadWaiversStrict(missing); err == nil {
			t.Errorf("expected error for missing read_only_params")
		}
		nullRO := writeW(`{"version":1,"waivers":[{"symbol":"x.F","go_version":"go1.27.5","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","read_only_params":null,"file_sha256":{"a.go":"` + digest + `"},"justification":"ok"}]}`)
		if _, err := loadWaiversStrict(nullRO); err == nil {
			t.Errorf("expected error for null read_only_params")
		}
		emptyRO := writeW(`{"version":1,"waivers":[{"symbol":"x.F","go_version":"go1.27.5","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","read_only_params":[],"file_sha256":{"a.go":"` + digest + `"},"justification":"ok"}]}`)
		wm, err := loadWaiversStrict(emptyRO)
		if err != nil {
			t.Fatalf("expected explicit [] accepted, got %v", err)
		}
		if wm["x.F"][0].ReadOnlyParams == nil {
			t.Errorf("expected non-nil empty ReadOnlyParams slice")
		}
	})

	// V1: toolchain directive, malformed go directive, legacy tab +build, tab //export, >64KB long lines.
	t.Run("V1_GoModAndDirectives", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			file string
			add  string
			code string
		}{
			{"toolchain", "go.mod", "\ntoolchain go1.27.5\n", "GOMOD_EXTERNAL_DIRECTIVE"},
			{"malformed_go", "go.mod", "\ngo 1.27 extra\n", "GOMOD_INVALID"},
			{"legacy_tab_build", "main.go", "//\t+build linux\n", "FORBIDDEN_DIRECTIVE"},
			{"legacy_bare_build", "main.go", "//   +build\n", "FORBIDDEN_DIRECTIVE"},
			{"export_tab", "main.go", "//export\tLeak\n", "FORBIDDEN_DIRECTIVE"},
			{"long_line_before_directive", "main.go", "// " + strings.Repeat("a", 5*1024*1024) + "\n//go:noinline\n", "FORBIDDEN_DIRECTIVE"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				mod := cloneModDir(t, baseMod)
				target := filepath.Join(mod, tc.file)
				orig, err := os.ReadFile(target)
				if err != nil {
					t.Fatal(err)
				}
				var updated string
				if tc.file == "go.mod" {
					updated = string(orig) + tc.add
				} else {
					updated = tc.add + string(orig)
				}
				if err := os.WriteFile(target, []byte(updated), 0o644); err != nil {
					t.Fatal(err)
				}
				rep := verifyModule(mod, baseManifest)
				if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", tc.code) {
					t.Fatalf("expected FAIL/%s, got %s %+v", tc.code, rep.Verdict, rep.Findings)
				}
			})
		}
	})

	// V2: package-local wf_* used as a first-class func value.
	t.Run("V2_FirstClassFuncValue", func(t *testing.T) {
		mod := cloneModDir(t, baseMod)
		replaceRegexOnce(t, filepath.Join(mod, "main.go"),
			`(func wf_helper\((wv_x_\d+) int64\) int64 \{)`,
			"$1\n\t_fn := wf_helper\n\t_ = _fn")
		rep := verifyModule(mod, baseManifest)
		if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "UNSAFE_FUNC_VALUE") {
			t.Fatalf("expected FAIL/UNSAFE_FUNC_VALUE, got %s %+v", rep.Verdict, rep.Findings)
		}
	})

	// V3: recursive uninitialized var, new, make, CompositeLit, non-exhaustive _wt_mr_, read-before-assign _wt_mr_, bad Assert*.
	t.Run("V3_InstantiationsAndAsserts", func(t *testing.T) {
		bodyCases := []struct {
			name   string
			inject string
		}{
			{"uninit_var_probatio", "var forged sealed.Probatio_Label; _ = forged"},
			{"uninit_var_array", "var forged [1]sealed.Probatio_Label; _ = forged"},
			{"uninit_var_struct", "var forged struct{ l sealed.Probatio_Label }; _ = forged"},
			{"new_wrapped_probatio", "forged := new(struct{ l sealed.Probatio_Label }); _ = forged"},
			{"make_slice_probatio", "forged := make([]sealed.Probatio_Label, 1); _ = forged"},
			{"make_map_tag_wrong_name", "forged := make(map[string]sealed.Tag_Bare); _ = forged"},
			{"complit_slice_probatio", "forged := []sealed.Probatio_Label{}; _ = forged"},
			{"complit_result_probatio", "forged := rt.Result[sealed.Probatio_Label]{}; _ = forged"},
			{"newmap_tag_forbidden", "forged := rt.NewMap[sealed.Tag_Bare](map[string]sealed.Tag_Bare{}); _ = forged"},
			{"uninit_eres_missing_else", "var _wt_eres_99 rt.Result[sealed.Probatio_Label]\n\tif true { _wt_eres_99 = rt.Err[sealed.Probatio_Label](\"x\") }\n\t_ = _wt_eres_99"},
			{"uninit_ores_non_some", "var _wt_ores_99 rt.Option[sealed.Probatio_Label]\n\tif true { _wt_ores_99 = rt.None[sealed.Probatio_Label]() }\n\t_ = _wt_ores_99"},
			{"uninit_mr_non_exhaustive", "var _wt_mr_99 sealed.Probatio_Label\n\tswitch {\n\tcase wv_x_param == 1:\n\t\t_wt_mr_99 = sealed.Must_Label(\"a\")\n\t}\n\t_ = _wt_mr_99"},
			{"uninit_mr_read_before_assign", "var _wt_mr_99 sealed.Probatio_Label\n\tswitch {\n\tdefault:\n\t\t_ = _wt_mr_99\n\t\t_wt_mr_99 = sealed.Must_Label(\"a\")\n\t}\n\t_ = _wt_mr_99"},
		}
		for _, tc := range bodyCases {
			t.Run(tc.name, func(t *testing.T) {
				mod := cloneModDir(t, baseMod)
				mainGo := filepath.Join(mod, "main.go")
				raw, err := os.ReadFile(mainGo)
				if err != nil {
					t.Fatal(err)
				}
				m := regexp.MustCompile(`func wf_helper\((wv_x_\d+) int64\) int64 \{`).FindStringSubmatch(string(raw))
				if len(m) != 2 {
					t.Fatalf("could not match wf_helper param in main.go")
				}
				snippet := strings.ReplaceAll(tc.inject, "wv_x_param", m[1])
				replaceRegexOnce(t, mainGo, `(func wf_helper\(wv_x_\d+ int64\) int64 \{)`, "$1\n\t"+snippet)
				rep := verifyModule(mod, baseManifest)
				if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "FORGED_SEALED_LITERAL") {
					t.Fatalf("case %s: expected FAIL/FORGED_SEALED_LITERAL, got %s %+v", tc.name, rep.Verdict, rep.Findings)
				}
			})
		}

		// Valid _wtag_def_*, _wtags_def_*, and rt.NewMap(map[string]V{...}) remain permitted.
		t.Run("valid_deferred_and_newmap", func(t *testing.T) {
			mod := cloneModDir(t, baseMod)
			mainGo := filepath.Join(mod, "main.go")
			validSnippet := "var _wtag_def_1_Bare sealed.Tag_Bare; _ = _wtag_def_1_Bare\n\t" +
				"_wtags_def_1_Bound := make(map[string]sealed.Tag_Bound); _ = _wtags_def_1_Bound\n\t" +
				"_m := rt.NewMap[sealed.Probatio_Label](map[string]sealed.Probatio_Label{\"k\": sealed.Must_Label(\"a\")}); _ = _m"
			replaceRegexOnce(t, mainGo, `(func wf_helper\(wv_x_\d+ int64\) int64 \{)`, "$1\n\t"+validSnippet)
			rep := verifyModule(mod, baseManifest)
			if rep.Verdict != "PASS" {
				t.Fatalf("expected PASS for valid _wtag_def_/_wtags_def_/rt.NewMap, got %s %+v", rep.Verdict, rep.Findings)
			}
		})

		// Non-exhaustive string union match rejected.
		t.Run("non_exhaustive_string_union_switch", func(t *testing.T) {
			mod := cloneModDir(t, baseMod)
			replaceRegexOnce(t, filepath.Join(mod, "main.go"), `case _wt_ms_\d+\.Value\(\) == "web":`, `case false:`)
			rep := verifyModule(mod, baseManifest)
			if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "FORGED_SEALED_LITERAL") {
				t.Fatalf("expected FAIL/FORGED_SEALED_LITERAL on non-exhaustive string union switch, got %s %+v", rep.Verdict, rep.Findings)
			}
		})

		// AssertValid / AssertBound / AssertFresh tightened predicates.
		assertCases := []struct {
			name    string
			pattern string
			repl    string
		}{
			{"assert_valid_ptr_recv", `func \(t Tag_Bare\) AssertValid\(\)`, `func (t *Tag_Bare) AssertValid()`},
			{"assert_valid_extra_or", `(func \(t Tag_Bare\) AssertValid\(\) \{\s*if )(!t\.ok)`, `$1$2 || false`},
			{"assert_valid_extra_stmt", `(func \(t Tag_Bare\) AssertValid\(\) \{\s*if !t\.ok \{\s*panic\([^\n]+\)\s*\})`, "$1\n\t_ = t"},
			{"assert_valid_else", `(func \(t Tag_Bare\) AssertValid\(\) \{\s*if !t\.ok \{\s*panic\([^\n]+\)\s*\})`, "$1 else {}"},
			{"assert_bound_extra_or", `(func \(t Tag_Bound\) AssertBound\(expected string\) \{\s*if )(!t\.ok)`, `$1$2 || false`},
			{"assert_fresh_extra_outer_or", `(func \(t Tag_Bare\) AssertFresh\(check func\(string\) bool\) \{\s*if )(!t\.ok)`, `$1$2 || false`},
			{"assert_fresh_extra_inner_or", `(check == nil \|\| !check\(t\.scope\))`, `$1 || false`},
		}
		for _, tc := range assertCases {
			t.Run(tc.name, func(t *testing.T) {
				mod := cloneModDir(t, baseMod)
				replaceRegexOnce(t, filepath.Join(mod, "internal", "sealed", "sealed.go"), tc.pattern, tc.repl)
				rep := verifyModule(mod, baseManifest)
				if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "INVALID_SEALED_TAG") {
					t.Fatalf("case %s: expected FAIL/INVALID_SEALED_TAG, got %s %+v", tc.name, rep.Verdict, rep.Findings)
				}
			})
		}
	})

	// V4: non-empty interface rejected by typeContainsNamedPrefixOrAny; TypeSwitchStmt & SelectStmt emit FAIL/UNSUPPORTED_SYNTAX.
	t.Run("V4_InterfaceAndTypeSwitchSelect", func(t *testing.T) {
		for _, tc := range []struct {
			name   string
			inject string
		}{
			{"type_switch", "var _e error; switch _e.(type) {}"},
			{"select_stmt", "select { default: }"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				mod := cloneModDir(t, baseMod)
				replaceRegexOnce(t, filepath.Join(mod, "main.go"), `(func wf_helper\(wv_x_\d+ int64\) int64 \{)`, "$1\n\t"+tc.inject)
				rep := verifyModule(mod, baseManifest)
				if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "UNSUPPORTED_SYNTAX") {
					t.Fatalf("case %s: expected FAIL/UNSUPPORTED_SYNTAX, got %s %+v", tc.name, rep.Verdict, rep.Findings)
				}
			})
		}
		// Non-empty interface param in sealed rejected with UNAUTHENTICATED_TAG_MINT.
		t.Run("non_empty_interface_in_sealed", func(t *testing.T) {
			mod := cloneModDir(t, baseMod)
			sealedGo := filepath.Join(mod, "internal", "sealed", "sealed.go")
			orig, _ := os.ReadFile(sealedGo)
			add := "\nfunc LeakIface(x interface{ M() }) {}\n"
			if err := os.WriteFile(sealedGo, append(orig, []byte(add)...), 0o644); err != nil {
				t.Fatal(err)
			}
			rep := verifyModule(mod, baseManifest)
			if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "UNAUTHENTICATED_TAG_MINT") {
				t.Fatalf("expected FAIL/UNAUTHENTICATED_TAG_MINT, got %s %+v", rep.Verdict, rep.Findings)
			}
		})
	})

	// V5: Mint scope propagation, Cap Mint bound forwarding, verifySealed allowlists, verifyEntrypointMain.
	t.Run("V5_MintCapSealedAndEntrypoint", func(t *testing.T) {
		sealedCases := []struct {
			name    string
			pattern string
			repl    string
			append  string
			code    string
		}{
			{"mint_nested_return", `(var sc string\s*if len\(scope\) > 0 \{\s*sc = scope\[0\]\s*\})`, "if len(scope) == 99 { return Tag_Bare{ok: true} }\n\t$1", "", "INVALID_SEALED_TAG"},
			{"mint_sc_mutated", `(if len\(scope\) > 0 \{\s*sc = scope\[0\]\s*\})`, "$1\n\tsc = \"\"", "", "INVALID_SEALED_TAG"},
			{"mint_bound_missing_hasbound", `hasBound: true,\s*`, "", "", "INVALID_SEALED_TAG"},
			{"sealed_const", "", "", "\nconst hidden = 1\n", "FORBIDDEN_SEALED_DECL"},
			{"sealed_type_alias", "", "", "\ntype AliasLabel = Probatio_Label\n", "INVALID_SEALED_TYPE"},
			{"sealed_generic_type", "", "", "\ntype Box[T int] struct { v T }\n", "FORBIDDEN_GENERIC_DECL"},
			{"sealed_interface_type", "", "", "\ntype Iface interface { M() }\n", "INVALID_SEALED_TYPE"},
			{"sealed_bad_var_prefix", "", "", "\nvar badre = regexp.MustCompile(\"a\")\n", "FORBIDDEN_VAR_INIT"},
			{"sealed_basic_lit_var", "", "", "\nvar wre_lit = \"a\"\n", "FORBIDDEN_VAR_INIT"},
			{"sealed_extra_func", "", "", "\nfunc extraHelper() int { return 1 }\n", "FORBIDDEN_SEALED_DECL"},
			{"sealed_recover_call", `(func \(w Probatio_Label\) Value\(\) string \{)`, "$1\n\t_ = recover()", "", "FORBIDDEN_SEALED_CALL"},
			{"sealed_disallowed_stdlib", `(func \(w Probatio_Label\) Value\(\) string \{)`, "$1\n\t_ = regexp.MustCompile(\"x\")", "", "FORBIDDEN_SEALED_CALL"},
			{"sealed_unauth_tag_lit", `(func \(w Probatio_Label\) Value\(\) string \{)`, "$1\n\t_ = Tag_Bare{ok: true}", "", "UNAUTHENTICATED_TAG_MINT"},
		}
		for _, tc := range sealedCases {
			t.Run(tc.name, func(t *testing.T) {
				mod := cloneModDir(t, baseMod)
				sealedGo := filepath.Join(mod, "internal", "sealed", "sealed.go")
				if tc.pattern != "" {
					replaceRegexOnce(t, sealedGo, tc.pattern, tc.repl)
				}
				if tc.append != "" {
					orig, _ := os.ReadFile(sealedGo)
					if err := os.WriteFile(sealedGo, append(orig, []byte(tc.append)...), 0o644); err != nil {
						t.Fatal(err)
					}
				}
				rep := verifyModule(mod, baseManifest)
				if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", tc.code) {
					t.Fatalf("case %s: expected FAIL/%s, got %s %+v", tc.name, tc.code, rep.Verdict, rep.Findings)
				}
			})
		}

		// Cap_<flow>.Mint_<Tag>(bound) altering bound argument.
		t.Run("cap_mint_alters_bound", func(t *testing.T) {
			mod := cloneModDir(t, baseMod)
			capsGo := filepath.Join(mod, "internal", "sealed", "caps", "caps.go")
			replaceRegexOnce(t, capsGo, `MintBoundTag_Bound\(mint\.New\(\),\s*bound`, `MintBoundTag_Bound(mint.New(), "forged"`)
			rep := verifyModule(mod, baseManifest)
			if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "CAP_FORGED_TAG_MINT") {
				t.Fatalf("expected FAIL/CAP_FORGED_TAG_MINT, got %s %+v", rep.Verdict, rep.Findings)
			}
		})

		// verifyEntrypointMain rejects extra top-level statements inside func main().
		t.Run("entrypoint_extra_stmt", func(t *testing.T) {
			mod := cloneModDir(t, baseMod)
			replaceRegexOnce(t, filepath.Join(mod, "main.go"), `(func main\(\) \{)`, "$1\n\t_ = os.Args")
			rep := verifyModule(mod, baseManifest)
			if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "INVALID_ENTRYPOINT") {
				t.Fatalf("expected FAIL/INVALID_ENTRYPOINT, got %s %+v", rep.Verdict, rep.Findings)
			}
		})

		// verifyEntrypointMain accepts rt.ExitWithError(<strlit>) when no main flow exists.
		t.Run("entrypoint_no_main_flow_exit_with_error", func(t *testing.T) {
			libSrc := `
fn addOne(x: int) -> int {
  return x
}
`
			libMod, libManifest := emitInlineSource(t, compiler, libSrc)
			if rep := verifyModule(libMod, libManifest); rep.Verdict != "PASS" {
				t.Fatalf("expected PASS for library module using rt.ExitWithError, got %s %+v", rep.Verdict, rep.Findings)
			}
		})
	})

	// Bonus: ForStmt continue + unconditional break still audits s.Post; manifest strict checks.
	t.Run("Bonus_ForStmtContinueBreakAuditsPost", func(t *testing.T) {
		mod := cloneModDir(t, baseMod)
		loopSnippet := "for i := int64(0); i < 10; i = i + 1 {\n\t\tif i < 5 {\n\t\t\tcontinue\n\t\t}\n\t\tbreak\n\t}"
		// Replace bound-safe arithmetic with potentially overflowing post-stmt `i = i + wv_x_N`.
		mainGo := filepath.Join(mod, "main.go")
		raw, _ := os.ReadFile(mainGo)
		m := regexp.MustCompile(`func wf_helper\((wv_x_\d+) int64\) int64 \{`).FindStringSubmatch(string(raw))
		if len(m) != 2 {
			t.Fatalf("wf_helper not found")
		}
		_ = loopSnippet
		badLoop := "for i := int64(0); i < 10; i = i + " + m[1] + " {\n\t\tif i < 5 {\n\t\t\tcontinue\n\t\t}\n\t\tbreak\n\t}"
		replaceRegexOnce(t, mainGo, `(func wf_helper\(wv_x_\d+ int64\) int64 \{)`, "$1\n\t"+badLoop)
		rep := verifyModule(mod, baseManifest)
		if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "UNCHECKED_INT_ARITH") {
			t.Fatalf("expected FAIL/UNCHECKED_INT_ARITH on ForStmt post reachable via continue+break, got %s %+v", rep.Verdict, rep.Findings)
		}
	})

	t.Run("Bonus_ManifestValidation", func(t *testing.T) {
		writeM := func(s string) string {
			p := filepath.Join(t.TempDir(), "manifest.json")
			if err := os.WriteFile(p, []byte(s), 0o644); err != nil {
				t.Fatal(err)
			}
			return p
		}
		badTagProves := writeM(`{"version":1,"types":[],"structs":[],"schemas":[],"tags":[],"tag_proves":{"A":123},"externs":[],"funcs":[]}`)
		if _, err := loadManifestStrict(badTagProves); err == nil {
			t.Errorf("expected error for non-string tag_proves value")
		}
		badIntLit := writeM(`{"version":1,"types":[{"name":"C","base":"int","is_union":true,"literals":["notanint"],"rule":"1"}],"structs":[],"schemas":[],"tags":[],"externs":[],"funcs":[]}`)
		if _, err := loadManifestStrict(badIntLit); err == nil {
			t.Errorf("expected error for invalid int union literal")
		}
		badStrLit := writeM(`{"version":1,"types":[{"name":"M","base":"string","is_union":true,"literals":["unquoted"],"rule":"\"a\""}],"structs":[],"schemas":[],"tags":[],"externs":[],"funcs":[]}`)
		if _, err := loadManifestStrict(badStrLit); err == nil {
			t.Errorf("expected error for unquoted string union literal")
		}
		dupFunc := writeM(`{"version":1,"types":[],"structs":[],"schemas":[],"tags":[],"externs":[],"funcs":[{"name":"f","kind":"fn","params":[],"return":"int"},{"name":"f","kind":"fn","params":[],"return":"int"}]}`)
		if _, err := loadManifestStrict(dupFunc); err == nil {
			t.Errorf("expected error for duplicate function name in manifest")
		}
		goodStrLit := writeM(`{"version":1,"types":[{"name":"M","base":"string","is_union":true,"literals":["\"ai_search\"","\"web\""],"rule":"union"}],"structs":[],"schemas":[],"tags":[],"tag_proves":{"T":"x > 0"},"externs":[],"funcs":[]}`)
		doc, err := loadManifestStrict(goodStrLit)
		if err != nil {
			t.Fatalf("unexpected error for valid manifest: %v", err)
		}
		if len(doc.Types[0].StringLiterals) != 2 || doc.Types[0].StringLiterals[0] != "ai_search" || doc.Types[0].StringLiterals[1] != "web" {
			t.Errorf("unexpected decoded StringLiterals: %v", doc.Types[0].StringLiterals)
		}
		if doc.TagProves["T"] != "x > 0" {
			t.Errorf("unexpected TagProves: %v", doc.TagProves)
		}
	})
}
