package main

import (
	"encoding/json"
	"go/build"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"testing"
)

func cloneModDir(t *testing.T, src string) string {
	t.Helper()
	dst := t.TempDir()
	err := filepath.Walk(src, func(p string, info os.FileInfo, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		rel, err := filepath.Rel(src, p)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if info.IsDir() {
			return os.MkdirAll(target, 0o755)
		}
		raw, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		return os.WriteFile(target, raw, info.Mode())
	})
	if err != nil {
		t.Fatalf("cloneModDir: %v", err)
	}
	return dst
}

func TestWave1PurityLockAndCertHardening(t *testing.T) {
	t.Parallel()
	// 1. Eager waiver status validation rejects anything other than PURE_TOTAL / PURE_PARTIAL.
	for _, badStatus := range []string{"IMPURE", "PURE_ISOLATED_MUT", "INCONCLUSIVE", "BOGUS"} {
		wp := filepath.Join(t.TempDir(), "waivers.json")
		writeJSONMap(t, wp, map[string]any{
			"version": 1,
			"waivers": []any{
				map[string]any{
					"symbol":        "math.Sin",
					"go_version":    runtime.Version(),
					"goos":          build.Default.GOOS,
					"goarch":        build.Default.GOARCH,
					"status":        badStatus,
					"justification": "test",
					"file_sha256":   map[string]any{"sin.go": strings.Repeat("a", 64)},
				},
			},
		})
		if _, err := loadWaiversStrict(wp); err == nil {
			t.Errorf("loadWaiversStrict accepted invalid status %q", badStatus)
		}
	}

	// 2. Reject Windows backslash import paths in packages and dep_files.
	for _, section := range []string{"packages", "dep_files"} {
		lp := filepath.Join(t.TempDir(), "lock.json")
		doc := map[string]any{
			"version":    1,
			"go_version": runtime.Version(),
			"goos":       build.Default.GOOS,
			"goarch":     build.Default.GOARCH,
			"packages":   map[string]any{},
		}
		if section == "packages" {
			doc["packages"] = map[string]any{
				`math\bits`: map[string]any{
					"init_pure": true,
					"files":     map[string]any{},
					"symbols":   map[string]any{},
				},
			}
		} else {
			doc["dep_files"] = map[string]any{
				`internal\bytealg`: map[string]any{"a.go": strings.Repeat("a", 64)},
			}
		}
		writeJSONMap(t, lp, doc)
		if _, err := loadPurityLockStrict(lp); err == nil {
			t.Errorf("loadPurityLockStrict accepted backslash import path in %s", section)
		}
	}

	// 3. Reject symlinks inside scanned stdlib directory.
	symDir := t.TempDir()
	realFile := filepath.Join(t.TempDir(), "real.go")
	if err := os.WriteFile(realFile, []byte("package p\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(realFile, filepath.Join(symDir, "link.go")); err == nil {
		if _, _, err := hashStdlibDir(symDir); err == nil {
			t.Errorf("hashStdlibDir accepted symlinked file")
		}
	}

	// 4. verifyPurityCert validates digest and all semantic fields, accepting nil for legacy locks.
	if err := verifyPurityCert(nil, recheckResult{status: "PURE_TOTAL"}); err != nil {
		t.Errorf("verifyPurityCert rejected nil legacy cert: %v", err)
	}
	derived := recheckResult{
		status:         "PURE_PARTIAL",
		readOnlyParams: []bool{true, false},
		directCallees:  map[string]bool{"pkg.b": true, "pkg.a": true},
		mutatesGlobals: false,
		escapesGlobals: false,
	}
	good := &PurityCert{
		Version:        PurityCertVersion,
		Status:         "PURE_PARTIAL",
		DirectCallees:  []string{"pkg.a", "pkg.b"},
		ReadOnlyParams: []bool{true, false},
	}
	good.SummarySHA256 = good.ComputeSummarySHA256()
	if err := verifyPurityCert(good, derived); err != nil {
		t.Errorf("verifyPurityCert rejected valid cert: %v", err)
	}
	badDigest := *good
	badDigest.SummarySHA256 = strings.Repeat("0", 64)
	if err := verifyPurityCert(&badDigest, derived); err == nil {
		t.Errorf("verifyPurityCert accepted tampered summary_sha256")
	}
	badVer := *good
	badVer.Version = 2
	badVer.SummarySHA256 = badVer.ComputeSummarySHA256()
	if err := verifyPurityCert(&badVer, derived); err == nil {
		t.Errorf("verifyPurityCert accepted invalid version")
	}
	badStatus := *good
	badStatus.Status = "PURE_TOTAL"
	badStatus.SummarySHA256 = badStatus.ComputeSummarySHA256()
	if err := verifyPurityCert(&badStatus, derived); err == nil {
		t.Errorf("verifyPurityCert accepted mismatched status")
	}
	badRO := *good
	badRO.ReadOnlyParams = []bool{true, true}
	badRO.SummarySHA256 = badRO.ComputeSummarySHA256()
	if err := verifyPurityCert(&badRO, derived); err == nil {
		t.Errorf("verifyPurityCert accepted mismatched read_only_params")
	}
	badCallee := *good
	badCallee.DirectCallees = []string{"pkg.a"}
	badCallee.SummarySHA256 = badCallee.ComputeSummarySHA256()
	if err := verifyPurityCert(&badCallee, derived); err == nil {
		t.Errorf("verifyPurityCert accepted mismatched direct_callees")
	}

	// 5. P9: cached verifySymbol preserves transitive touchedDeps across repeated queries.
	goRoot := currentGoEnv("GOROOT")
	if goRoot == "" {
		goRoot = runtime.GOROOT()
	}
	rc := newStdlibRechecker(goRoot, runtime.Version(), build.Default.GOOS, build.Default.GOARCH, nil)
	_, _, res1, deps1 := rc.verifySymbol("strconv", "CanBackquote")
	_, _, res2, deps2 := rc.verifySymbol("strconv", "CanBackquote")
	if res1.status != res2.status {
		t.Fatalf("status drift on cache hit: %s vs %s", res1.status, res2.status)
	}
	if len(deps1) == 0 {
		t.Fatalf("expected non-empty transitive deps for strconv.CanBackquote")
	}
	if !reflect.DeepEqual(deps1, deps2) {
		t.Errorf("P9 touchedDeps lost on cache hit: first=%v second=%v", deps1, deps2)
	}
}

func TestWave1VerifierBypassHardening(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	srcDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(srcDir, "cfg.json"), []byte(`{"ok":"v","secret":"s"}`), 0o644); err != nil {
		t.Fatal(err)
	}
	ire := `
schema Cfg @ "cfg.json" {
  ok: string
  secret: string
}

tag Ok

extern pure fn unicode/utf8.FullRuneInString(s: string) -> bool as canBQ

flow admin() -> Result<Unit, Error>
  read Cfg.secret
  produces Ok
{
  let s = Cfg.secret.get()?
  let _ = s
  return Ok(unit())
}

flow reader() -> Result<Unit, Error>
  read Cfg.ok
{
  let v = Cfg.view("ok")?
  let _ = v
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error>
  read Cfg.ok, Cfg.secret
{
  if canBQ("hi") {
    reader()?
    let _ = admin()?
  }
  return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(ire), 0o644); err != nil {
		t.Fatal(err)
	}
	baseMod, manifestPath := emitExample(t, compiler, srcDir)
	lockPath := filepath.Join(t.TempDir(), "purity.lock.json")
	if out, err := exec.Command(compiler, "scan-purity", "--pkg", "unicode/utf8", "--out", lockPath).CombinedOutput(); err != nil {
		t.Fatalf("scan-purity failed: %v\n%s", err, out)
	}

	// Baseline with emitted PurityCert passes.
	baseRep := verifyModuleWithOptions(baseMod, manifestPath, lockPath)
	if baseRep.Verdict != "PASS" {
		t.Fatalf("expected baseline PASS, got verdict=%s findings=%+v", baseRep.Verdict, baseRep.Findings)
	}

	// Legacy lockfile omitting cert still passes.
	rawLock, err := os.ReadFile(lockPath)
	if err != nil {
		t.Fatal(err)
	}
	var lockDoc map[string]any
	if err := json.Unmarshal(rawLock, &lockDoc); err != nil {
		t.Fatal(err)
	}
	canBQ := lockDoc["packages"].(map[string]any)["unicode/utf8"].(map[string]any)["symbols"].(map[string]any)["FullRuneInString"].(map[string]any)
	origCert, hasCert := canBQ["cert"].(map[string]any)
	if !hasCert || origCert["summary_sha256"] == "" {
		t.Fatalf("expected scan-purity to emit cert with summary_sha256, got %+v", canBQ)
	}
	delete(canBQ, "cert")
	legacyLock := filepath.Join(t.TempDir(), "legacy.lock.json")
	writeJSONMap(t, legacyLock, lockDoc)
	if rep := verifyModuleWithOptions(baseMod, manifestPath, legacyLock); rep.Verdict != "PASS" {
		t.Errorf("expected legacy lock without cert to PASS, got %s findings=%+v", rep.Verdict, rep.Findings)
	}

	// Tampered PurityCert digest fails with PURITY_CERT_MISMATCH.
	origCert["summary_sha256"] = strings.Repeat("f", 64)
	canBQ["cert"] = origCert
	tamperedLock := filepath.Join(t.TempDir(), "tampered_cert.lock.json")
	writeJSONMap(t, tamperedLock, lockDoc)
	if rep := verifyModuleWithOptions(baseMod, manifestPath, tamperedLock); rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "PURITY_CERT_MISMATCH") {
		t.Errorf("expected FAIL/PURITY_CERT_MISMATCH for tampered cert, got %s findings=%+v", rep.Verdict, rep.Findings)
	}

	cases := []struct {
		name     string
		relFile  string
		mutate   func(t *testing.T, s string) string
		wantCode string
	}{
		{
			name:    "V1_mint_guard_leading_return",
			relFile: filepath.Join("internal", "sealed", "sealed.go"),
			mutate: func(t *testing.T, s string) string {
				old := "if !tok.Valid() {\n\t\tpanic(\"Probatio Ire security error: invalid mint token for Ok\")\n\t}"
				if !strings.Contains(s, old) {
					t.Fatalf("missing expected guard in sealed.go:\n%s", s)
				}
				return strings.Replace(s, old, `if !tok.Valid() { return Tag_Ok{ok: true}; panic("probatio: forged Tag_Ok mint") }`, 1)
			},
			wantCode: "UNAUTHENTICATED_TAG_MINT",
		},
		{
			name:    "V1_assert_valid_leading_if_return",
			relFile: filepath.Join("internal", "sealed", "sealed.go"),
			mutate: func(t *testing.T, s string) string {
				old := "if !t.ok {\n\t\tpanic(\"Probatio Ire security error: unverified proof witness for Ok\")\n\t}"
				if !strings.Contains(s, old) {
					t.Fatalf("missing expected AssertValid guard in sealed.go:\n%s", s)
				}
				return strings.Replace(s, old, `if !t.ok { if true { return }; panic("probatio: unverified Tag_Ok value") }`, 1)
			},
			wantCode: "INVALID_SEALED_TAG",
		},
		{
			name:    "V2_mint_var_init",
			relFile: filepath.Join("internal", "sealed", "internal", "mint", "mint.go"),
			mutate: func(t *testing.T, s string) string {
				return s + "\nvar _ = func() int { return 1 }()\n"
			},
			wantCode: "FORBIDDEN_VAR_INIT",
		},
		{
			name:    "V2_sealed_var_init",
			relFile: filepath.Join("internal", "sealed", "sealed.go"),
			mutate: func(t *testing.T, s string) string {
				return s + "\nvar _ = func() int { return 1 }()\n"
			},
			wantCode: "FORBIDDEN_VAR_INIT",
		},
		{
			name:    "V2_caps_var_init",
			relFile: filepath.Join("internal", "sealed", "caps", "caps.go"),
			mutate: func(t *testing.T, s string) string {
				return s + "\nvar _ = func() int { return 1 }()\n"
			},
			wantCode: "FORBIDDEN_VAR_INIT",
		},
		{
			name:    "V3_unexported_non_cap_receiver_method_mint",
			relFile: filepath.Join("internal", "sealed", "caps", "caps.go"),
			mutate: func(t *testing.T, s string) string {
				return s + "\ntype sneak struct{}\nfunc (sneak) steal() { _ = mint.New() }\n"
			},
			wantCode: "UNEXPECTED_MINT_CALL",
		},
		{
			name:    "V3_parenthesized_mint_call",
			relFile: filepath.Join("internal", "sealed", "caps", "caps.go"),
			mutate: func(t *testing.T, s string) string {
				return s + "\nfunc sneakParen() { _ = (mint.New)() }\n"
			},
			wantCode: "UNEXPECTED_MINT_CALL",
		},
		{
			name:    "V3_var_decl_cap_instantiation",
			relFile: filepath.Join("internal", "sealed", "caps", "caps.go"),
			mutate: func(t *testing.T, s string) string {
				return s + "\nfunc sneakCap() { var c Cap_admin; _ = c }\n"
			},
			wantCode: "CAP_ESCALATION",
		},
		{
			name:    "V3_mutated_view_allow_slice",
			relFile: filepath.Join("internal", "sealed", "caps", "caps.go"),
			mutate: func(t *testing.T, s string) string {
				old := `allow := []string{"ok"}`
				if !strings.Contains(s, old) {
					t.Fatalf("missing expected allow slice in caps.go:\n%s", s)
				}
				return strings.Replace(s, old, "allow := []string{\"ok\"}\n\tallow[0] = \"secret\"", 1)
			},
			wantCode: "CAP_VIOLATION",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			mod := cloneModDir(t, baseMod)
			target := filepath.Join(mod, tc.relFile)
			raw, err := os.ReadFile(target)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(target, []byte(tc.mutate(t, string(raw))), 0o644); err != nil {
				t.Fatal(err)
			}
			rep := verifyModuleWithOptions(mod, manifestPath, lockPath)
			if rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", tc.wantCode) {
				t.Errorf("%s: expected FAIL/%s, got verdict=%s findings=%+v", tc.name, tc.wantCode, rep.Verdict, rep.Findings)
			}
		})
	}
}
