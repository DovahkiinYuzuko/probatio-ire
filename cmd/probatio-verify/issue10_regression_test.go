package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue10FFIPolicyDriftBlocked(t *testing.T) {
	t.Parallel()
	forbiddenPkgs := []string{
		"C", "unsafe", "reflect", "syscall", "syscall/js", "plugin", "os/exec",
		"runtime", "runtime/debug", "runtime/pprof",
		"sync", "sync/atomic",
		"net", "net/http", "net/http/httptest", "net/rpc", "net/smtp", "net/textproto", "net/mail",
		"internal", "internal/abi", "foo/internal/bar",
	}
	for _, pkg := range forbiddenPkgs {
		if !isForbiddenFFIPkg(pkg) {
			t.Errorf("isForbiddenFFIPkg(%q) = false, want true", pkg)
		}
		if !isForbiddenOpaquePkg(pkg) {
			t.Errorf("isForbiddenOpaquePkg(%q) = false, want true", pkg)
		}
	}
	if !isForbiddenOpaquePkg("os") {
		t.Errorf("isForbiddenOpaquePkg(\"os\") = false, want true")
	}
	for _, allowed := range []string{"strings", "strconv", "math", "math/big", "time", "net/netip", "unicode/utf8"} {
		if isForbiddenFFIPkg(allowed) {
			t.Errorf("isForbiddenFFIPkg(%q) = true, want false", allowed)
		}
	}

	for _, allowedVal := range [][2]string{
		{"time", "Time"},
		{"time", "Duration"},
		{"net/netip", "Addr"},
		{"net/netip", "AddrPort"},
		{"net/netip", "Prefix"},
	} {
		if !isAllowedImmutableOpaqueValue(allowedVal[0], allowedVal[1]) {
			t.Errorf("isAllowedImmutableOpaqueValue(%q, %q) = false, want true", allowedVal[0], allowedVal[1])
		}
	}
	for _, rejectedVal := range [][2]string{
		{"bytes", "Buffer"},
		{"strings", "Builder"},
		{"strings", "Replacer"},
		{"math/big", "Int"},
		{"regexp", "Regexp"},
		{"encoding/json", "Decoder"},
	} {
		if isAllowedImmutableOpaqueValue(rejectedVal[0], rejectedVal[1]) {
			t.Errorf("isAllowedImmutableOpaqueValue(%q, %q) = true, want false", rejectedVal[0], rejectedVal[1])
		}
	}

	compiler := buildCompiler(t)
	baseSrc := `
extern fn strings.ToUpper(s: string) -> string as toUpper

entry flow main() -> Result<Unit, Error> {
  let _ = toUpper("ok")
  return Ok(unit())
}
`
	t.Run("TamperedExternNetHTTPBlocked", func(t *testing.T) {
		modDir, manPath := emitInlineSource(t, compiler, baseSrc)
		replaceInFile(t, manPath, `"go_pkg": "strings"`, `"go_pkg": "net/http"`)
		replaceInFile(t, manPath, `"go_symbol": "ToUpper"`, `"go_symbol": "CanonicalHeaderKey"`)
		mainGo := filepath.Join(modDir, "main.go")
		replaceInFile(t, mainGo, `"strings"`, `"net/http"`)
		replaceInFile(t, mainGo, `wext_0.ToUpper`, `wext_0.CanonicalHeaderKey`)
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_IMPORT") {
			t.Fatalf("expected FAIL/FORBIDDEN_IMPORT for net/http extern, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("TamperedExternRuntimeBlocked", func(t *testing.T) {
		modDir, manPath := emitInlineSource(t, compiler, baseSrc)
		replaceInFile(t, manPath, `"go_pkg": "strings"`, `"go_pkg": "runtime"`)
		replaceInFile(t, manPath, `"go_symbol": "ToUpper"`, `"go_symbol": "Version"`)
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_IMPORT") {
			t.Fatalf("expected FAIL/FORBIDDEN_IMPORT for runtime extern, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("TamperedNonAllowlistedOpaqueValueBlocked", func(t *testing.T) {
		src := `
opaque type Stamp = time.Time
extern fn time.Now() -> Stamp as nowStamp

entry flow main() -> Result<Unit, Error> {
  let _ = nowStamp()
  return Ok(unit())
}
`
		modDir, manPath := emitInlineSource(t, compiler, src)
		if rep := verifyModule(modDir, manPath); rep.Verdict != "PASS" {
			t.Fatalf("expected baseline PASS for time.Time opaque value, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
		}
		replaceInFile(t, manPath, `"go_pkg": "time"`, `"go_pkg": "strings"`)
		replaceInFile(t, manPath, `"go_type": "Time"`, `"go_type": "Replacer"`)
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNSAFE_OPAQUE_MUTABLE") {
			t.Fatalf("expected FAIL/UNSAFE_OPAQUE_MUTABLE for non-allowlisted strings.Replacer value, got exit=%d findings=%+v", code, rep.Findings)
		}
	})
}

func TestIssue10InvariantsTamperDetection(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	baseSrc := `
type Pct = int where 0..100

schema Cfg @ "cfg.json" {
  rollout: Pct
  freeze: bool
}

invariant FreezeZero (
  new(Cfg.freeze) == true => new(Cfg.rollout) == 0
)

invariant BoundedStep (
  new(Cfg.rollout) <= old(Cfg.rollout) + 25
)

entry flow main() -> Result<Unit, Error>
  read Cfg.rollout, Cfg.freeze
  write Cfg.rollout
{
  let cur = Cfg.rollout.get()?
  let next = Pct.parse(cur)?
  emit Cfg.rollout.set(next)
  return Ok(unit())
}
`
	baseMod, baseManifest := emitInlineSource(t, compiler, baseSrc)
	if rep := verifyModule(baseMod, baseManifest); rep.Verdict != "PASS" {
		t.Fatalf("expected baseline PASS with invariants, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
	}

	tamperCase := func(name string, mutate func(t *testing.T, capsGo string)) {
		t.Run(name, func(t *testing.T) {
			modDir, manPath := emitInlineSource(t, compiler, baseSrc)
			capsGo := filepath.Join(modDir, "internal", "sealed", "caps", "caps.go")
			mutate(t, capsGo)
			code, rep := runVerifyJSON(t, modDir, manPath)
			if code != exitFail || !hasFinding(rep, "FAIL", "INVARIANT_MISMATCH") {
				t.Fatalf("expected FAIL/INVARIANT_MISMATCH for %s, got exit=%d findings=%+v", name, code, rep.Findings)
			}
		})
	}

	tamperCase("DeleteSetInvariantsCall", func(t *testing.T, capsGo string) {
		replaceInFile(t, capsGo, "wtx.SetInvariants(invariants())", "")
	})

	tamperCase("PassNilToSetInvariants", func(t *testing.T, capsGo string) {
		replaceInFile(t, capsGo, "wtx.SetInvariants(invariants())", "wtx.SetInvariants(nil)")
	})

	tamperCase("HideSetInvariantsInFalseBranch", func(t *testing.T, capsGo string) {
		replaceInFile(t, capsGo, "wtx.SetInvariants(invariants())", "if false { wtx.SetInvariants(invariants()) }")
	})

	tamperCase("MoveSetInvariantsAfterCommit", func(t *testing.T, capsGo string) {
		replaceInFile(t, capsGo, "wtx.SetInvariants(invariants())", "")
		replaceInFile(t, capsGo,
			"if err := wtx.Commit(); err != nil {\n\t\trt.ExitWithError(err.Error())\n\t}",
			"if err := wtx.Commit(); err != nil {\n\t\trt.ExitWithError(err.Error())\n\t}\n\twtx.SetInvariants(invariants())")
	})

	tamperCase("OverrideSetInvariantsWithSecondCall", func(t *testing.T, capsGo string) {
		replaceInFile(t, capsGo,
			"wtx.SetInvariants(invariants())",
			"wtx.SetInvariants(invariants())\n\twtx.SetInvariants(nil)")
	})

	tamperCase("WeakenInvariantExprInInvariantsFunc", func(t *testing.T, capsGo string) {
		replaceInFile(t, capsGo,
			`new(Cfg.rollout) <= old(Cfg.rollout) + 25`,
			`new(Cfg.rollout) <= old(Cfg.rollout) + 999`)
	})

	tamperCase("DeleteInvariantsFuncAndCall", func(t *testing.T, capsGo string) {
		raw, err := os.ReadFile(capsGo)
		if err != nil {
			t.Fatal(err)
		}
		s := string(raw)
		start := strings.Index(s, "func invariants() []rt.InvariantRule {")
		if start < 0 {
			t.Fatalf("invariants() not found in caps.go")
		}
		end := strings.Index(s[start:], "\n}\n")
		if end < 0 {
			t.Fatalf("end of invariants() not found")
		}
		s = s[:start] + s[start+end+3:]
		s = strings.Replace(s, "wtx.SetInvariants(invariants())", "", 1)
		if err := os.WriteFile(capsGo, []byte(s), 0644); err != nil {
			t.Fatal(err)
		}
	})
}

func TestIssue10ExternGoHintAndTypeAliasNormalization(t *testing.T) {
	t.Parallel()
	if !goTypeStringEqual("[]byte", "[]uint8") {
		t.Fatalf("expected []byte == []uint8")
	}
	if !goTypeStringEqual("rune", "int32") {
		t.Fatalf("expected rune == int32")
	}
	if !goTypeStringEqual("map[string]byte", "map[string]uint8") {
		t.Fatalf("expected map[string]byte == map[string]uint8")
	}
	if !goTypeStringEqual("bytes.Buffer", "bytes.Buffer") {
		t.Fatalf("expected bytes.Buffer == bytes.Buffer")
	}
	if goTypeStringEqual("bytes.Buffer", "uint8s.Buffer") {
		t.Fatalf("bytes.Buffer must not normalize into uint8s.Buffer")
	}
	if goTypeStringEqual("foo.byte", "foo.uint8") {
		t.Fatalf("selector foo.byte must not normalize into foo.uint8")
	}
	if goTypeStringEqual("byte/pkg.T", "uint8/pkg.T") {
		t.Fatalf("package path segment byte/pkg.T must not normalize into uint8/pkg.T")
	}

	gotList, ok := ireExternParamGoType("List<int>", "int64", nil, nil)
	if !ok || gotList != "[]int64" {
		t.Fatalf("ireExternParamGoType(List<int>, int64) = (%q, %v), want ([]int64, true)", gotList, ok)
	}
	gotMap, ok := ireExternParamGoType("Map<string, int>", "int64", nil, nil)
	if !ok || gotMap != "map[string]int64" {
		t.Fatalf("ireExternParamGoType(Map<string, int>, int64) = (%q, %v), want (map[string]int64, true)", gotMap, ok)
	}
}
