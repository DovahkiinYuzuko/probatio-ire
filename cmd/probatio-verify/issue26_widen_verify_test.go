package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue26SealedWidenIndependentAudit(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	src := `
type Meter = int where 0..100
type HP = int where 0..999
type StatVal = int where 0..999
type RoleSmall = "viewer" | "editor"
type RoleAll = "viewer" | "editor" | "admin"

fn sumStats(a: StatVal, b: StatVal) -> int {
  return a + b
}

fn promoteRole(r: RoleSmall) -> RoleAll {
  return RoleAll.widen(r)
}

entry flow main() -> Result<Unit, Error> {
  let m = Meter.parse(40)?
  let h = HP.parse(250)?
  let r = RoleSmall.parse("editor")?
  let total = sumStats(StatVal.widen(m), StatVal.widen(h))
  let _all = promoteRole(r)
  print("${total}")
  return Ok(unit())
}
`
	modDir, manifestPath := emitInlineSource(t, compiler, src)

	// 1. Valid emitted module with sealed.Widen_* must PASS independent verification.
	sealedGo := filepath.Join(modDir, "internal", "sealed", "sealed.go")
	sealedBytes, err := os.ReadFile(sealedGo)
	if err != nil {
		t.Fatalf("read sealed.go: %v", err)
	}
	for _, want := range []string{"func Widen_Meter_To_StatVal(", "func Widen_HP_To_StatVal(", "func Widen_RoleSmall_To_RoleAll("} {
		if !strings.Contains(string(sealedBytes), want) {
			t.Fatalf("expected emitted sealed.go to contain %q", want)
		}
	}
	if rep := verifyModule(modDir, manifestPath); rep.Verdict != "PASS" {
		t.Fatalf("expected valid widen module to PASS probatio-verify, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
	}

	// 2. Tamper: inject narrowing Widen_StatVal_To_Meter -> must FAIL with INVALID_WIDEN.
	t.Run("rejects_narrowing_widen_injection", func(t *testing.T) {
		mDir, mPath := emitInlineSource(t, compiler, src)
		sg := filepath.Join(mDir, "internal", "sealed", "sealed.go")
		raw, err := os.ReadFile(sg)
		if err != nil {
			t.Fatal(err)
		}
		injected := string(raw) + "\nfunc Widen_StatVal_To_Meter(x Probatio_StatVal) Probatio_Meter {\n\treturn Probatio_Meter{v: x.Value(), ok: true}\n}\n"
		if err := os.WriteFile(sg, []byte(injected), 0644); err != nil {
			t.Fatal(err)
		}
		rep := verifyModule(mDir, mPath)
		if rep.Verdict != "FAIL" || !hasVerifyFindingCode(rep, "INVALID_WIDEN") {
			t.Fatalf("expected FAIL with INVALID_WIDEN for narrowing widen, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
		}
	})

	// 3. Tamper: replace body of valid Widen_Meter_To_StatVal with forged constant -> must FAIL with INVALID_WIDEN.
	t.Run("rejects_tampered_widen_body", func(t *testing.T) {
		mDir, mPath := emitInlineSource(t, compiler, src)
		sg := filepath.Join(mDir, "internal", "sealed", "sealed.go")
		raw, err := os.ReadFile(sg)
		if err != nil {
			t.Fatal(err)
		}
		oldBody := "func Widen_Meter_To_StatVal(x Probatio_Meter) Probatio_StatVal {\n\treturn Probatio_StatVal{v: x.Value(), ok: true}\n}"
		newBody := "func Widen_Meter_To_StatVal(x Probatio_Meter) Probatio_StatVal {\n\treturn Probatio_StatVal{v: 999, ok: true}\n}"
		if !strings.Contains(string(raw), oldBody) {
			t.Fatalf("expected %q in sealed.go", oldBody)
		}
		if err := os.WriteFile(sg, []byte(strings.Replace(string(raw), oldBody, newBody, 1)), 0644); err != nil {
			t.Fatal(err)
		}
		rep := verifyModule(mDir, mPath)
		if rep.Verdict != "FAIL" || !hasVerifyFindingCode(rep, "INVALID_WIDEN") {
			t.Fatalf("expected FAIL with INVALID_WIDEN for tampered widen body, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
		}
	})
}

func hasVerifyFindingCode(rep report, code string) bool {
	for _, f := range rep.Findings {
		if f.Code == code {
			return true
		}
	}
	return false
}
