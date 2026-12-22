package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestStep1AffineWitnessAndProofSummary(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	src := `
tag Approval

flow grant()
  produces Approval
{
  print("grant")
}

flow spend()
  consumes Approval
{
  print("spend")
}

fn addUnbounded(a: int, b: int) -> int {
  return a + b
}

entry flow main() -> Result<Unit, Error> {
  grant()
  spend()
  print(addUnbounded(1, 2))
  return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	modDir, manifestPath := emitExample(t, compiler, srcDir)
	code, rep := runVerifyJSON(t, modDir, manifestPath)
	if code != exitPass || rep.Verdict != "PASS" {
		t.Fatalf("expected PASS, got exit=%d verdict=%s findings=%+v", code, rep.Verdict, rep.Findings)
	}
	if rep.ProofSummary == nil || rep.ProofSummary.ProvedCount == 0 || rep.ProofSummary.RuntimeCount == 0 {
		t.Fatalf("expected populated proof_summary, got %+v", rep.ProofSummary)
	}
	hasAffineNote := false
	for _, p := range rep.ProofSummary.Proved {
		if strings.Contains(p, "affine") {
			hasAffineNote = true
		}
	}
	if !hasAffineNote {
		t.Fatalf("expected affine move-and-clear entry in proof_summary.proved, got %+v", rep.ProofSummary.Proved)
	}

	// Tamper: drop witness zeroing after move
	mainPath := filepath.Join(modDir, "main.go")
	raw, err := os.ReadFile(mainPath)
	if err != nil {
		t.Fatal(err)
	}
	needle := "_wtag_Approval = sealed.ZeroTag_Approval()"
	patched := strings.Replace(string(raw), needle, "// removed clear", 1)
	if patched == string(raw) {
		t.Fatalf("expected %q in main.go:\n%s", needle, raw)
	}
	if err := os.WriteFile(mainPath, []byte(patched), 0644); err != nil {
		t.Fatal(err)
	}
	code2, rep2 := runVerifyJSON(t, modDir, manifestPath)
	if code2 != exitFail || !hasFinding(rep2, "FAIL", "UNCONSUMED_AFFINE_WITNESS") {
		t.Fatalf("expected FAIL/UNCONSUMED_AFFINE_WITNESS, got exit=%d findings=%+v", code2, rep2.Findings)
	}
}
