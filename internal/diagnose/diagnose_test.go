package diagnose_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/diagnose"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
)

func TestDiagnosePassAndCombinedFailures(t *testing.T) {
	dir := t.TempDir()

	// 1. Clean program with unchanged baseline -> PASS.
	cleanSrc := `
type Port = int where 1..65535
schema Cfg @ "cfg.json" {
  port: Port
}
tag ValidPort(p: Port) proves (p >= 1)
flow checkPort(p: Port) -> Result<Unit, Error> produces ValidPort(p) {
  return Ok(unit())
}
entry flow main() -> Result<Unit, Error> {
  return Ok(unit())
}
`
	cleanPath := filepath.Join(dir, "clean.ire")
	if err := os.WriteFile(cleanPath, []byte(cleanSrc), 0644); err != nil {
		t.Fatal(err)
	}
	cpClean, ds := driver.Check(cleanPath)
	if len(ds) > 0 {
		t.Fatalf("clean check failed: %v", ds)
	}
	baseJSON, err := manifest.FormatJSON(manifest.Build(cpClean))
	if err != nil {
		t.Fatal(err)
	}
	basePath := filepath.Join(dir, "base.manifest.json")
	if err := os.WriteFile(basePath, baseJSON, 0644); err != nil {
		t.Fatal(err)
	}

	// Note: ValidPort has proves (p >= 1) which is vacuously true for Port=1..65535,
	// and checkPort has no rejection path; use a genuine guarded flow for PASS case.
	passSrc := `
type Amount = int where 0..1000
schema Ledger @ "ledger.json" {
  balance: Amount
}
tag Positive(x: Amount) proves (x > 0)
terminal Positive
flow ensurePositive(x: Amount) -> Result<Unit, Error> produces Positive(x) {
  if x <= 0 {
    return Err(error("must be positive"))
  }
  return Ok(unit())
}
entry flow main() -> Result<Unit, Error> {
  ensurePositive(10)?
  return Ok(unit())
}
`
	passPath := filepath.Join(dir, "pass.ire")
	if err := os.WriteFile(passPath, []byte(passSrc), 0644); err != nil {
		t.Fatal(err)
	}
	cpPass, ds := driver.Check(passPath)
	if len(ds) > 0 {
		t.Fatalf("pass check failed: %v", ds)
	}
	passBaseJSON, err := manifest.FormatJSON(manifest.Build(cpPass))
	if err != nil {
		t.Fatal(err)
	}
	passBasePath := filepath.Join(dir, "pass.manifest.json")
	if err := os.WriteFile(passBasePath, passBaseJSON, 0644); err != nil {
		t.Fatal(err)
	}
	passRep, err := diagnose.Run(context.Background(), passPath, diagnose.Options{
		BaselineManifest: passBasePath,
		FailOnHighGaps:   true,
	})
	if err != nil {
		t.Fatalf("diagnose pass error: %v", err)
	}
	if !passRep.OK || passRep.Verdict != "PASS" {
		t.Fatalf("expected PASS verdict for clean guarded program, got %s (items=%+v)", passRep.Verdict, passRep.Items)
	}

	// 2. Combined failure: proves counterexample + dummy if empty gate + baseline contract relaxation.
	badSrc := `
type Amount = int where 0..5000
schema Ledger @ "ledger.json" {
  balance: Amount
}
tag Positive(x: Amount) proves (x > 0)
tag DummyTag
flow ensurePositive(x: Amount) -> Result<Unit, Error> produces Positive(x) {
  return Ok(unit())
}
flow fakeGate(x: int) -> Result<Unit, Error> produces DummyTag {
  if x > 0 {
    let _ = 1
  }
  return Ok(unit())
}
entry flow main() -> Result<Unit, Error> {
  ensurePositive(0)?
  fakeGate(1)?
  return Ok(unit())
}
`
	badPath := filepath.Join(dir, "bad.ire")
	if err := os.WriteFile(badPath, []byte(badSrc), 0644); err != nil {
		t.Fatal(err)
	}
	badRep, err := diagnose.Run(context.Background(), badPath, diagnose.Options{
		BaselineManifest: passBasePath,
		FailOnHighGaps:   true,
	})
	if err != nil {
		t.Fatalf("diagnose bad error: %v", err)
	}
	if badRep.OK || badRep.Verdict != "FAIL" {
		t.Fatalf("expected FAIL verdict, got %s", badRep.Verdict)
	}
	if badRep.Prove == nil || badRep.AuditGaps == nil || badRep.ManifestDiff == nil {
		t.Fatalf("expected all sections populated, got prove=%v gaps=%v diff=%v", badRep.Prove != nil, badRep.AuditGaps != nil, badRep.ManifestDiff != nil)
	}

	var sawTagCE, sawEmptyGate, sawRelax bool
	for _, it := range badRep.Items {
		switch {
		case it.Source == "prove" && it.Code == "TAG_PROOF_COUNTEREXAMPLE":
			sawTagCE = true
			if it.Category != "code_fix" {
				t.Errorf("expected TAG_PROOF_COUNTEREXAMPLE category code_fix, got %s", it.Category)
			}
			if len(it.Counterexample) == 0 {
				t.Errorf("expected non-empty counterexample map on TAG_PROOF_COUNTEREXAMPLE: %+v", it)
			}
		case it.Source == "audit_gaps" && it.Code == "EMPTY_GATE" && it.Symbol == "fakeGate":
			sawEmptyGate = true
			if it.Category != "code_fix" || it.Severity != "HIGH" {
				t.Errorf("expected HIGH code_fix EMPTY_GATE for fakeGate, got %+v", it)
			}
		case it.Source == "manifest_diff" && strings.HasPrefix(it.Code, "E_CONTRACT_RELAXED:"):
			sawRelax = true
			if it.Category != "contract_change" || !it.DoNotWorkaround {
				t.Errorf("expected contract_change + DoNotWorkaround on relaxation, got %+v", it)
			}
		}
	}
	if !sawTagCE {
		t.Errorf("missing TAG_PROOF_COUNTEREXAMPLE item in %+v", badRep.Items)
	}
	if !sawEmptyGate {
		t.Errorf("missing EMPTY_GATE item for fakeGate in %+v", badRep.Items)
	}
	if !sawRelax {
		t.Errorf("missing E_CONTRACT_RELAXED item in %+v", badRep.Items)
	}

	txt := diagnose.FormatText(badRep)
	if !strings.Contains(txt, "probatio-ire diagnose:") || !strings.Contains(txt, "EMPTY_GATE") {
		t.Fatalf("unexpected FormatText output:\n%s", txt)
	}
}

func TestDiagnoseDeadlockStateHint(t *testing.T) {
	dir := t.TempDir()
	src := `
tag Done
tag Audited
flow finish() produces Done, Audited {
  print("done")
}
entry flow main() -> Result<Unit, Error> {
  finish()
  return Ok(unit())
}
`
	p := filepath.Join(dir, "deadlock.ire")
	if err := os.WriteFile(p, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	rep, err := diagnose.Run(context.Background(), p, diagnose.Options{})
	if err != nil {
		t.Fatalf("diagnose error: %v", err)
	}
	var found bool
	for _, it := range rep.Items {
		if it.Source == "prove" && it.Code == "DEADLOCK_STATE" {
			found = true
			if it.Category != "contract_change" {
				t.Errorf("expected DEADLOCK_STATE category contract_change, got %q", it.Category)
			}
			if !strings.Contains(it.Hint, "terminal Audited, Done") {
				t.Errorf("expected DEADLOCK_STATE hint to mention `terminal Audited, Done`, got %q", it.Hint)
			}
		}
	}
	if !found {
		t.Fatalf("expected DEADLOCK_STATE item in diagnose report, got %+v", rep.Items)
	}
}
