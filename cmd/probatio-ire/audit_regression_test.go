package main

import (
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"probatio-ire/internal/driver"
	"probatio-ire/internal/prove"
	"probatio-ire/internal/smt"
)

func TestS2SuppressedStaticErrorsOverrideUnverifiedAndSkipProofLock(t *testing.T) {
	dir := t.TempDir()
	// E_OVERFLOW is suppressed during prove so it surfaces via prove, while `unknown` solver yields UNVERIFIED.
	src := `
fn boom(x: int) -> int {
  return x + 1
}
flow main() -> Result<Unit, Error> {
  let _ = 1 / 0
  return Ok(unit())
}
`
	irePath := filepath.Join(dir, "prog.ire")
	if err := os.WriteFile(irePath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	solverPath := filepath.Join(dir, "unknown-solver")
	if err := os.WriteFile(solverPath, []byte("#!/bin/sh\necho unknown\n"), 0755); err != nil {
		t.Fatal(err)
	}
	lockPath := filepath.Join(dir, "proof.lock.json")

	code, stdout, stderr := captureCLI(t, "prove", "--json", "--solver", solverPath, "--proof-lock-out", lockPath, irePath)
	if code != 1 {
		t.Fatalf("expected exit code 1 (FAIL), got %d (stdout=%s stderr=%s)", code, stdout, stderr)
	}
	var rep prove.Report
	if err := json.Unmarshal([]byte(stdout), &rep); err != nil {
		t.Fatalf("decode json report: %v\nstdout=%s", err, stdout)
	}
	if rep.Verdict != "FAIL" {
		t.Fatalf("expected verdict FAIL, got %q", rep.Verdict)
	}
	if _, err := os.Stat(lockPath); !os.IsNotExist(err) {
		t.Fatalf("expected proof.lock.json NOT to be written on FAIL (stat err=%v)", err)
	}
}

func TestP3DriverWithProofLockPolicyHelpers(t *testing.T) {
	z3, err := exec.LookPath("z3")
	if err != nil {
		t.Skip("z3 not installed")
	}
	dir := t.TempDir()
	src := `
type Small = int where 0..10
fn add(a: Small, b: Small) -> int {
  return a + b
}
flow main() -> Result<Unit, Error> {
  let _ = add(1, 2)
  return Ok(unit())
}
`
	irePath := filepath.Join(dir, "ok.ire")
	if err := os.WriteFile(irePath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	cp, ds := driver.Check(irePath)
	if len(ds) > 0 {
		t.Fatalf("Check failed: %+v", ds)
	}
	pl, err := smt.BuildProofLock(context.Background(), cp, z3)
	if err != nil {
		t.Fatalf("BuildProofLock: %v", err)
	}
	raw, err := smt.FormatProofLockJSON(pl)
	if err != nil {
		t.Fatal(err)
	}
	lockPath := filepath.Join(dir, "proof.lock.json")
	if err := os.WriteFile(lockPath, raw, 0644); err != nil {
		t.Fatal(err)
	}

	reject := smt.ProofLockPolicy{AllowedSolvers: []string{"cvc5"}}
	accept := smt.ProofLockPolicy{AllowedSolvers: []string{"z3"}}

	if _, ds := driver.EmitGoWithProofLockPolicy(irePath, lockPath, reject); len(ds) == 0 {
		t.Fatal("EmitGoWithProofLockPolicy should reject mismatched solver policy")
	}
	if _, ds := driver.EmitGoWithProofLockPolicy(irePath, lockPath, accept); len(ds) != 0 {
		t.Fatalf("EmitGoWithProofLockPolicy failed with matching policy: %+v", ds)
	}
	if _, ds := driver.EmitModuleWithProofLockPolicy(irePath, lockPath, reject); len(ds) == 0 {
		t.Fatal("EmitModuleWithProofLockPolicy should reject mismatched solver policy")
	}
	if ds := driver.EmitGoDirWithProofLockPolicy(irePath, filepath.Join(dir, "out-rej"), lockPath, reject); len(ds) == 0 {
		t.Fatal("EmitGoDirWithProofLockPolicy should reject mismatched solver policy")
	}
	if ds := driver.EmitGoDirWithProofLockPolicy(irePath, filepath.Join(dir, "out-ok"), lockPath, accept); len(ds) != 0 {
		t.Fatalf("EmitGoDirWithProofLockPolicy failed with matching policy: %+v", ds)
	}
	if ds := driver.BuildWithProofLockPolicy(irePath, filepath.Join(dir, "bin-rej"), lockPath, reject); len(ds) == 0 {
		t.Fatal("BuildWithProofLockPolicy should reject mismatched solver policy")
	}
}
