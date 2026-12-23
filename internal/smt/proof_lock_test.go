package smt_test

import (
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/codegen"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/smt"
)

func checkIRE(t *testing.T, file, src string) *checker.CheckedProgram {
	t.Helper()
	f, pdiags := parser.ParseSource(file, src)
	prog := &ast.Program{Files: []*ast.File{f}}
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(prog)
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %v", cdiags)
	}
	return cp
}

func TestProofLockRoundTripAndTamperRejection(t *testing.T) {
	solver, err := exec.LookPath("z3")
	if err != nil {
		t.Skip("z3 not installed")
	}
	// Plain intervals cannot prove `a + (b - a) / 2` does not overflow for arbitrary non-negative a <= b,
	// because interval(a)=[0, MaxInt64] and interval((b-a)/2)=[0, MaxInt64/2]. Z3 QF_BV discharges it.
	src := `
fn midpoint(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    return a + (b - a) / 2
  }
  return 0
}
`
	tmp := t.TempDir()
	cpBase := checkIRE(t, "mid.ire", src)
	baseFiles, err := codegen.EmitModule(cpBase, "probatio-ire-app")
	if err != nil {
		t.Fatalf("emit base failed: %v", err)
	}
	if !strings.Contains(string(baseFiles["main.go"]), "rt.SafeAdd") {
		t.Fatalf("expected rt.SafeAdd without proof lock so test actually exercises lock discharge")
	}

	pl, err := smt.BuildProofLock(context.Background(), cpBase, solver)
	if err != nil {
		t.Fatalf("BuildProofLock failed: %v", err)
	}
	if pl.Version != 1 || pl.Logic != "QF_BV" || len(pl.Entries) == 0 {
		t.Fatalf("unexpected proof lock: %+v", pl)
	}
	raw, err := smt.FormatProofLockJSON(pl)
	if err != nil {
		t.Fatalf("FormatProofLockJSON failed: %v", err)
	}
	lockPath := filepath.Join(tmp, "proof.lock.json")
	if err := os.WriteFile(lockPath, raw, 0644); err != nil {
		t.Fatal(err)
	}

	cpLocked := checkIRE(t, "mid.ire", src)
	applied, err := smt.ApplyProofLock(cpLocked, lockPath)
	if err != nil {
		t.Fatalf("ApplyProofLock failed: %v", err)
	}
	if applied == 0 {
		t.Fatalf("expected at least 1 newly proved op applied from proof lock")
	}
	lockedFiles, err := codegen.EmitModule(cpLocked, "probatio-ire-app")
	if err != nil {
		t.Fatalf("emit locked failed: %v", err)
	}
	if strings.Contains(string(lockedFiles["main.go"]), "rt.SafeAdd") {
		t.Fatalf("expected rt.SafeAdd to be omitted after applying valid proof lock")
	}

	// Tamper 1: flip one hex char in vc_sha256.
	tampered := pl
	tampered.Entries = append([]smt.ProofLockEntry(nil), pl.Entries...)
	origHash := tampered.Entries[0].VCSHA256
	if origHash[0] == '0' {
		tampered.Entries[0].VCSHA256 = "1" + origHash[1:]
	} else {
		tampered.Entries[0].VCSHA256 = "0" + origHash[1:]
	}
	tb, _ := json.Marshal(tampered)
	tamperPath := filepath.Join(tmp, "tamper.lock.json")
	_ = os.WriteFile(tamperPath, tb, 0644)
	if _, err := smt.ApplyProofLock(checkIRE(t, "mid.ire", src), tamperPath); err == nil {
		t.Fatal("expected error on tampered vc_sha256")
	}

	// Tamper 2: non-PROVED status.
	badStatus := pl
	badStatus.Entries = append([]smt.ProofLockEntry(nil), pl.Entries...)
	badStatus.Entries[0].Status = "UNVERIFIED"
	sb, _ := json.Marshal(badStatus)
	statusPath := filepath.Join(tmp, "status.lock.json")
	_ = os.WriteFile(statusPath, sb, 0644)
	if _, err := smt.ApplyProofLock(checkIRE(t, "mid.ire", src), statusPath); err == nil {
		t.Fatal("expected error on non-PROVED status")
	}

	validEntryJSON, err := json.Marshal(pl.Entries[:1])
	if err != nil {
		t.Fatal(err)
	}

	// Tamper 3: unknown JSON field.
	unkPath := filepath.Join(tmp, "unk.lock.json")
	_ = os.WriteFile(unkPath, []byte(`{"version":1,"logic":"QF_BV","solver":"z3","extra":true,"entries":`+string(validEntryJSON)+`}`), 0644)
	if _, err := smt.ApplyProofLock(checkIRE(t, "mid.ire", src), unkPath); err == nil {
		t.Fatal("expected error on unknown JSON field")
	} else if !strings.Contains(err.Error(), `unknown field "extra"`) {
		t.Fatalf("expected unknown field error before entries check, got %v", err)
	}

	// Tamper 4: duplicate JSON key.
	dupPath := filepath.Join(tmp, "dup.lock.json")
	_ = os.WriteFile(dupPath, []byte(`{"version":1,"version":1,"logic":"QF_BV","solver":"z3","entries":`+string(validEntryJSON)+`}`), 0644)
	if _, err := smt.ApplyProofLock(checkIRE(t, "mid.ire", src), dupPath); err == nil {
		t.Fatal("expected error on duplicate JSON key")
	} else if !strings.Contains(err.Error(), `duplicate JSON key "version"`) {
		t.Fatalf("expected duplicate JSON key error before entries check, got %v", err)
	}

	// Tamper 5: modified source expression invalidates existing lock.
	changedSrc := strings.Replace(src, "a <= b", "a <= b", 1)
	changedSrc = strings.Replace(changedSrc, "/ 2", "/ 1", 1)
	if _, err := smt.ApplyProofLock(checkIRE(t, "mid.ire", changedSrc), lockPath); err == nil {
		t.Fatal("expected error when source expression changed relative to proof lock")
	} else if strings.Contains(err.Error(), "expected ") {
		t.Fatalf("proof lock mismatch leaked expected digest: %v", err)
	}
}
