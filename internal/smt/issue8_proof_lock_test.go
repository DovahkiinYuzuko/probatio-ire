package smt_test

import (
	"bufio"
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"probatio-ire/internal/codegen"
	"probatio-ire/internal/smt"
)

func init() {
	if os.Getenv("GO_WANT_HELPER_PROCESS") == "1" {
		runMockSolverMain()
	}
}

func runMockSolverMain() {
	if len(os.Args) >= 2 && os.Args[1] == "--version" {
		fmt.Println("mock-solver 1.0.0")
		os.Exit(0)
	}
	// Record received CLI args to a log file if requested.
	if argLog := os.Getenv("MOCK_SOLVER_ARGS_LOG"); argLog != "" {
		b, _ := json.Marshal(os.Args[1:])
		_ = os.WriteFile(argLog, b, 0644)
	}
	mode := os.Getenv("MOCK_SOLVER_MODE")
	reader := bufio.NewReader(os.Stdin)
	buf := make([]byte, 0, 4096)
	tmp := make([]byte, 1024)
	if mode == "oneshot_sat" || mode == "oneshot_unsat" {
		all, _ := io.ReadAll(reader)
		if mode == "oneshot_unsat" {
			fmt.Println("unsat")
		} else {
			fmt.Println("sat")
			if strings.Contains(string(all), "(get-value") {
				fmt.Println("((param_a #x0000000000000001) (param_b #x0000000000000002))")
			}
		}
		os.Exit(0)
	}
	// Incremental SMT-LIB2 loop: answer every (check-sat) and (get-value ...) until (exit) or EOF.
	for {
		n, err := reader.Read(tmp)
		if n > 0 {
			buf = append(buf, tmp[:n]...)
			for {
				s := string(buf)
				idxCheck := strings.Index(s, "(check-sat)")
				idxExit := strings.Index(s, "(exit)")
				idxGV := strings.Index(s, "(get-value")
				if idxExit >= 0 && (idxCheck < 0 || idxExit < idxCheck) && (idxGV < 0 || idxExit < idxGV) {
					os.Exit(0)
				}
				if idxGV >= 0 && (idxCheck < 0 || idxGV < idxCheck) {
					end := strings.Index(s[idxGV:], "))")
					if end < 0 {
						break
					}
					fmt.Println("((param_a #x0000000000000001) (param_b #x0000000000000002))")
					buf = buf[idxGV+end+2:]
					continue
				}
				if idxCheck >= 0 {
					if mode == "sat" {
						fmt.Println("sat")
					} else {
						fmt.Println("unsat")
					}
					buf = buf[idxCheck+len("(check-sat)"):]
					continue
				}
				break
			}
		}
		if err != nil {
			os.Exit(0)
		}
	}
}

func installMockSolver(t *testing.T, baseName string) (binPath string, argLog string) {
	t.Helper()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	name := baseName
	if runtime.GOOS == "windows" && !strings.HasSuffix(strings.ToLower(name), ".exe") {
		name += ".exe"
	}
	binPath = filepath.Join(dir, name)
	// Prefer a hard link to avoid copying the multi-MB test binary per subtest
	// (and triggering repeated AV scans on Windows); fall back to copying across volumes.
	if err := os.Link(exe, binPath); err != nil {
		data, rerr := os.ReadFile(exe)
		if rerr != nil {
			t.Fatal(rerr)
		}
		if werr := os.WriteFile(binPath, data, 0755); werr != nil {
			t.Fatal(werr)
		}
	}
	argLog = filepath.Join(dir, "args.json")
	return binPath, argLog
}

func TestIssue8EmptyProofLockRejected(t *testing.T) {
	src := `
type Small = int where 0..10
fn add(a: Small, b: Small) -> int {
  return a + b
}
`
	cp := checkIRE(t, "empty.ire", src)
	dir := t.TempDir()
	emptyPath := filepath.Join(dir, "empty.lock.json")
	if err := os.WriteFile(emptyPath, []byte(`{"version":1,"logic":"QF_BV","solver":"z3","entries":[]}`), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := smt.LoadProofLock(emptyPath); err == nil {
		t.Fatal("expected LoadProofLock to reject empty entries: []")
	}
	if err := smt.VerifyProofLock(cp, emptyPath); err == nil {
		t.Fatal("expected VerifyProofLock to reject empty entries: []")
	}
	if _, err := smt.ApplyProofLock(cp, emptyPath); err == nil {
		t.Fatal("expected ApplyProofLock to reject empty entries: []")
	}

	u := &smt.FuncUnit{
		Name:      "f",
		Supported: true,
		VCs:       []smt.VC{{ID: "f_vc_1", Kind: "overflow", Op: "+", File: "a.ire", Line: 1, Col: 1, Formula: "true"}},
	}
	if _, err := smt.BuildProofLockFromResultsStrict("z3", []*smt.FuncUnit{u}, []smt.FuncResult{
		{Name: "f", Results: []smt.VCResult{{ID: "f_vc_1", Status: "UNVERIFIED"}}},
	}); err == nil {
		t.Fatal("expected BuildProofLockFromResultsStrict to reject empty PROVED entries")
	}
}

func TestIssue8SolverSpecificFlagsAllAllowed(t *testing.T) {
	cases := []struct {
		name        string
		wantFlags   []string
		forbidFlags []string
	}{
		{name: "z3", wantFlags: []string{"-in", "-smt2"}},
		{name: "cvc5", wantFlags: []string{"--incremental", "--lang", "smt2"}},
		{name: "bitwuzla", wantFlags: []string{"--lang", "smt2", "--produce-models"}, forbidFlags: []string{"-in", "-smt2"}},
		{name: "yices-smt2", wantFlags: []string{"--incremental"}, forbidFlags: []string{"-in", "-smt2"}},
		{name: "boolector", wantFlags: []string{"--smt2", "--incremental"}, forbidFlags: []string{"-in", "-smt2"}},
	}

	src := `
type Small = int where 0..10
fn add(a: Small, b: Small) -> int {
  return a + b
}
`
	cp := checkIRE(t, "flags.ire", src)
	units := smt.EmitProgram(cp)
	if len(units) == 0 || len(units[0].VCs) == 0 {
		t.Fatal("expected at least 1 VC")
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			binPath, argLog := installMockSolver(t, tc.name)
			t.Setenv("GO_WANT_HELPER_PROCESS", "1")
			t.Setenv("MOCK_SOLVER_ARGS_LOG", argLog)
			t.Setenv("MOCK_SOLVER_MODE", "unsat")

			res := smt.CheckUnit(context.Background(), binPath, units[0])
			if res.Status != "PROVED" {
				t.Fatalf("%s: expected PROVED, got %s (results=%+v)", tc.name, res.Status, res.Results)
			}
			rawArgs, err := os.ReadFile(argLog)
			if err != nil {
				t.Fatalf("%s: missing solver args log: %v", tc.name, err)
			}
			var got []string
			if err := json.Unmarshal(rawArgs, &got); err != nil {
				t.Fatalf("%s: invalid args json %s: %v", tc.name, string(rawArgs), err)
			}
			if len(got) != len(tc.wantFlags) {
				t.Fatalf("%s: flags mismatch: got %v, want %v", tc.name, got, tc.wantFlags)
			}
			for i := range tc.wantFlags {
				if got[i] != tc.wantFlags[i] {
					t.Fatalf("%s: flag[%d] = %q, want %q (all=%v)", tc.name, i, got[i], tc.wantFlags[i], got)
				}
			}
			for _, f := range tc.forbidFlags {
				for _, g := range got {
					if g == f {
						t.Fatalf("%s: forbidden Z3 flag %q passed to solver (all=%v)", tc.name, f, got)
					}
				}
			}
		})
	}
}

func TestIssue8ProofLockSignatureAndSelfCheckHybrid(t *testing.T) {
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	otherPub, _, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()

	// Helper to forge a lock from freshly emitted VCs.
	forgeLock := func(src string, name string) (string, smt.ProofLock) {
		cp := checkIRE(t, name, src)
		units := smt.EmitProgram(cp)
		var results []smt.FuncResult
		for _, u := range units {
			if !u.Supported {
				continue
			}
			var vrs []smt.VCResult
			for _, vc := range u.VCs {
				vrs = append(vrs, smt.VCResult{ID: vc.ID, Status: "PROVED"})
			}
			results = append(results, smt.FuncResult{Name: u.Name, Status: "PROVED", Supported: true, Results: vrs})
		}
		pl, err := smt.BuildProofLockFromResultsStrict("z3", units, results)
		if err != nil {
			t.Fatalf("build forged lock: %v", err)
		}
		p := filepath.Join(dir, name+".lock.json")
		raw, err := smt.FormatProofLockJSON(pl)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, raw, 0644); err != nil {
			t.Fatal(err)
		}
		return p, pl
	}

	// 1. Forged lock claiming PROVED for unconstrained `a + b` MUST be rejected by self-check refutation!
	unsafeSrc := `
fn unsafeAdd(a: int, b: int) -> int {
  return a + b
}
`
	unsafeLockPath, unsafePL := forgeLock(unsafeSrc, "unsafe.ire")
	if _, err := smt.ApplyProofLock(checkIRE(t, "unsafe.ire", unsafeSrc), unsafeLockPath); err == nil {
		t.Fatal("expected forged lock for unconstrained a + b to be rejected by self-check refutation")
	}
	// Even with a valid signature, a refuted VC MUST be rejected!
	if err := smt.SignProofLock(&unsafePL, priv); err != nil {
		t.Fatal(err)
	}
	unsafeSignedPath := filepath.Join(dir, "unsafe_signed.lock.json")
	rawUnsafeSigned, _ := smt.FormatProofLockJSON(unsafePL)
	_ = os.WriteFile(unsafeSignedPath, rawUnsafeSigned, 0644)
	if _, err := smt.ApplyProofLockWithPolicy(checkIRE(t, "unsafe.ire", unsafeSrc), unsafeSignedPath, smt.ProofLockPolicy{
		PublicKey:        pub,
		RequireSignature: true,
	}); err == nil {
		t.Fatal("expected refuted VC to be rejected even when signed")
	}

	// 2. Valid midpoint VC `a + (b - a) / 2` under `a >= 0 && b >= 0 && a <= b` is self-proved even WITHOUT signature.
	midSrc := `
fn midpoint(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    return a + (b - a) / 2
  }
  return 0
}
`
	midLockPath, midPL := forgeLock(midSrc, "mid.ire")
	cpMid := checkIRE(t, "mid.ire", midSrc)
	applied, err := smt.ApplyProofLock(cpMid, midLockPath)
	if err != nil {
		t.Fatalf("expected midpoint unsigned lock to pass self-check, got %v", err)
	}
	if applied == 0 {
		t.Fatal("expected midpoint ops to be marked proved by self-check")
	}
	filesMid, err := codegen.EmitModule(cpMid, "probatio-ire-app")
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(filesMid["main.go"]), "rt.SafeAdd") {
		units := smt.EmitProgram(cpMid)
		for _, vc := range units[0].VCs {
			st, detail := smt.SelfCheckVC(units[0], vc)
			t.Logf("VC %s op=%s formula=%s -> %s (%s)", vc.ID, vc.Op, vc.Formula, st, detail)
		}
		t.Fatalf("expected rt.SafeAdd omitted after self-proved midpoint lock:\n%s", string(filesMid["main.go"]))
	}

	// Signature policy enforcement on midpoint lock:
	// - Unsigned when RequireSignature=true must fail.
	if _, err := smt.ApplyProofLockWithPolicy(checkIRE(t, "mid.ire", midSrc), midLockPath, smt.ProofLockPolicy{
		PublicKey:        pub,
		RequireSignature: true,
	}); err == nil {
		t.Fatal("expected unsigned lock to fail when RequireSignature=true")
	}
	// - Signed with matching key must pass.
	if err := smt.SignProofLock(&midPL, priv); err != nil {
		t.Fatal(err)
	}
	signedMidPath := filepath.Join(dir, "mid_signed.lock.json")
	rawSignedMid, _ := smt.FormatProofLockJSON(midPL)
	_ = os.WriteFile(signedMidPath, rawSignedMid, 0644)
	if _, err := smt.ApplyProofLockWithPolicy(checkIRE(t, "mid.ire", midSrc), signedMidPath, smt.ProofLockPolicy{
		PublicKey:        pub,
		RequireSignature: true,
	}); err != nil {
		t.Fatalf("expected valid signed lock to pass, got %v", err)
	}
	// - Wrong public key must fail.
	if _, err := smt.ApplyProofLockWithPolicy(checkIRE(t, "mid.ire", midSrc), signedMidPath, smt.ProofLockPolicy{
		PublicKey:        otherPub,
		RequireSignature: true,
	}); err == nil {
		t.Fatal("expected wrong public key to fail signature verification")
	}
	// - Tampered signature / half-present key_id must fail.
	halfPL := midPL
	halfPL.Signature = ""
	halfRaw, _ := smt.FormatProofLockJSON(halfPL)
	halfPath := filepath.Join(dir, "half.lock.json")
	_ = os.WriteFile(halfPath, halfRaw, 0644)
	if _, err := smt.LoadProofLock(halfPath); err == nil {
		t.Fatal("expected half-present key_id/signature to be rejected")
	}
	tamperPL := midPL
	if tamperPL.Signature[0] == 'A' {
		tamperPL.Signature = "B" + tamperPL.Signature[1:]
	} else {
		tamperPL.Signature = "A" + tamperPL.Signature[1:]
	}
	tamperRaw, _ := smt.FormatProofLockJSON(tamperPL)
	tamperPath := filepath.Join(dir, "tamper_sig.lock.json")
	_ = os.WriteFile(tamperPath, tamperRaw, 0644)
	if _, err := smt.ApplyProofLockWithPolicy(checkIRE(t, "mid.ire", midSrc), tamperPath, smt.ProofLockPolicy{
		PublicKey:        pub,
		RequireSignature: true,
	}); err == nil {
		t.Fatal("expected tampered signature to fail verification")
	}

	// 3. Complex VC outside lightweight self-checker:
	//    When unsigned, ApplyProofLock keeps runtime protection (applied == 0, no error).
	//    When signed, ApplyProofLockWithPolicy marks ProvedSafeOps.
	nlSrc := `
fn safeSumProd(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a + b <= 100 {
    return a * b
  }
  return 0
}
`
	nlLockPath, nlPL := forgeLock(nlSrc, "nl.ire")
	cpNLUnsigned := checkIRE(t, "nl.ire", nlSrc)
	appliedNL, err := smt.ApplyProofLock(cpNLUnsigned, nlLockPath)
	if err != nil {
		t.Fatalf("unexpected error for unsigned nonlinear lock: %v", err)
	}
	if appliedNL != 0 {
		t.Fatalf("expected unsigned lock for VC outside lightweight self-check to keep runtime protection (applied=0), got %d", appliedNL)
	}
	if err := smt.SignProofLock(&nlPL, priv); err != nil {
		t.Fatal(err)
	}
	nlSignedPath := filepath.Join(dir, "nl_signed.lock.json")
	rawNLSigned, _ := smt.FormatProofLockJSON(nlPL)
	_ = os.WriteFile(nlSignedPath, rawNLSigned, 0644)
	cpNLSigned := checkIRE(t, "nl.ire", nlSrc)
	appliedNLSigned, err := smt.ApplyProofLockWithPolicy(cpNLSigned, nlSignedPath, smt.ProofLockPolicy{
		PublicKey:        pub,
		RequireSignature: true,
	})
	if err != nil {
		t.Fatalf("expected signed nonlinear lock to pass, got %v", err)
	}
	if appliedNLSigned == 0 {
		t.Fatal("expected signed nonlinear lock to mark ProvedSafeOps")
	}
}
