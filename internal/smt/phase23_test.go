package smt

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"strconv"
	"strings"
	"testing"
	"time"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/types"
)

func requireZ3(t *testing.T) string {
	t.Helper()
	p, err := exec.LookPath("z3")
	if err != nil {
		if _, stErr := os.Stat("/usr/local/bin/z3"); stErr == nil {
			return "/usr/local/bin/z3"
		}
		t.Skip("z3 not installed")
	}
	return p
}

func parseAndCheckIRE(t *testing.T, file, src string) *checker.CheckedProgram {
	t.Helper()
	f, pdiags := parser.ParseSource(file, src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed (%s): %v", file, pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check failed (%s): %v", file, cdiags)
	}
	return cp
}

func TestVCExprHashSemanticInvarianceAndShiftedLock(t *testing.T) {
	u := &FuncUnit{
		Name:        "add_safe",
		Supported:   true,
		Decls:       []string{"(declare-const param_x (_ BitVec 64))"},
		Assumptions: []string{"(assert (bvsge param_x #x0000000000000000))"},
	}
	baseVC := VC{
		ID:      "add_safe_vc_1",
		Kind:    "overflow",
		Op:      "+",
		File:    "a.ire",
		Line:    10,
		Col:     5,
		Formula: "(add_ok param_x #x0000000000000001)",
	}
	baseHash := VCExprHash("add_safe", u, baseVC)

	// Invariant to File, Line, Col.
	movedVC := baseVC
	movedVC.File = "subdir_renamed.ire"
	movedVC.Line = 247
	movedVC.Col = 41
	if got := VCExprHash("add_safe", u, movedVC); got != baseHash {
		t.Fatalf("VCExprHash changed on file/line/col move: got %s, want %s", got, baseHash)
	}

	// Sensitive to Formula, Assumptions, Decls, Op, Kind, and fnName.
	mutations := []struct {
		name string
		fn   string
		unit *FuncUnit
		vc   VC
	}{
		{
			name: "formula",
			fn:   "add_safe",
			unit: u,
			vc: func() VC {
				v := baseVC
				v.Formula = "(add_ok param_x #x0000000000000002)"
				return v
			}(),
		},
		{
			name: "assumptions",
			fn:   "add_safe",
			unit: &FuncUnit{
				Name:        u.Name,
				Decls:       u.Decls,
				Assumptions: []string{"(assert (bvsgt param_x #x0000000000000000))"},
			},
			vc: baseVC,
		},
		{
			name: "decls",
			fn:   "add_safe",
			unit: &FuncUnit{
				Name:        u.Name,
				Decls:       []string{"(declare-const param_y (_ BitVec 64))"},
				Assumptions: u.Assumptions,
			},
			vc: baseVC,
		},
		{
			name: "op",
			fn:   "add_safe",
			unit: u,
			vc: func() VC {
				v := baseVC
				v.Op = "-"
				return v
			}(),
		},
		{
			name: "kind",
			fn:   "add_safe",
			unit: u,
			vc: func() VC {
				v := baseVC
				v.Kind = "div_zero_or_overflow"
				return v
			}(),
		},
		{
			name: "fnName",
			fn:   "other_fn",
			unit: u,
			vc:   baseVC,
		},
	}
	for _, tc := range mutations {
		if got := VCExprHash(tc.fn, tc.unit, tc.vc); got == baseHash {
			t.Errorf("VCExprHash failed to change when %s changed", tc.name)
		}
	}

	// VerifyProofLock and ApplyProofLock succeed after inserting comments, shifting lines/cols, and renaming file.
	z3 := requireZ3(t)
	origSrc := `
fn midpoint(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    return a + (b - a) / 2
  }
  return 0
}
`
	shiftedSrc := `
// Leading banner comment line 1
// Leading banner comment line 2
// Leading banner comment line 3

fn midpoint(a: int, b: int) -> int {
      // Indentation and line numbers changed below
      if a >= 0 && b >= 0 && a <= b {
            return   a + (b - a) / 2
      }
      return 0
}
`
	cpOrig := parseAndCheckIRE(t, "mid.ire", origSrc)
	pl, err := BuildProofLock(context.Background(), cpOrig, z3)
	if err != nil {
		t.Fatalf("BuildProofLock failed: %v", err)
	}
	raw, err := FormatProofLockJSON(pl)
	if err != nil {
		t.Fatalf("FormatProofLockJSON failed: %v", err)
	}
	lockPath := filepath.Join(t.TempDir(), "proof.lock.json")
	if err := os.WriteFile(lockPath, raw, 0644); err != nil {
		t.Fatal(err)
	}

	cpShifted := parseAndCheckIRE(t, "mid_shifted.ire", shiftedSrc)
	if err := VerifyProofLock(cpShifted, lockPath); err != nil {
		t.Fatalf("VerifyProofLock failed on comment-shifted source: %v", err)
	}
	applied, err := ApplyProofLock(cpShifted, lockPath)
	if err != nil {
		t.Fatalf("ApplyProofLock failed on comment-shifted source: %v", err)
	}
	if applied == 0 {
		t.Fatal("expected ApplyProofLock to mark shifted ops proved")
	}
	// Original entry metadata preserves informational location from generation time.
	if pl.Entries[0].File != "mid.ire" || pl.Entries[0].Line <= 0 || pl.Entries[0].Col <= 0 {
		t.Fatalf("expected informational file/line/col preserved on entry, got %+v", pl.Entries[0])
	}

	// Duplicate identical VCs in one function: multiset matching enforces exact cardinality.
	dupSrc := `
fn dup(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    let x = a + (b - a) / 2
    let y = a + (b - a) / 2
    return x
  }
  return 0
}
`
	dupShifted := `
// shifted comment
fn dup(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    // inner comment
    let x = a + (b - a) / 2
    // another comment
    let y = a + (b - a) / 2
    return x
  }
  return 0
}
`
	cpDup := parseAndCheckIRE(t, "dup.ire", dupSrc)
	dupLock, err := BuildProofLock(context.Background(), cpDup, z3)
	if err != nil {
		t.Fatalf("BuildProofLock(dup) failed: %v", err)
	}
	if len(dupLock.Entries) != 6 {
		t.Fatalf("expected 6 entries for dup, got %d", len(dupLock.Entries))
	}
	hashCounts := make(map[string]int)
	for _, en := range dupLock.Entries {
		hashCounts[en.VCSHA256]++
	}
	foundPair := false
	for _, c := range hashCounts {
		if c == 2 {
			foundPair = true
		}
	}
	if !foundPair {
		t.Fatalf("expected duplicate identical semantic hashes in dup lock, got counts %v", hashCounts)
	}
	dupPath := filepath.Join(t.TempDir(), "dup.lock.json")
	dupRaw, err := FormatProofLockJSON(dupLock)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(dupPath, dupRaw, 0644); err != nil {
		t.Fatal(err)
	}
	cpDupShifted := parseAndCheckIRE(t, "dup.ire", dupShifted)
	if err := VerifyProofLock(cpDupShifted, dupPath); err != nil {
		t.Fatalf("VerifyProofLock failed on shifted duplicate VCs: %v", err)
	}
	if gotApplied, err := ApplyProofLock(cpDupShifted, dupPath); err != nil || gotApplied < 2 {
		t.Fatalf("ApplyProofLock on shifted duplicate VCs: applied=%d err=%v (want >=2, nil)", gotApplied, err)
	}
	// Adding a third copy with distinct VCID must be rejected (cardinality exceeded).
	extraLock := dupLock
	extra := dupLock.Entries[0]
	extra.VCID = "dup_vc_99"
	extraLock.Entries = append(append([]ProofLockEntry(nil), dupLock.Entries...), extra)
	extraRaw, _ := json.Marshal(extraLock)
	extraPath := filepath.Join(t.TempDir(), "extra.lock.json")
	_ = os.WriteFile(extraPath, extraRaw, 0644)
	if err := VerifyProofLock(parseAndCheckIRE(t, "dup.ire", dupSrc), extraPath); err == nil {
		t.Fatal("expected VerifyProofLock to reject excess duplicate VC entry")
	}
}

func TestProofLockSolverMetadata(t *testing.T) {
	z3 := requireZ3(t)
	src := `
fn inc(a: int) -> int {
  if a >= 0 && a <= 100 {
    return a + 1
  }
  return 0
}
`
	cp := parseAndCheckIRE(t, "inc.ire", src)
	pl, err := BuildProofLock(context.Background(), cp, z3)
	if err != nil {
		t.Fatalf("BuildProofLock failed: %v", err)
	}
	if normalizeBinaryBase(pl.Solver) != "z3" {
		t.Fatalf("expected normalized Solver=z3, got %q", pl.Solver)
	}
	if !strings.Contains(pl.SolverVersion, "Z3") {
		t.Fatalf("expected non-empty Z3 SolverVersion, got %q", pl.SolverVersion)
	}
	wantFlags := []string{"-in", "-smt2"}
	if !reflect.DeepEqual(pl.SolverFlags, wantFlags) {
		t.Fatalf("expected SolverFlags=%v, got %v", wantFlags, pl.SolverFlags)
	}
	if pl.SolverSeed == nil || *pl.SolverSeed != 0 {
		t.Fatalf("expected SolverSeed=0, got %v", pl.SolverSeed)
	}

	raw, err := FormatProofLockJSON(pl)
	if err != nil {
		t.Fatal(err)
	}
	lockPath := filepath.Join(t.TempDir(), "meta.lock.json")
	if err := os.WriteFile(lockPath, raw, 0644); err != nil {
		t.Fatal(err)
	}
	loaded, err := LoadProofLock(lockPath)
	if err != nil {
		t.Fatalf("LoadProofLock failed: %v", err)
	}
	if loaded.SolverVersion != pl.SolverVersion || !reflect.DeepEqual(loaded.SolverFlags, pl.SolverFlags) || loaded.SolverSeed == nil || *loaded.SolverSeed != 0 {
		t.Fatalf("loaded metadata mismatch: got %+v, want %+v", loaded, pl)
	}

	// BuildProofLockFromResults populates metadata even when callers pass FuncResults without solver fields.
	units := EmitProgram(cp)
	bareResults := CheckUnits(context.Background(), z3, units)
	if bareResults[0].SolverVersion == "" || !reflect.DeepEqual(bareResults[0].SolverFlags, wantFlags) {
		t.Fatalf("expected CheckUnits to attach solver metadata onto FuncResult, got %+v", bareResults[0])
	}
	bareResults[0].SolverVersion = ""
	bareResults[0].SolverFlags = nil
	bareResults[0].SolverSeed = nil
	fromBare := BuildProofLockFromResults(z3, units, bareResults)
	if fromBare.SolverVersion == "" || !reflect.DeepEqual(fromBare.SolverFlags, wantFlags) || fromBare.SolverSeed == nil || *fromBare.SolverSeed != 0 {
		t.Fatalf("expected BuildProofLockFromResults fallback metadata, got %+v", fromBare)
	}

	// Legacy lock JSON without optional solver provenance fields still loads when entries is non-empty.
	legacyPath := filepath.Join(t.TempDir(), "legacy.lock.json")
	legacyEntryJSON, err := json.Marshal(pl.Entries[:1])
	if err != nil {
		t.Fatal(err)
	}
	legacyJSON := fmt.Sprintf(`{"version":1,"logic":"QF_BV","solver":"z3","entries":%s}`, string(legacyEntryJSON))
	if err := os.WriteFile(legacyPath, []byte(legacyJSON), 0644); err != nil {
		t.Fatal(err)
	}
	loadedLegacy, err := LoadProofLock(legacyPath)
	if err != nil {
		t.Fatalf("expected legacy proof lock without metadata fields to load, got %v", err)
	}
	if len(loadedLegacy.Entries) != 1 || loadedLegacy.SolverVersion != "" || len(loadedLegacy.SolverFlags) != 0 || loadedLegacy.SolverSeed != nil {
		t.Fatalf("unexpected legacy proof lock content: %+v", loadedLegacy)
	}
}

func TestLoadProofLockLegacyWithoutSolverMetadata(t *testing.T) {
	dir := t.TempDir()
	legacyPath := filepath.Join(dir, "legacy.lock.json")
	legacyJSON := `{"version":1,"logic":"QF_BV","solver":"z3","entries":[{"func":"midpoint","vc_id":"midpoint_vc_1","kind":"overflow","op":"+","file":"mid.ire","line":4,"col":14,"status":"PROVED","vc_sha256":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"}]}`
	if err := os.WriteFile(legacyPath, []byte(legacyJSON), 0644); err != nil {
		t.Fatal(err)
	}
	loaded, err := LoadProofLock(legacyPath)
	if err != nil {
		t.Fatalf("expected legacy proof lock without solver provenance fields to load, got %v", err)
	}
	if len(loaded.Entries) != 1 || loaded.SolverVersion != "" || len(loaded.SolverFlags) != 0 || loaded.SolverSeed != nil {
		t.Fatalf("unexpected legacy proof lock metadata/entries: %+v", loaded)
	}

	emptyPath := filepath.Join(dir, "empty.lock.json")
	if err := os.WriteFile(emptyPath, []byte(`{"version":1,"logic":"QF_BV","solver":"z3","entries":[]}`), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadProofLock(emptyPath); err == nil || !strings.Contains(err.Error(), "entries must be non-empty") {
		t.Fatalf("expected empty entries rejection, got %v", err)
	}
}

func buildMockExecutable(t *testing.T, dir, name, mainSrc string) string {
	t.Helper()
	if runtime.GOOS == "windows" && !strings.HasSuffix(strings.ToLower(name), ".exe") {
		name += ".exe"
	}
	outPath := filepath.Join(dir, name)
	srcPath := filepath.Join(t.TempDir(), "main.go")
	if err := os.WriteFile(srcPath, []byte(mainSrc), 0644); err != nil {
		t.Fatal(err)
	}
	goExe := "go"
	if runtime.GOOS == "windows" {
		goExe = "go.exe"
	}
	goBin := filepath.Join(runtime.GOROOT(), "bin", goExe)
	if _, err := os.Stat(goBin); err != nil {
		goBin = "go"
	}
	cmd := exec.Command(goBin, "build", "-o", outPath, srcPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build mock solver %s failed: %v\n%s", name, err, string(out))
	}
	return outPath
}

func TestIncrementalSolverParityRestartParallelAndTimeout(t *testing.T) {
	z3 := requireZ3(t)
	tmp := t.TempDir()

	// Unrecognized basename delegates to real z3 via the one-shot path for exact parity checks.
	oneShotWrapper := buildMockExecutable(t, tmp, "oneshot-solver", fmt.Sprintf(`package main

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
)

func main() {
	cmd := exec.Command(%q, os.Args[1:]...)
	cmd.Stdin = os.Stdin
	cmd.Stdout = os.Stdout
	cmd.Stderr = os.Stderr
	if err := cmd.Run(); err != nil {
		var ee *exec.ExitError
		if errors.As(err, &ee) {
			os.Exit(ee.ExitCode())
		}
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
`, z3))

	src := `
fn safe_multi(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    let m = a + (b - a) / 2
    let d = b - m
    return d
  }
  return 0
}

fn mixed_multi(a: int, b: int) -> int {
  if a >= 0 && a <= 10 {
    let ok = a + 5
    let bad = b + 1
    let ok2 = ok * 2
    return bad + ok2
  }
  return 0
}
`
	cp := parseAndCheckIRE(t, "parity.ire", src)
	for _, fn := range []string{"safe_multi", "mixed_multi"} {
		u, err := EmitFunction(cp, fn)
		if err != nil {
			t.Fatal(err)
		}
		if len(u.VCs) < 3 {
			t.Fatalf("expected >=3 VCs in %s, got %d", fn, len(u.VCs))
		}
		incRes := CheckUnit(context.Background(), z3, u)
		oneRes := CheckUnit(context.Background(), oneShotWrapper, u)
		if incRes.Status != oneRes.Status || len(incRes.Results) != len(oneRes.Results) {
			t.Fatalf("%s status mismatch: incremental=%+v oneshot=%+v", fn, incRes, oneRes)
		}
		for i := range incRes.Results {
			ir, or := incRes.Results[i], oneRes.Results[i]
			if ir.ID != or.ID || ir.Kind != or.Kind || ir.Op != or.Op || ir.Status != or.Status {
				t.Fatalf("%s VC[%d] mismatch: inc=%+v one=%+v", fn, i, ir, or)
			}
			if ir.Status == "COUNTEREXAMPLE" && len(ir.Counterexample) == 0 {
				t.Fatalf("%s VC[%d] incremental COUNTEREXAMPLE missing model values", fn, i)
			}
		}
	}

	// Incremental reuse + crash recovery: script named `z3` handles VC1=unsat, exits on VC2, restarts for VC3=unsat.
	countFile := filepath.Join(tmp, "spawns.log")
	crashZ3 := buildMockExecutable(t, tmp, "z3", fmt.Sprintf(`package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"
)

func main() {
	if len(os.Args) > 1 && os.Args[1] == "--version" {
		fmt.Println("Z3 fake crash")
		return
	}
	countFile := %q
	f, err := os.OpenFile(countFile, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0644)
	if err != nil {
		os.Exit(2)
	}
	_, _ = f.WriteString("spawn\n")
	_ = f.Close()
	raw, err := os.ReadFile(countFile)
	if err != nil {
		os.Exit(2)
	}
	n := len(strings.Split(strings.TrimSpace(string(raw)), "\n"))
	checks := 0
	sc := bufio.NewScanner(os.Stdin)
	for sc.Scan() {
		line := sc.Text()
		if line == "(check-sat)" {
			checks++
			if n == 1 && checks == 1 {
				fmt.Println("unsat")
			} else if n == 1 && checks == 2 {
				os.Exit(1)
			} else {
				fmt.Println("unsat")
			}
		} else if line == "(exit)" {
			return
		}
	}
}
`, countFile))
	synthUnit := &FuncUnit{
		Name:      "restart_fn",
		Supported: true,
		Decls:     []string{"(declare-const x (_ BitVec 64))"},
		VCs: []VC{
			{ID: "vc1", Kind: "overflow", Op: "+", Formula: "true"},
			{ID: "vc2", Kind: "overflow", Op: "+", Formula: "true"},
			{ID: "vc3", Kind: "overflow", Op: "+", Formula: "true"},
		},
	}
	crashRes := CheckUnit(context.Background(), crashZ3, synthUnit)
	if len(crashRes.Results) != 3 {
		t.Fatalf("expected 3 results, got %+v", crashRes)
	}
	if crashRes.Results[0].Status != "PROVED" || crashRes.Results[1].Status != "UNVERIFIED" || crashRes.Results[2].Status != "PROVED" {
		t.Fatalf("unexpected crash-recovery statuses: %+v", crashRes.Results)
	}
	spawnBytes, err := os.ReadFile(countFile)
	if err != nil {
		t.Fatal(err)
	}
	spawns := len(strings.Split(strings.TrimSpace(string(spawnBytes)), "\n"))
	if spawns != 2 {
		t.Fatalf("expected 2 incremental spawns (shared VC1+VC2, restart VC3), got %d", spawns)
	}

	// Unrecognized mock binary uses one-shot path cleanly without hanging.
	mockBin := buildMockExecutable(t, tmp, "mock-oneshot", `package main

import (
	"fmt"
	"io"
	"os"
)

func main() {
	_, _ = io.Copy(io.Discard, os.Stdin)
	fmt.Println("unsat")
}
`)
	mockRes := CheckUnit(context.Background(), mockBin, synthUnit)
	if mockRes.Status != "PROVED" || len(mockRes.Results) != 3 {
		t.Fatalf("expected mock one-shot PROVED, got %+v", mockRes)
	}

	// Parallel multi-unit CheckUnits & BuildProofLock determinism.
	var multiSrc strings.Builder
	for i := 0; i < 8; i++ {
		idx := strconv.Itoa(i)
		multiSrc.WriteString("fn f" + idx + "(a: int, b: int) -> int {\n")
		if i%2 == 0 {
			multiSrc.WriteString("  if a >= 0 && b >= 0 && a <= b { return a + (b - a) / 2 }\n")
			multiSrc.WriteString("  return 0\n}\n")
		} else {
			multiSrc.WriteString("  return a + b\n}\n")
		}
	}
	cpMulti := parseAndCheckIRE(t, "multi.ire", multiSrc.String())
	units := EmitProgram(cpMulti)
	resA := CheckUnits(context.Background(), z3, units)
	resB := CheckUnits(context.Background(), z3, units)
	if len(resA) != len(units) || len(resB) != len(units) {
		t.Fatalf("unexpected result lengths: %d, %d vs %d", len(resA), len(resB), len(units))
	}
	for i, u := range units {
		if resA[i].Name != u.Name || resB[i].Name != u.Name || resA[i].Status != resB[i].Status {
			t.Fatalf("non-deterministic unit ordering at %d: want %s, got %+v vs %+v", i, u.Name, resA[i], resB[i])
		}
	}
	lock1, err := BuildProofLock(context.Background(), cpMulti, z3)
	if err != nil {
		t.Fatal(err)
	}
	lock2, err := BuildProofLock(context.Background(), cpMulti, z3)
	if err != nil {
		t.Fatal(err)
	}
	j1, _ := FormatProofLockJSON(lock1)
	j2, _ := FormatProofLockJSON(lock2)
	if string(j1) != string(j2) {
		t.Fatalf("BuildProofLock output is not deterministic:\n%s\nvs\n%s", j1, j2)
	}

	// Timeout terminates solver process group cleanly with no lingering/zombie child process.
	hangDir := filepath.Join(tmp, "hang")
	if err := os.MkdirAll(hangDir, 0755); err != nil {
		t.Fatal(err)
	}
	pidFile := filepath.Join(tmp, "hang.pid")
	hangZ3 := buildMockExecutable(t, hangDir, "z3", fmt.Sprintf(`package main

import (
	"fmt"
	"os"
	"strconv"
	"time"
)

func main() {
	if len(os.Args) > 1 && os.Args[1] == "--version" {
		fmt.Println("Z3 fake hang")
		return
	}
	pidFile := %q
	tmpFile := pidFile + ".tmp"
	_ = os.WriteFile(tmpFile, []byte(strconv.Itoa(os.Getpid())+"\n"), 0644)
	_ = os.Rename(tmpFile, pidFile)
	time.Sleep(30 * time.Second)
}
`, pidFile))
	hangTimeout := 150 * time.Millisecond
	hangMaxElapsed := 3 * time.Second
	if runtime.GOOS == "windows" {
		hangTimeout = 1 * time.Second
		hangMaxElapsed = 6 * time.Second
	}
	tctx, cancel := context.WithTimeout(context.Background(), hangTimeout)
	defer cancel()
	start := time.Now()
	timeoutRes := CheckUnit(tctx, hangZ3, synthUnit)
	elapsed := time.Since(start)
	if elapsed > hangMaxElapsed {
		t.Fatalf("CheckUnit took too long to abort timed-out incremental solver: %v", elapsed)
	}
	if timeoutRes.Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED on timeout, got %+v", timeoutRes)
	}
	rawPID, err := os.ReadFile(pidFile)
	if err != nil {
		t.Fatalf("expected hang solver to record PID before timeout: %v", err)
	}
	pid, err := strconv.Atoi(strings.TrimSpace(string(rawPID)))
	if err != nil || pid <= 0 {
		t.Fatalf("invalid recorded pid %q: %v", string(rawPID), err)
	}
	// Direct child must be both SIGKILL'd and reaped via cmd.Wait() (strict ESRCH, not defunct zombie).
	if err := solverProcessGone(pid); err != nil {
		t.Fatalf("leaked or unreaped solver child pid=%d after timeout (kill err=%v)", pid, err)
	}

	// Also verify live Z3 handles an already-tight timeout without erroring out of contract.
	prevMax := runtime.GOMAXPROCS(2)
	defer runtime.GOMAXPROCS(prevMax)
	z3Ctx, z3Cancel := context.WithTimeout(context.Background(), 1*time.Nanosecond)
	defer z3Cancel()
	time.Sleep(1 * time.Millisecond)
	z3Timeout := CheckUnit(z3Ctx, z3, synthUnit)
	if z3Timeout.Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED for expired deadline against z3, got %+v", z3Timeout)
	}
}

func TestTagProofStringConstraintsWithZ3(t *testing.T) {
	z3 := requireZ3(t)

	cases := []struct {
		name       string
		src        string
		wantStatus string
		wantMethod string
		wantLogic  string
		wantCEKey  string
		wantCEVal  string
	}{
		{
			name: "nonempty_proved",
			src: `
type NonEmpty = string where nonempty
schema User @ "user.json" {
  name: NonEmpty
}
tag HasName proves (User.name != "")
flow check() -> Result<Unit, Error>
  read User.name
  produces HasName
{
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "nonempty_counterexample",
			src: `
type NonEmpty = string where nonempty
schema User @ "user.json" {
  name: NonEmpty
}
tag NotAlice proves (User.name != "alice")
flow check() -> Result<Unit, Error>
  read User.name
  produces NotAlice
{
  return Ok(unit())
}
`,
			wantStatus: "COUNTEREXAMPLE",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
			wantCEKey:  "User.name",
			wantCEVal:  `"alice"`,
		},
		{
			name: "len_range_proved",
			src: `
type Code = string where len(3..5)
schema S @ "s.json" {
  code: Code
}
tag ValidLen proves (S.code != "" && S.code != "ab" && S.code != "abcdef")
flow check() -> Result<Unit, Error>
  read S.code
  produces ValidLen
{
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "len_range_counterexample",
			src: `
type Code = string where len(3..5)
schema S @ "s.json" {
  code: Code
}
tag NotABC proves (S.code != "abc")
flow check() -> Result<Unit, Error>
  read S.code
  produces NotABC
{
  return Ok(unit())
}
`,
			wantStatus: "COUNTEREXAMPLE",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
			wantCEKey:  "S.code",
			wantCEVal:  `"abc"`,
		},
		{
			name: "len_guard_in_flow_proved",
			src: `
tag MinThree(s: string) proves (s != "hi" && s != "")
flow check(s: string) -> Result<Unit, Error>
  produces MinThree(s)
{
  if len(s) < 3 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "len_guard_in_flow_counterexample",
			src: `
tag NotHey(s: string) proves (s != "hey")
flow check(s: string) -> Result<Unit, Error>
  produces NotHey(s)
{
  if len(s) < 3 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantStatus: "COUNTEREXAMPLE",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
			wantCEKey:  "s",
			wantCEVal:  `"hey"`,
		},
		{
			name: "pattern_anchored_proved",
			src: `
type Ticket = string where pattern("^REL-[0-9]{2,4}$")
schema S @ "s.json" {
  id: Ticket
}
tag ValidTicket proves (S.id != "REL-1" && S.id != "BUG-12" && S.id != "xREL-12" && S.id != "REL-12345")
flow check() -> Result<Unit, Error>
  read S.id
  produces ValidTicket
{
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "pattern_anchored_counterexample",
			src: `
type Ticket = string where pattern("^REL-[0-9]{2,4}$")
schema S @ "s.json" {
  id: Ticket
}
tag NotRel42 proves (S.id != "REL-42")
flow check() -> Result<Unit, Error>
  read S.id
  produces NotRel42
{
  return Ok(unit())
}
`,
			wantStatus: "COUNTEREXAMPLE",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
			wantCEKey:  "S.id",
			wantCEVal:  `"REL-42"`,
		},
		{
			name: "pattern_alternation_and_shorthands_proved",
			src: `
type Color = string where pattern("^(red|green|blue)$")
schema S @ "s.json" {
  c: Color
}
tag IsRGB proves (S.c == "red" || S.c == "green" || S.c == "blue")
flow check() -> Result<Unit, Error>
  read S.c
  produces IsRGB
{
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "pattern_alternation_counterexample",
			src: `
type Color = string where pattern("^(red|green|blue)$")
schema S @ "s.json" {
  c: Color
}
tag IsRG proves (S.c == "red" || S.c == "green")
flow check() -> Result<Unit, Error>
  read S.c
  produces IsRG
{
  return Ok(unit())
}
`,
			wantStatus: "COUNTEREXAMPLE",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
			wantCEKey:  "S.c",
			wantCEVal:  `"blue"`,
		},
		{
			name: "pattern_unanchored_proved",
			src: `
type HasAbc = string where pattern("abc")
schema S @ "s.json" {
  msg: HasAbc
}
tag NotTooShort proves (S.msg != "" && S.msg != "ab")
flow check() -> Result<Unit, Error>
  read S.msg
  produces NotTooShort
{
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "pattern_unanchored_substring_counterexample",
			src: `
type HasAbc = string where pattern("abc")
schema S @ "s.json" {
  msg: HasAbc
}
tag NotWrapped proves (S.msg != "zzabczz")
flow check() -> Result<Unit, Error>
  read S.msg
  produces NotWrapped
{
  return Ok(unit())
}
`,
			wantStatus: "COUNTEREXAMPLE",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
			wantCEKey:  "S.msg",
			wantCEVal:  `"zzabczz"`,
		},
		{
			name: "pattern_negated_class_proved",
			src: `
type NoDigits = string where pattern("^[^0-9]+$")
schema S @ "s.json" {
  tag: NoDigits
}
tag Clean proves (S.tag != "" && S.tag != "a1b")
flow check() -> Result<Unit, Error>
  read S.tag
  produces Clean
{
  return Ok(unit())
}
`,
			wantStatus: "UNVERIFIED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "mixed_string_and_bitvec_proved",
			src: `
type Ticket = string where len(4..10), pattern("^REL-\\d+$")
schema Cfg @ "cfg.json" {
  ticket: Ticket
  cur: int
  cap: int
}
tag Ready(delta: int) proves (Cfg.ticket != "BAD" && Cfg.cur + delta <= Cfg.cap)
flow approve(d: int) -> Result<Unit, Error>
  read Cfg.ticket, Cfg.cur, Cfg.cap
  produces Ready(d)
{
  let cur = Cfg.cur.get()?
  let cap = Cfg.cap.get()?
  if cur + d > cap {
    return Err(error("over budget"))
  }
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "ALL",
		},
		{
			name: "pattern_special_chars_escaped_proved",
			src: `
type Quoted = string where contains("\""), prefix("a\\")
schema S @ "s.json" {
  v: Quoted
}
tag HasSpecials proves (S.v != "plain" && S.v != "a\\noquote" && S.v != "b\"nobackslash")
flow check() -> Result<Unit, Error>
  read S.v
  produces HasSpecials
{
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "exact_len_proved",
			src: `
type Pin = string where len(4..4), pattern("^\\d+$")
schema S @ "s.json" {
  pin: Pin
}
tag ValidPin proves (S.pin != "123" && S.pin != "12345" && S.pin != "12ab")
flow check() -> Result<Unit, Error>
  read S.pin
  produces ValidPin
{
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "let_len_indirect_int2bv_proved",
			src: `
tag MinFour(s: string) proves (s != "abc")
flow check(s: string) -> Result<Unit, Error>
  produces MinFour(s)
{
  let n = len(s)
  if n < 4 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "ALL",
		},
		{
			name: "len_compare_two_strings_qf_slia_proved",
			src: `
tag SameLenNotEmpty(a: string, b: string) proves (a != "" || b == "")
flow check(a: string, b: string) -> Result<Unit, Error>
  produces SameLenNotEmpty(a, b)
{
  if len(a) != len(b) {
    return Err(error("length mismatch"))
  }
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "QF_SLIA",
		},
		{
			name: "len_arith_uses_all_proved",
			src: `
tag MinThreeArith(s: string) proves (s != "hi" && s != "")
flow check(s: string) -> Result<Unit, Error>
  produces MinThreeArith(s)
{
  if len(s) + 1 < 4 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "ALL",
		},
		{
			name: "len_compare_int_param_uses_all_proved",
			src: `
tag AboveMin(s: string, limit: int) proves (limit < 3 || s != "hi")
flow check(s: string, limit: int) -> Result<Unit, Error>
  produces AboveMin(s, limit)
{
  if len(s) < limit {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantStatus: "PROVED",
			wantMethod: "solver",
			wantLogic:  "ALL",
		},
		{
			name: "unsupported_unicode_property_stays_unverified",
			src: `
type Letters = string where pattern("^\\p{L}+$")
schema S @ "s.json" {
  word: Letters
}
tag NotDigits proves (S.word != "123")
flow check() -> Result<Unit, Error>
  read S.word
  produces NotDigits
{
  return Ok(unit())
}
`,
			wantStatus: "UNVERIFIED",
			wantLogic:  "QF_SLIA",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cp := parseAndCheckIRE(t, tc.name+".ire", tc.src)
			if tc.wantLogic != "" {
				var fi *checker.FuncInfo
				var td *ast.TagDecl
				for _, fn := range cp.FuncOrder {
					if cp.Funcs[fn].Decl.IsFlow {
						fi = cp.Funcs[fn]
						base := checker.TagBaseName(fi.Produces[0])
						td = cp.TagDecls[base]
						break
					}
				}
				subst := map[string]string{}
				tp := cp.TagParamNames[td.Name]
				ap := checker.TagArgNames(fi.Produces[0])
				for i := 0; i < len(tp) && i < len(ap); i++ {
					subst[tp[i]] = ap[i]
				}
				u, _, _, errMsg := encodeFlowTagProof(cp, fi, td, subst)
				if errMsg != "" {
					t.Fatalf("unexpected encodeFlowTagProof error: %s", errMsg)
				}
				if u.Logic != tc.wantLogic {
					t.Fatalf("logic mismatch: got %q, want %q", u.Logic, tc.wantLogic)
				}
			}
			got := CheckTagProofs(context.Background(), cp, z3)
			if len(got) != 1 {
				t.Fatalf("expected 1 tag proof result, got %+v", got)
			}
			if got[0].Status != tc.wantStatus {
				t.Fatalf("status mismatch: got %+v, want %s", got[0], tc.wantStatus)
			}
			if tc.wantMethod != "" && got[0].Method != tc.wantMethod {
				t.Fatalf("method mismatch: got %q, want %q", got[0].Method, tc.wantMethod)
			}
			if tc.wantCEKey != "" && got[0].Counterexample[tc.wantCEKey] != tc.wantCEVal {
				t.Fatalf("counterexample[%q] = %q, want %q (full: %+v)", tc.wantCEKey, got[0].Counterexample[tc.wantCEKey], tc.wantCEVal, got[0].Counterexample)
			}
			if tc.wantStatus == "UNVERIFIED" && strings.TrimSpace(got[0].Detail) == "" {
				t.Fatalf("expected clear detail note for UNVERIFIED result: %+v", got[0])
			}
		})
	}

	// Verify pure QF_BV tag proofs without string constraints stay on the default QF_BV encoding.
	cpBV := parseAndCheckIRE(t, "bv_only.ire", `
type Role = "admin" | "viewer"
schema S @ "s.json" {
  role: Role
  x: int
}
tag IsAdmin proves (S.role == "admin" && S.x > 0)
flow f() -> Result<Unit, Error>
  read S.role, S.x
  produces IsAdmin
{
  let r = S.role.get()?
  let x = S.x.get()?
  if r != "admin" || x <= 0 {
    return Err(error("denied"))
  }
  return Ok(unit())
}
`)
	uBV, _, _, errMsg := encodeFlowTagProof(cpBV, cpBV.Funcs["f"], cpBV.TagDecls["IsAdmin"], map[string]string{})
	if errMsg != "" {
		t.Fatalf("unexpected encode error: %s", errMsg)
	}
	if uBV.Logic != "" && uBV.Logic != "QF_BV" {
		t.Fatalf("expected pure QF_BV encoding for unconstrained string union, got logic %q", uBV.Logic)
	}

	// Synthetic min_len / max_len constraint kinds verified live against Z3.
	cpMinMax := parseAndCheckIRE(t, "minmax.ire", `
type Bounded = string where nonempty
schema S @ "s.json" {
  s: Bounded
}
tag CheckMinMax proves (S.s != "ab" && S.s != "abcdef")
flow f() -> Result<Unit, Error>
  read S.s
  produces CheckMinMax
{
  return Ok(unit())
}
`)
	cpMinMax.Schemas["S"].FieldMap["s"].Type.Constraints = []ast.Constraint{
		{Kind: "min_len", MinInt: 3},
		{Kind: "max_len", MaxInt: 5},
	}
	mmRes := CheckTagProofs(context.Background(), cpMinMax, z3)
	if len(mmRes) != 1 || mmRes[0].Status != "PROVED" {
		t.Fatalf("expected min_len/max_len PROVED, got %+v", mmRes)
	}

	cpMinMaxFail := parseAndCheckIRE(t, "minmax_fail.ire", `
type Bounded = string where nonempty
schema S @ "s.json" {
  s: Bounded
}
tag CheckMinMaxFail proves (S.s != "abcd")
flow f() -> Result<Unit, Error>
  read S.s
  produces CheckMinMaxFail
{
  return Ok(unit())
}
`)
	cpMinMaxFail.Schemas["S"].FieldMap["s"].Type.Constraints = []ast.Constraint{
		{Kind: "min_len", MinInt: 3},
		{Kind: "max_len", MaxInt: 5},
	}
	mmFailRes := CheckTagProofs(context.Background(), cpMinMaxFail, z3)
	if len(mmFailRes) != 1 || mmFailRes[0].Status != "COUNTEREXAMPLE" {
		t.Fatalf("expected min_len/max_len COUNTEREXAMPLE, got %+v", mmFailRes)
	}

	// Unsupported regex features in target goal polarity MUST fail encoding (never simplify to "true" / PROVED).
	for _, pat := range []string{`^\p{L}+$`, `(?=foo)bar`, `(a)\1`, `\bword\b`, `(?m)^abc$`} {
		expr, reasons := encodeStringConstraints("param_s", []ast.Constraint{{Kind: "pattern", Arg: pat}}, true)
		if expr != "" || len(reasons) == 0 {
			t.Fatalf("pattern %q in goal polarity must be rejected as unsupported, got expr=%q reasons=%v", pat, expr, reasons)
		}
	}
}

func TestTagProofStrLenLogicSelection(t *testing.T) {
	cases := []struct {
		name       string
		src        string
		wantLogic  string
		wantInt2BV bool
	}{
		{
			name: "len_cmp_const_stays_qf_slia",
			src: `
tag MinThree(s: string) proves (s != "hi")
flow check(s: string) -> Result<Unit, Error>
  produces MinThree(s)
{
  if len(s) < 3 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantLogic:  "QF_SLIA",
			wantInt2BV: false,
		},
		{
			name: "len_cmp_two_strings_stays_qf_slia",
			src: `
tag SameLen(a: string, b: string) proves (a != "" || b == "")
flow check(a: string, b: string) -> Result<Unit, Error>
  produces SameLen(a, b)
{
  if len(a) != len(b) {
    return Err(error("mismatch"))
  }
  return Ok(unit())
}
`,
			wantLogic:  "QF_SLIA",
			wantInt2BV: false,
		},
		{
			name: "len_let_bind_uses_all",
			src: `
tag MinFour(s: string) proves (s != "abc")
flow check(s: string) -> Result<Unit, Error>
  produces MinFour(s)
{
  let n = len(s)
  if n < 4 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantLogic:  "ALL",
			wantInt2BV: true,
		},
		{
			name: "len_arith_uses_all",
			src: `
tag MinThreeArith(s: string) proves (s != "hi")
flow check(s: string) -> Result<Unit, Error>
  produces MinThreeArith(s)
{
  if len(s) + 1 < 4 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantLogic:  "ALL",
			wantInt2BV: true,
		},
		{
			name: "len_cmp_int_param_uses_all",
			src: `
tag AboveMin(s: string, limit: int) proves (limit < 3 || s != "hi")
flow check(s: string, limit: int) -> Result<Unit, Error>
  produces AboveMin(s, limit)
{
  if len(s) < limit {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`,
			wantLogic:  "ALL",
			wantInt2BV: true,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cp := parseAndCheckIRE(t, tc.name+".ire", tc.src)
			fi := cp.Funcs["check"]
			base := checker.TagBaseName(fi.Produces[0])
			td := cp.TagDecls[base]
			subst := map[string]string{}
			tp := cp.TagParamNames[td.Name]
			ap := checker.TagArgNames(fi.Produces[0])
			for i := 0; i < len(tp) && i < len(ap); i++ {
				subst[tp[i]] = ap[i]
			}
			u, _, _, errMsg := encodeFlowTagProof(cp, fi, td, subst)
			if errMsg != "" {
				t.Fatalf("unexpected encodeFlowTagProof error: %s", errMsg)
			}
			if u.Logic != tc.wantLogic {
				t.Fatalf("logic mismatch: got %q, want %q", u.Logic, tc.wantLogic)
			}
			var combined strings.Builder
			for _, d := range u.Decls {
				combined.WriteString(d)
				combined.WriteByte('\n')
			}
			for _, a := range u.Assumptions {
				combined.WriteString(a)
				combined.WriteByte('\n')
			}
			for _, vc := range u.VCs {
				combined.WriteString(vc.Formula)
				combined.WriteByte('\n')
			}
			smtText := combined.String()
			hasInt2BV := strings.Contains(smtText, "int2bv")
			if hasInt2BV != tc.wantInt2BV {
				t.Fatalf("int2bv presence mismatch: got %v, want %v\nSMT:\n%s", hasInt2BV, tc.wantInt2BV, smtText)
			}
			if !tc.wantInt2BV && strings.Contains(smtText, "BitVec") {
				t.Fatalf("QF_SLIA encoding must not reference BitVec:\n%s", smtText)
			}
		})
	}

	t.Run("lazy_int2bv_sets_usesBV_directly", func(t *testing.T) {
		fe := &flowEncoder{useNativeStrings: true}
		st := &flowState{
			temps: map[string]string{},
			tempMeta: map[string]coreTempMeta{
				"$t_len": {strLenArg: "param_s"},
				"$t_ok":  {isOk: true},
			},
		}
		expr, meta := fe.encodeCoreAtom(checker.CoreAtom{Kind: checker.CoreAtomTemp, Name: "$t_len"}, st, nil)
		if expr != "((_ int2bv 64) (str.len param_s))" || meta.strLenArg != "param_s" {
			t.Fatalf("unexpected lazy int2bv result: expr=%q meta=%+v", expr, meta)
		}
		if !fe.usesBV {
			t.Fatal("expected lazy int2bv materialization to set fe.usesBV = true")
		}
		if st.temps["$t_len"] != expr {
			t.Fatalf("expected lazy int2bv expression cached in st.temps, got %q", st.temps["$t_len"])
		}
		// Non-strLen metadata temp must not materialize int2bv.
		fe2 := &flowEncoder{useNativeStrings: true}
		expr2, _ := fe2.encodeCoreAtom(checker.CoreAtom{Kind: checker.CoreAtomTemp, Name: "$t_ok"}, st, types.TBool)
		if strings.Contains(expr2, "int2bv") || fe2.usesBV {
			t.Fatalf("unexpected int2bv materialization for non-strLen temp: expr=%q usesBV=%v", expr2, fe2.usesBV)
		}
	})
}

func TestSolverSpecDetectionAndBoundedWorkerPool(t *testing.T) {
	k, flags, seed, inc := solverSpec("/opt/bin/Z3.EXE")
	if k != "z3" || !inc || !reflect.DeepEqual(flags, []string{"-in", "-smt2"}) || seed == nil || *seed != 0 {
		t.Fatalf("unexpected z3.exe spec: kind=%q flags=%v seed=%v inc=%v", k, flags, seed, inc)
	}
	k, flags, seed, inc = solverSpec(`cvc5.exe`)
	if k != "cvc5" || !inc || !reflect.DeepEqual(flags, []string{"--incremental", "--lang", "smt2"}) || seed != nil {
		t.Fatalf("unexpected cvc5.exe spec: kind=%q flags=%v seed=%v inc=%v", k, flags, seed, inc)
	}
	k, _, _, inc = solverSpec("/tmp/fake-solver.sh")
	if k != "" || inc {
		t.Fatalf("expected unrecognized solver to stay one-shot, got kind=%q inc=%v", k, inc)
	}

	tmp := t.TempDir()
	activeDir := filepath.Join(tmp, "active")
	maxFile := filepath.Join(tmp, "max")
	lockDir := filepath.Join(tmp, "lock")
	if err := os.MkdirAll(activeDir, 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(maxFile, []byte("0\n"), 0644); err != nil {
		t.Fatal(err)
	}
	slowMock := buildMockExecutable(t, tmp, "slow-mock", fmt.Sprintf(`package main

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"
)

func main() {
	if len(os.Args) > 1 && os.Args[1] == "--version" {
		return
	}
	_, _ = io.Copy(io.Discard, os.Stdin)
	activeDir := %q
	maxFile := %q
	lockDir := %q
	me := filepath.Join(activeDir, strconv.Itoa(os.Getpid()))
	_ = os.WriteFile(me, nil, 0644)
	for os.Mkdir(lockDir, 0755) != nil {
		time.Sleep(time.Millisecond)
	}
	entries, _ := os.ReadDir(activeDir)
	cur := len(entries)
	prevRaw, _ := os.ReadFile(maxFile)
	prev, _ := strconv.Atoi(strings.TrimSpace(string(prevRaw)))
	if cur > prev {
		_ = os.WriteFile(maxFile, []byte(strconv.Itoa(cur)+"\n"), 0644)
	}
	_ = os.Remove(lockDir)
	time.Sleep(80 * time.Millisecond)
	_ = os.Remove(me)
	fmt.Println("unsat")
}
`, activeDir, maxFile, lockDir))
	prev := runtime.GOMAXPROCS(2)
	defer runtime.GOMAXPROCS(prev)

	units := make([]*FuncUnit, 6)
	for i := range units {
		units[i] = &FuncUnit{
			Name:      "u" + strconv.Itoa(i),
			Supported: true,
			VCs:       []VC{{ID: "vc1", Kind: "overflow", Op: "+", Formula: "true"}},
		}
	}
	res := CheckUnits(context.Background(), slowMock, units)
	if len(res) != 6 {
		t.Fatalf("expected 6 results, got %d", len(res))
	}
	for i, r := range res {
		if r.Name != units[i].Name || r.Status != "PROVED" {
			t.Fatalf("unexpected result[%d]: %+v", i, r)
		}
	}
	maxRaw, err := os.ReadFile(maxFile)
	if err != nil {
		t.Fatal(err)
	}
	maxConc, err := strconv.Atoi(strings.TrimSpace(string(maxRaw)))
	if err != nil {
		t.Fatalf("parse max concurrency %q: %v", string(maxRaw), err)
	}
	if maxConc < 1 {
		t.Fatalf("expected mock solver to record >=1 concurrent worker, got %d", maxConc)
	}
	if maxConc > 2 {
		t.Fatalf("worker pool exceeded GOMAXPROCS(2): observed max concurrency %d", maxConc)
	}
}
