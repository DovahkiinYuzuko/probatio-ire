package smt

import (
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"regexp"
	"strings"
	"testing"
	"time"
)

func checkIREForLean(t *testing.T, file, src string) *checker.CheckedProgram {
	t.Helper()
	f, pdiags := parser.ParseSource(file, src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	prog := &ast.Program{Files: []*ast.File{f}}
	cp, cdiags := checker.Check(prog)
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %v", cdiags)
	}
	return cp
}

func TestRenderLeanBVFileAndRejectUnsupported(t *testing.T) {
	u := &FuncUnit{
		Name:      "all_ops",
		Supported: true,
		Logic:     "QF_BV",
		Decls: []string{
			"(declare-const a (_ BitVec 64))",
			"(declare-const b (_ BitVec 64))",
			"(declare-const c Bool)",
		},
		Assumptions: []string{
			"(assert (and (bvsge a #x0000000000000000) (bvsle b #x000000000000000a)))",
			"(assert (=> c (not (= b #x0000000000000000))))",
		},
		VCs: []VC{
			{
				ID:      "vc_1",
				Kind:    "overflow",
				Op:      "+",
				Formula: "(or (add_ok a b) (sub_ok a b) (mul_ok a b) (neg_ok a) (div_ok a b) (mod_ok a b) (in_i64 (sext64 (ite c (bvadd a (bvsub (bvmul (bvsdiv a b) (bvsrem a b)) (bvneg a))) a))) (bvslt a b) (bvsgt b a) (bvsle (sext64 a) ((_ sign_extend 64) b)))",
			},
		},
	}
	src, thms, sha, err := RenderLeanBVFile(u, u.VCs)
	if err != nil {
		t.Fatalf("RenderLeanBVFile failed: %v", err)
	}
	if len(thms) != 1 || thms[0] != "vc_0" {
		t.Fatalf("unexpected theorem names: %v", thms)
	}
	if !isLowerSHA256Hex(sha) {
		t.Fatalf("invalid sha256: %q", sha)
	}
	for _, want := range []string{"smtSdiv", "smtSrem", "addOk", "subOk", "mulOk", "negOk", "divOk", "modOk", "inI64", "sext64", "bv_decide", "#print axioms vc_0"} {
		if !strings.Contains(src, want) {
			t.Fatalf("rendered Lean source missing %q:\n%s", want, src)
		}
	}
	// Single-VC SHA must be invariant to VC ID renumbering.
	vcRenamed := u.VCs[0]
	vcRenamed.ID = "vc_99"
	_, _, sha2, err := RenderLeanBVFile(u, []VC{vcRenamed})
	if err != nil || sha2 != sha {
		t.Fatalf("single-VC SHA should be invariant to vc_id change: err=%v sha1=%s sha2=%s", err, sha, sha2)
	}

	// Unsupported logic / sorts / operators / malformed truncated sexps / reserved helper collision must fail closed.
	badUnits := []*FuncUnit{
		{Name: "lra", Supported: true, Logic: "QF_LRA", VCs: []VC{{ID: "v0", Formula: "true"}}},
		{Name: "real_sort", Supported: true, Decls: []string{"(declare-const r Real)"}, VCs: []VC{{ID: "v0", Formula: "true"}}},
		{Name: "bad_op", Supported: true, Decls: []string{"(declare-const a (_ BitVec 64))"}, VCs: []VC{{ID: "v0", Formula: "(bvult a #x0000000000000001)"}}},
		{Name: "bad_width", Supported: true, Decls: []string{"(declare-const a (_ BitVec 32))"}, VCs: []VC{{ID: "v0", Formula: "true"}}},
		{Name: "truncated_sexp", Supported: true, Decls: []string{"(declare-const a (_ BitVec 64))"}, VCs: []VC{{ID: "v0", Formula: "(and (neg_ok a) (neg_ok a)"}}},
		{Name: "trailing_sexp", Supported: true, Decls: []string{"(declare-const a (_ BitVec 64))"}, VCs: []VC{{ID: "v0", Formula: "(neg_ok a) (neg_ok a)"}}},
		{Name: "reserved_decl", Supported: true, Decls: []string{"(declare-const min_i64_128 (_ BitVec 64))"}, VCs: []VC{{ID: "v0", Formula: "true"}}},
	}
	for _, bu := range badUnits {
		if _, _, _, err := RenderLeanBVFile(bu, bu.VCs); err == nil {
			t.Errorf("expected error for unsupported unit %q", bu.Name)
		}
	}
	// Canonical solver allowlist must reject versioned lean-bv-decide suffix bypass and aliases.
	for _, badSolver := range []string{"lean-bv-decide-1.0", "lean_bv_decide", "lean-bv"} {
		if IsLeanBVSolver(badSolver) {
			t.Errorf("IsLeanBVSolver must reject non-canonical %q", badSolver)
		}
		if _, ok := canonicalAllowedSolver(badSolver); ok {
			t.Errorf("canonicalAllowedSolver must reject %q", badSolver)
		}
	}
}

func TestParseAndValidateLeanAxioms(t *testing.T) {
	okOut := strings.Join([]string{
		"'vc_0' depends on axioms: [propext, Classical.choice, Quot.sound]",
		"'vc_1' depends on axioms: [propext,\n Classical.choice,\n Quot.sound,\n vc_1._native.bv_decide.ax_1_5]",
		"'vc_2' does not depend on any axioms",
	}, "\n")
	_, cats, err := ParseAndValidateLeanAxioms(okOut, []string{"vc_0", "vc_1", "vc_2"}, true)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wantCats := strings.Join([]string{"Classical.choice", "Quot.sound", "_native.bv_decide", "propext"}, ",")
	if strings.Join(cats, ",") != wantCats {
		t.Fatalf("categories mismatch: got %v want %s", cats, wantCats)
	}
	if _, _, err := ParseAndValidateLeanAxioms(okOut, []string{"vc_1"}, false); err == nil {
		t.Fatalf("expected _native.bv_decide axiom rejection when allowNativeBVDecide=false")
	}

	cases := []struct {
		name string
		out  string
		thms []string
	}{
		{"missing", "'vc_0' depends on axioms: [propext]", []string{"vc_0", "vc_1"}},
		{"sorry", "'vc_0' depends on axioms: [propext, sorryAx]", []string{"vc_0"}},
		{"ofReduceBool", "'vc_0' depends on axioms: [Lean.ofReduceBool]", []string{"vc_0"}},
		{"trustCompiler", "'vc_0' depends on axioms: [Lean.trustCompiler]", []string{"vc_0"}},
		{"customAxiom", "'vc_0' depends on axioms: [myCheatAxiom]", []string{"vc_0"}},
		{"wrongOwner", "'vc_0' depends on axioms: [other._native.bv_decide.ax_1_2]", []string{"vc_0"}},
		{"namespacedOwner", "'vc_0' depends on axioms: [evil.vc_0._native.bv_decide.ax_1_2]", []string{"vc_0"}},
		{"duplicateReport", "'vc_0' depends on axioms: [sorryAx]\n'vc_0' depends on axioms: [propext]", []string{"vc_0"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, _, err := ParseAndValidateLeanAxioms(tc.out, tc.thms, true); err == nil {
				t.Fatalf("expected rejection for %s", tc.name)
			}
		})
	}
}

func requireLeanToolchain(t *testing.T) {
	t.Helper()
	requireLean := os.Getenv("PROBATIO_REQUIRE_LEAN") == "1"
	if _, err := FindLeanProjectDir(); err != nil {
		if requireLean {
			t.Fatalf("PROBATIO_REQUIRE_LEAN=1 but formal/lean not available: %v", err)
		}
		t.Skipf("formal/lean not available: %v", err)
	}
	if _, err := exec.LookPath("lake"); err != nil {
		if requireLean {
			t.Fatalf("PROBATIO_REQUIRE_LEAN=1 but lake binary not found in PATH: %v", err)
		}
		t.Skipf("lake binary not found in PATH: %v", err)
	}
}

func TestLeanBVEndToEndSamplesAndTamperRejection(t *testing.T) {
	requireLeanToolchain(t)
	samples := []struct {
		name string
		src  string
	}{
		{
			name: "midpoint",
			src: `
fn midpoint(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    return a + (b - a) / 2
  }
  return 0
}
`,
		},
		{
			name: "pure_ledger_file",
			src:  "",
		},
		{
			name: "battle_core_file",
			src:  "",
		},
	}

	for _, tc := range samples {
		t.Run(tc.name, func(t *testing.T) {
			var cpPath string
			var srcText string
			if tc.src != "" {
				cpPath = tc.name + ".ire"
				srcText = tc.src
			} else {
				rel := filepath.Join("..", "..", "examples", strings.TrimSuffix(tc.name, "_file"), "main.ire")
				rawSrc, err := os.ReadFile(rel)
				if err != nil {
					t.Fatalf("read sample %s: %v", rel, err)
				}
				cpPath = rel
				srcText = string(rawSrc)
			}
			cp := checkIREForLean(t, cpPath, srcText)
			units := EmitProgram(cp)
			if len(units) == 0 {
				t.Fatalf("expected at least one QF_BV unit")
			}
			ctx, cancel := context.WithTimeout(context.Background(), 180*time.Second)
			defer cancel()
			results := CheckUnits(ctx, LeanBVSolverName, units)
			for _, fr := range results {
				if fr.Status != "PROVED" {
					t.Fatalf("unit %s status=%s reasons=%v results=%+v", fr.Name, fr.Status, fr.Reasons, fr.Results)
				}
			}

			pl, err := BuildProofLockFromResultsStrict(LeanBVSolverName, units, results)
			if err != nil {
				t.Fatalf("BuildProofLockFromResultsStrict failed: %v", err)
			}
			if pl.Solver != LeanBVSolverName || pl.LeanProof == nil || pl.LeanProof.Tactic != "bv_decide" {
				t.Fatalf("unexpected proof lock metadata: %+v", pl)
			}
			if !isLowerSHA256Hex(pl.LeanProof.CoreSoundnessSHA256) {
				t.Fatalf("missing core_soundness_sha256: %+v", pl.LeanProof)
			}
			if !isLowerSHA256Hex(pl.LeanProof.PreludeSHA256) {
				t.Fatalf("missing prelude_sha256: %+v", pl.LeanProof)
			}

			// Verify unsigned lock fails closed for untrusted promotion, yet VerifyProofLock succeeds.
			lockPath := filepath.Join(t.TempDir(), "proof.lock.json")
			raw, err := FormatProofLockJSON(pl)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(lockPath, raw, 0644); err != nil {
				t.Fatal(err)
			}
			if err := VerifyProofLock(cp, lockPath); err != nil {
				t.Fatalf("VerifyProofLock failed: %v", err)
			}
			// RequireMetadata must accept lean-bv-decide even without solver_seed.
			if err := VerifyProofLockWithPolicy(cp, lockPath, ProofLockPolicy{RequireMetadata: true}); err != nil {
				t.Fatalf("VerifyProofLockWithPolicy(RequireMetadata) failed: %v", err)
			}

			// Signed lock promotes ProvedSafeOps cleanly.
			pub, priv, err := ed25519.GenerateKey(rand.Reader)
			if err != nil {
				t.Fatal(err)
			}
			if err := SignProofLock(&pl, priv); err != nil {
				t.Fatalf("SignProofLock failed: %v", err)
			}
			signedPath := filepath.Join(t.TempDir(), "proof.signed.lock.json")
			signedRaw, err := FormatProofLockJSON(pl)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(signedPath, signedRaw, 0644); err != nil {
				t.Fatal(err)
			}
			applied, err := ApplyProofLockWithPolicy(cp, signedPath, ProofLockPolicy{
				PublicKey:        pub,
				RequireSignature: true,
			})
			if err != nil {
				t.Fatalf("ApplyProofLockWithPolicy failed: %v", err)
			}
			if tc.name == "midpoint" && applied == 0 {
				t.Fatalf("expected at least one newly promoted op for midpoint with signed lean-bv-decide proof lock")
			}
			if len(cp.ProvedSafeOps) == 0 {
				t.Fatalf("expected non-empty ProvedSafeOps after signed lean-bv-decide proof lock")
			}

			// Tamper checks (must fail closed, checking every write/encode error).
			writeLock := func(name string, candidate ProofLock) string {
				p := filepath.Join(t.TempDir(), name)
				b, jerr := FormatProofLockJSON(candidate)
				if jerr != nil {
					t.Fatalf("%s encode failed: %v", name, jerr)
				}
				if werr := os.WriteFile(p, b, 0644); werr != nil {
					t.Fatalf("%s write failed: %v", name, werr)
				}
				return p
			}

			tamperSHA := pl
			tamperSHA.Entries = append([]ProofLockEntry(nil), pl.Entries...)
			tamperSHA.Entries[0].LeanVCFileSHA256 = strings.Repeat("0", 64)
			tamperSHA.KeyID = ""
			tamperSHA.Signature = ""
			if err := VerifyProofLock(cp, writeLock("tamper_sha.json", tamperSHA)); err == nil {
				t.Fatalf("expected tampered lean_vc_file_sha256 to be rejected")
			}

			tamperPrelude := pl
			preludeMeta := *pl.LeanProof
			preludeMeta.PreludeSHA256 = strings.Repeat("1", 64)
			tamperPrelude.LeanProof = &preludeMeta
			tamperPrelude.KeyID = ""
			tamperPrelude.Signature = ""
			if err := VerifyProofLock(cp, writeLock("tamper_prelude.json", tamperPrelude)); err == nil {
				t.Fatalf("expected tampered prelude_sha256 to be rejected")
			}

			tamperCore := pl
			coreMeta := *pl.LeanProof
			coreMeta.CoreSoundnessSHA256 = strings.Repeat("2", 64)
			tamperCore.LeanProof = &coreMeta
			tamperCore.KeyID = ""
			tamperCore.Signature = ""
			if err := VerifyProofLock(cp, writeLock("tamper_core.json", tamperCore)); err == nil {
				t.Fatalf("expected tampered core_soundness_sha256 to be rejected")
			}

			tamperAxiom := pl
			metaCopy := *pl.LeanProof
			metaCopy.Axioms = []string{"propext", "sorryAx"}
			tamperAxiom.LeanProof = &metaCopy
			tamperAxiom.KeyID = ""
			tamperAxiom.Signature = ""
			if _, err := LoadProofLock(writeLock("tamper_axiom.json", tamperAxiom)); err == nil {
				t.Fatalf("expected sorryAx in lean_proof.axioms to be rejected")
			}

			tamperDropMeta := pl
			tamperDropMeta.LeanProof = nil
			tamperDropMeta.KeyID = ""
			tamperDropMeta.Signature = ""
			if _, err := LoadProofLock(writeLock("tamper_drop_meta.json", tamperDropMeta)); err == nil {
				t.Fatalf("expected lean-bv-decide proof lock without lean_proof to be rejected")
			}

			tamperNonLeanWithMeta := pl
			tamperNonLeanWithMeta.Solver = "z3"
			tamperNonLeanWithMeta.KeyID = ""
			tamperNonLeanWithMeta.Signature = ""
			if _, err := LoadProofLock(writeLock("tamper_z3_with_lean_meta.json", tamperNonLeanWithMeta)); err == nil {
				t.Fatalf("expected z3 proof lock carrying lean_proof to be rejected")
			}

			tamperVersionedSolver := pl
			tamperVersionedSolver.Solver = "lean-bv-decide-1.0"
			tamperVersionedSolver.KeyID = ""
			tamperVersionedSolver.Signature = ""
			if _, err := LoadProofLock(writeLock("tamper_versioned_solver.json", tamperVersionedSolver)); err == nil {
				t.Fatalf("expected versioned lean-bv-decide-1.0 proof lock to be rejected")
			}
		})
	}
}

func TestLeanBVRefutesOverflowAndMatchesSMTSdivZero(t *testing.T) {
	requireLeanToolchain(t)
	ctx, cancel := context.WithTimeout(context.Background(), 120*time.Second)
	defer cancel()

	// 1. Unconstrained add must NOT prove (counterexample).
	cp := checkIREForLean(t, "unsafe_add.ire", `
fn unsafeAdd(a: int, b: int) -> int {
  return a + b
}
`)
	units := EmitProgram(cp)
	if len(units) != 1 {
		t.Fatalf("expected 1 unit, got %d", len(units))
	}
	res := CheckUnitLeanBV(ctx, units[0])
	if res.Status != "COUNTEREXAMPLE" {
		t.Fatalf("expected COUNTEREXAMPLE for unsafeAdd, got status=%s reasons=%v results=%+v", res.Status, res.Reasons, res.Results)
	}

	// 2. SMT-LIB2 bvsdiv by zero must return -1 for positive dividend (NOT Lean BitVec.sdiv's 0).
	divZeroUnit := &FuncUnit{
		Name:      "smt_sdiv_zero",
		Supported: true,
		Logic:     "QF_BV",
		Decls:     []string{"(declare-const a (_ BitVec 64))"},
		Assumptions: []string{
			"(assert (bvsge a #x0000000000000000))",
		},
		VCs: []VC{
			{ID: "vc_0", Kind: "semantics", Formula: "(= (bvsdiv a #x0000000000000000) #xffffffffffffffff)"},
			{ID: "vc_1", Kind: "semantics", Formula: "(= (bvsrem a #x0000000000000000) a)"},
		},
	}
	divRes := CheckUnitLeanBV(ctx, divZeroUnit)
	if divRes.Status != "PROVED" {
		t.Fatalf("expected SMT-LIB2 bvsdiv/bvsrem zero semantics PROVED, got %s: %+v", divRes.Status, divRes)
	}
}

func stripLeanCommentsAndStrings(src string) string {
	out := make([]byte, 0, len(src))
	block := 0
	inStr := false
	for i := 0; i < len(src); {
		ch := src[i]
		if block > 0 {
			if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
				block++
				out = append(out, ' ', ' ')
				i += 2
				continue
			}
			if i+1 < len(src) && src[i] == '-' && src[i+1] == '/' {
				block--
				out = append(out, ' ', ' ')
				i += 2
				continue
			}
			if ch == '\n' {
				out = append(out, '\n')
			} else {
				out = append(out, ' ')
			}
			i++
			continue
		}
		if inStr {
			if ch == '\\' && i+1 < len(src) {
				if src[i+1] == '\n' {
					out = append(out, '\n')
				} else {
					out = append(out, ' ')
				}
				i += 2
				continue
			}
			if ch == '"' {
				inStr = false
			}
			if ch == '\n' {
				out = append(out, '\n')
			} else {
				out = append(out, ' ')
			}
			i++
			continue
		}
		if i+1 < len(src) && src[i] == '/' && src[i+1] == '-' {
			block = 1
			out = append(out, ' ', ' ')
			i += 2
			continue
		}
		if i+1 < len(src) && src[i] == '-' && src[i+1] == '-' {
			for i < len(src) && src[i] != '\n' {
				out = append(out, ' ')
				i++
			}
			continue
		}
		if ch == '"' {
			inStr = true
			out = append(out, ' ')
			i++
			continue
		}
		out = append(out, ch)
		i++
	}
	return string(out)
}

func TestFormalLeanContainsNoSorryAdmitOrAxiom(t *testing.T) {
	pdir, err := FindLeanProjectDir()
	if err != nil {
		t.Skipf("formal/lean not available: %v", err)
	}
	forbidden := regexp.MustCompile(`(?m)\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\bpartial\s+def\b|@\[\s*extern\b|@\[\s*implemented_by\b|\bLean\.ofReduceBool\b|\bLean\.trustCompiler\b|^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*axiom\s|\b(?:private|protected|noncomputable)\s+axiom\s`)
	checked := 0
	err = filepath.WalkDir(pdir, func(path string, d os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			if d.Name() == ".lake" {
				return filepath.SkipDir
			}
			return nil
		}
		if filepath.Ext(path) != ".lean" {
			return nil
		}
		raw, rerr := os.ReadFile(path)
		if rerr != nil {
			return rerr
		}
		checked++
		cleaned := stripLeanCommentsAndStrings(string(raw))
		if loc := forbidden.FindStringIndex(cleaned); loc != nil {
			t.Errorf("forbidden Lean construct in %s: %q", path, cleaned[loc[0]:loc[1]])
		}
		return nil
	})
	if err != nil {
		t.Fatalf("walk formal/lean failed: %v", err)
	}
	if checked == 0 {
		t.Fatalf("expected at least one .lean file under %s", pdir)
	}
}

func TestLeanBVHelperTransitiveClosureAndMulOkTimeoutAndTagProofs(t *testing.T) {
	// 1. Transitive helper closure derived from single leanHelperDirectDeps table.
	ctxHelper := newLeanTranslateCtx()
	ctxHelper.sorts["a"] = bvSort64
	ctxHelper.sorts["b"] = bvSort64
	ex, err := ctxHelper.translateExpr("(and (add_ok a b) (mod_ok a b))")
	if err != nil {
		t.Fatalf("translateExpr failed: %v", err)
	}
	if ex.sort != bvSortBool {
		t.Fatalf("expected Bool, got %s", ex.sort.leanType())
	}
	for _, want := range []string{"addOk", "inI64", "sext64", "minI64_128", "maxI64_128", "modOk", "divOk"} {
		if !ctxHelper.usedHelpers[want] {
			t.Errorf("missing transitively derived helper %q: %v", want, ctxHelper.usedHelpers)
		}
	}
	// Arity and sort errors stay strictly rejected.
	for _, bad := range []string{"(add_ok a)", "(add_ok a true)", "(neg_ok a a)", "(ite a a a)", "(= a true)", "(and)"} {
		if _, err := ctxHelper.translateExpr(bad); err == nil {
			t.Errorf("expected error for malformed expr %q", bad)
		}
	}

	requireLeanToolchain(t)

	// 2. 128-bit mul_ok timing (bounded PROVED) and timeout behavior (UNVERIFIED, no hang).
	t.Run("mul_ok_timing_and_timeout", func(t *testing.T) {
		boundedMul := &FuncUnit{
			Name:      "bounded_mul_ok",
			Supported: true,
			Logic:     "QF_BV",
			Decls: []string{
				"(declare-const a (_ BitVec 64))",
				"(declare-const b (_ BitVec 64))",
			},
			Assumptions: []string{
				"(assert (and (bvsge a #x0000000000000000) (bvsle a #x00000000000f4240)))",
				"(assert (and (bvsge b #x0000000000000000) (bvsle b #x00000000000f4240)))",
			},
			VCs: []VC{{ID: "vc_0", Kind: "overflow", Op: "*", Formula: "(mul_ok a b)"}},
		}
		start := time.Now()
		ctx, cancel := context.WithTimeout(context.Background(), 90*time.Second)
		defer cancel()
		res := CheckUnitLeanBV(ctx, boundedMul)
		t.Logf("bounded 128-bit mul_ok: status=%s elapsed=%s", res.Status, time.Since(start))
		if res.Status != "PROVED" {
			t.Fatalf("expected bounded mul_ok PROVED, got %+v", res)
		}

		// Tight deadline must return UNVERIFIED promptly (never hang or leak).
		startTO := time.Now()
		toCtx, toCancel := context.WithTimeout(context.Background(), 150*time.Millisecond)
		defer toCancel()
		toRes := CheckUnitLeanBV(toCtx, boundedMul)
		elapsedTO := time.Since(startTO)
		t.Logf("tight timeout mul_ok: status=%s elapsed=%s", toRes.Status, elapsedTO)
		if toRes.Status != "UNVERIFIED" {
			t.Fatalf("expected UNVERIFIED under 150ms deadline, got %+v", toRes)
		}
		if elapsedTO > 10*time.Second {
			t.Fatalf("timeout took too long: %s", elapsedTO)
		}
	})

	// 3. Pure QF_BV tag proves support, non-QF_BV UNVERIFIED boundary, and add_ok assumption difference.
	t.Run("tag_proves_qfbv_and_semantics_boundary", func(t *testing.T) {
		ctx, cancel := context.WithTimeout(context.Background(), 120*time.Second)
		defer cancel()

		// 3a. Pure QF_BV tag proves satisfied (note: flow arithmetic add_ok is assumed via assertUnderCurAct).
		cpOK := checkIREForLean(t, "tag_qfbv_ok.ire", `
tag SumGt(x: int, y: int) proves (x + y > x)
flow checkSum(x: int, y: int) -> Result<int, Error>
  produces SumGt(x, y)
{
  if y <= 0 {
    return Err(error("non-positive"))
  }
  return Ok(x + y)
}
`)
		tps := CheckTagProofs(ctx, cpOK, LeanBVSolverName)
		if len(tps) != 1 || tps[0].Status != "PROVED" || tps[0].Method != "solver" {
			t.Fatalf("expected pure QF_BV tag proof PROVED via solver (lean-bv-decide), got %+v", tps)
		}

		// 3b. Pure QF_BV tag proves violated -> COUNTEREXAMPLE.
		cpBad := checkIREForLean(t, "tag_qfbv_bad.ire", `
tag Positive(x: int) proves (x > 0)
flow badTag(x: int) -> Result<Unit, Error>
  produces Positive(x)
{
  if x < -10 {
    return Err(error("too low"))
  }
  return Ok(unit())
}
`)
		tpsBad := CheckTagProofs(ctx, cpBad, LeanBVSolverName)
		if len(tpsBad) != 1 || tpsBad[0].Status != "COUNTEREXAMPLE" {
			t.Fatalf("expected pure QF_BV violating tag proof COUNTEREXAMPLE, got %+v", tpsBad)
		}

		// 3c. Native string tag proves (QF_SLIA / ALL) stays explicitly UNVERIFIED.
		cpStr := checkIREForLean(t, "tag_str_unver.ire", `
tag LongEnough(s: string) proves (s != "")
flow strFlow(s: string) -> Result<Unit, Error>
  produces LongEnough(s)
{
  if len(s) < 2 {
    return Err(error("too short"))
  }
  return Ok(unit())
}
`)
		tpsStr := CheckTagProofs(ctx, cpStr, LeanBVSolverName)
		if len(tpsStr) != 1 || tpsStr[0].Status != "UNVERIFIED" {
			t.Fatalf("expected non-QF_BV string tag proof UNVERIFIED, got %+v", tpsStr)
		}
	})
}

func TestLeanBVHardeningRegressions(t *testing.T) {
	// 1. Forbidden syntax detector catches modified axioms, partial defs, spaced extern, and compiler axioms,
	//    while ignoring comments and string literals.
	forbidden := regexp.MustCompile(`(?m)\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\bpartial\s+def\b|@\[\s*extern\b|@\[\s*implemented_by\b|\bLean\.ofReduceBool\b|\bLean\.trustCompiler\b|^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*axiom\s|\b(?:private|protected|noncomputable)\s+axiom\s`)
	shouldCatch := []string{
		"private axiom secret : False",
		"protected axiom secret : False",
		"noncomputable axiom secret : False",
		"@[irreducible] axiom secret : False",
		"partial def loop : Nat := loop",
		`@[ extern "c_fn" ] def f : Nat := 0`,
		"theorem t : True := Lean.ofReduceBool",
		"theorem t : True := Lean.trustCompiler",
	}
	for _, sample := range shouldCatch {
		cleaned := stripLeanCommentsAndStrings(sample)
		if !forbidden.MatchString(cleaned) {
			t.Errorf("expected forbidden pattern to catch %q (cleaned=%q)", sample, cleaned)
		}
	}
	shouldAllow := []string{
		"-- private axiom commented : False",
		"/- sorry admit native_decide -/",
		`def s : String := "axiom fake : False"`,
	}
	for _, sample := range shouldAllow {
		cleaned := stripLeanCommentsAndStrings(sample)
		if forbidden.MatchString(cleaned) {
			t.Errorf("expected comments/strings to be ignored for %q (cleaned=%q)", sample, cleaned)
		}
	}

	// 2. camelCase prelude symbols are rejected as declare-const collisions.
	for _, sym := range []string{"addOk", "minI64_128", "smtSdiv", "inI64"} {
		u := &FuncUnit{
			Name: "collide_" + sym, Supported: true, Logic: "QF_BV",
			Decls: []string{fmt.Sprintf("(declare-const %s (_ BitVec 64))", sym)},
			VCs:   []VC{{ID: "vc_1", Formula: "true"}},
		}
		if _, _, _, err := RenderLeanBVFile(u, u.VCs); err == nil {
			t.Errorf("expected collision error for reserved prelude symbol %q", sym)
		}
	}

	// 3. Anchored #print axioms parser ignores non-line-start decoy text.
	if _, _, err := ParseAndValidateLeanAxioms("log: 'vc_0' depends on axioms: [propext]\n", []string{"vc_0"}, true); err == nil {
		t.Errorf("expected non-anchored #print axioms line to be ignored and fail as missing")
	}

	// 4. ReadLeanSupportInfo returns valid lowercase SHA-256 digests for all support files.
	pdir, err := FindLeanProjectDir()
	if err == nil {
		info, ierr := ReadLeanSupportInfo(pdir)
		if ierr != nil {
			t.Fatalf("ReadLeanSupportInfo: %v", ierr)
		}
		for name, dig := range map[string]string{
			"PreludeSHA256":       info.PreludeSHA256,
			"PreludeCoreSHA256":   info.PreludeCoreSHA256,
			"CoreSoundnessSHA256": info.CoreSoundnessSHA256,
			"LakefileSHA256":      info.LakefileSHA256,
			"LakeManifestSHA256":  info.LakeManifestSHA256,
		} {
			if !isLowerSHA256Hex(dig) {
				t.Errorf("%s is not valid lowercase SHA-256 hex: %q", name, dig)
			}
		}
	}
}
