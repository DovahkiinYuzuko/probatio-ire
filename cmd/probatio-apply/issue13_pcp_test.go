package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"path/filepath"
	"probatio-ire/runtime/rt"
	"strings"
	"testing"
)

func sha256HexBytes(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

func TestIssue13PlanProofMetaCompatibilityAndRejection(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "cfg.json")
	orig := []byte("{\n  \"count\": 1\n}\n")
	if err := os.WriteFile(cfgPath, orig, 0644); err != nil {
		t.Fatal(err)
	}
	cfgSHA := sha256HexBytes(orig)
	lockObj := rt.ProofLock{
		Version: 1,
		Logic:   "QF_BV",
		Solver:  rt.LeanBVSolverName,
		LeanProof: &rt.LeanProofMeta{
			Toolchain:           "leanprover/lean4:v4.37.1",
			Tactic:              "bv_decide",
			Axioms:              []string{"propext", "Classical.choice", "Quot.sound", "_native.bv_decide"},
			PreludeSHA256:       strings.Repeat("1", 64),
			CoreSoundnessSHA256: strings.Repeat("2", 64),
		},
		Entries: []rt.ProofLockEntry{
			{Func: "f", VCID: "vc_1", Kind: "overflow", Op: "+", File: "a.ire", Line: 1, Col: 1, Status: "PROVED", VCSHA256: strings.Repeat("3", 64), LeanVCFileSHA256: strings.Repeat("4", 64)},
			{Func: "f", VCID: "vc_2", Kind: "overflow", Op: "-", File: "a.ire", Line: 2, Col: 1, Status: "PROVED", VCSHA256: strings.Repeat("5", 64), LeanVCFileSHA256: strings.Repeat("6", 64)},
			{Func: "f", VCID: "vc_3", Kind: "overflow", Op: "*", File: "a.ire", Line: 3, Col: 1, Status: "PROVED", VCSHA256: strings.Repeat("7", 64), LeanVCFileSHA256: strings.Repeat("8", 64)},
			{Func: "f", VCID: "vc_4", Kind: "overflow", Op: "/", File: "a.ire", Line: 4, Col: 1, Status: "PROVED", VCSHA256: strings.Repeat("9", 64), LeanVCFileSHA256: strings.Repeat("a", 64)},
		},
	}
	lockRaw, err := json.MarshalIndent(lockObj, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	lockPath := filepath.Join(dir, "proof.lock.json")
	if err := os.WriteFile(lockPath, lockRaw, 0644); err != nil {
		t.Fatal(err)
	}
	lockSHA := sha256HexBytes(lockRaw)

	basePlan := func(name string, extra map[string]any) string {
		m := map[string]any{
			"dry_run": true,
			"count":   1,
			"files": []any{
				map[string]any{"schema": "Cfg", "file": "cfg.json", "sha256": cfgSHA},
			},
			"schemas": map[string]any{
				"Cfg": map[string]any{
					"file": "cfg.json",
					"fields": []any{
						map[string]any{"path": "count", "base": "int"},
					},
				},
			},
			"reads": []any{},
			"plan": []any{
				map[string]any{
					"flow":   "main",
					"schema": "Cfg",
					"file":   "cfg.json",
					"op":     "set",
					"key":    "count",
					"allow":  []any{"count"},
					"new":    "2",
				},
			},
		}
		for k, v := range extra {
			m[k] = v
		}
		b, err := json.MarshalIndent(m, "", "  ")
		if err != nil {
			t.Fatal(err)
		}
		p := filepath.Join(dir, name+".json")
		if err := os.WriteFile(p, b, 0644); err != nil {
			t.Fatal(err)
		}
		return p
	}

	// 1. Existing plan without proof_meta stays accepted with --allow-no-policy.
	legacyPlan := basePlan("legacy", nil)
	res, err := applyPlanWithOptions(legacyPlan, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true})
	if err != nil {
		t.Fatalf("legacy plan rejected: %v", err)
	}
	if res.ProofVerifier != "" {
		t.Fatalf("expected empty proof verifier on legacy plan, got %q", res.ProofVerifier)
	}

	// 2. Valid lean-bv-decide proof_meta passes policy pinning.
	goodMeta := map[string]any{
		"verifier":          "lean-bv-decide",
		"logic":             "QF_BV",
		"proof_lock_sha256": lockSHA,
		"lean_toolchain":    "leanprover/lean4:v4.37.1",
		"axioms":            []any{"propext", "Classical.choice", "Quot.sound", "_native.bv_decide"},
		"verified_vcs":      4,
		"kernel_checked":    true,
	}
	goodPlan := basePlan("good", map[string]any{"proof_meta": goodMeta})
	polPath := filepath.Join(dir, "policy.json")
	polBytes, err := json.MarshalIndent(map[string]any{
		"policy_version": 2,
		"allowed_files":  []any{"cfg.json"},
		"schemas": map[string]any{
			"Cfg": map[string]any{
				"file": "cfg.json",
				"fields": []any{
					map[string]any{"path": "count", "base": "int"},
				},
			},
		},
		"require_proof_verifier":    "lean-bv-decide",
		"require_proof_lock_sha256": lockSHA,
	}, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(polPath, polBytes, 0644); err != nil {
		t.Fatal(err)
	}
	// Self-declared proof_meta without --proof-lock must be rejected under require_proof_* policy.
	if _, err := applyPlanWithOptions(goodPlan, applyOptions{BaseDir: dir, PolicyPath: polPath, CheckOnly: true}); err == nil {
		t.Fatalf("expected policy requiring proof_meta to reject missing --proof-lock")
	}
	res2, err := applyPlanWithOptions(goodPlan, applyOptions{BaseDir: dir, PolicyPath: polPath, ProofLockPath: lockPath, CheckOnly: true})
	if err != nil {
		t.Fatalf("valid proof_meta rejected: %v", err)
	}
	if res2.ProofVerifier != "lean-bv-decide" || res2.ProofLockSHA256 != lockSHA || res2.ProofVCs != 4 || !res2.ProofKernelChecked {
		t.Fatalf("unexpected applyResult proof fields: %+v", res2)
	}

	// 2b. Apply with --rollback-out preserves proof_meta so rollback passes same policy.
	rbDir := t.TempDir()
	rbCfg := filepath.Join(rbDir, "cfg.json")
	if err := os.WriteFile(rbCfg, orig, 0644); err != nil {
		t.Fatal(err)
	}
	rbOut := filepath.Join(rbDir, "rollback.json")
	if _, err := applyPlanWithOptions(goodPlan, applyOptions{BaseDir: rbDir, PolicyPath: polPath, ProofLockPath: lockPath, RollbackOut: rbOut}); err != nil {
		t.Fatalf("apply with rollback-out failed: %v", err)
	}
	rbCheck, err := applyPlanWithOptions(rbOut, applyOptions{BaseDir: rbDir, PolicyPath: polPath, ProofLockPath: lockPath, Rollback: true, CheckOnly: true})
	if err != nil {
		t.Fatalf("rollback check under require_proof_* policy failed: %v", err)
	}
	if rbCheck.ProofVerifier != "lean-bv-decide" || rbCheck.ProofLockSHA256 != lockSHA {
		t.Fatalf("rollback plan lost proof_meta: %+v", rbCheck)
	}

	// 3. Policy mismatch / missing proof_meta / kernel_checked=false must fail before mutating target.
	if _, err := applyPlanWithOptions(legacyPlan, applyOptions{BaseDir: dir, PolicyPath: polPath, ProofLockPath: lockPath}); err == nil {
		t.Fatalf("expected missing proof_meta to be rejected by policy")
	}
	uncheckedMeta := map[string]any{
		"verifier":          "lean-bv-decide",
		"logic":             "QF_BV",
		"proof_lock_sha256": lockSHA,
		"lean_toolchain":    "leanprover/lean4:v4.37.1",
		"verified_vcs":      4,
		"kernel_checked":    false,
	}
	if _, err := applyPlanWithOptions(basePlan("unchecked", map[string]any{"proof_meta": uncheckedMeta}), applyOptions{BaseDir: dir, PolicyPath: polPath, ProofLockPath: lockPath}); err == nil {
		t.Fatalf("expected kernel_checked=false to be rejected for lean-bv-decide policy")
	}
	shaOnlyPol := filepath.Join(dir, "policy_sha_only.json")
	shaOnlyBytes, err := json.MarshalIndent(map[string]any{
		"policy_version": 2,
		"allowed_files":  []any{"cfg.json"},
		"schemas": map[string]any{
			"Cfg": map[string]any{
				"file": "cfg.json",
				"fields": []any{
					map[string]any{"path": "count", "base": "int"},
				},
			},
		},
		"require_proof_lock_sha256": lockSHA,
	}, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(shaOnlyPol, shaOnlyBytes, 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := applyPlanWithOptions(basePlan("unchecked2", map[string]any{"proof_meta": uncheckedMeta}), applyOptions{BaseDir: dir, PolicyPath: shaOnlyPol, ProofLockPath: lockPath}); err == nil {
		t.Fatalf("expected kernel_checked=false to be rejected under require_proof_lock_sha256 alone")
	}
	wrongSHAPol := filepath.Join(dir, "policy_wrong_sha.json")
	wrongSHABytes, err := json.MarshalIndent(map[string]any{
		"policy_version": 2,
		"allowed_files":  []any{"cfg.json"},
		"schemas": map[string]any{
			"Cfg": map[string]any{
				"file": "cfg.json",
				"fields": []any{
					map[string]any{"path": "count", "base": "int"},
				},
			},
		},
		"require_proof_lock_sha256": strings.Repeat("b", 64),
	}, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(wrongSHAPol, wrongSHABytes, 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := applyPlanWithOptions(goodPlan, applyOptions{BaseDir: dir, PolicyPath: wrongSHAPol, ProofLockPath: lockPath}); err == nil {
		t.Fatalf("expected proof_lock_sha256 mismatch to be rejected")
	}
	badPolVerifier := filepath.Join(dir, "policy_bad_verifier.json")
	badPolBytes, err := json.MarshalIndent(map[string]any{
		"policy_version":         2,
		"allowed_files":          []any{"cfg.json"},
		"require_proof_verifier": "lean_bv_decide",
	}, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(badPolVerifier, badPolBytes, 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := loadPolicy(badPolVerifier); err == nil {
		t.Fatalf("expected non-canonical require_proof_verifier alias to be rejected")
	}

	// 4. Malformed proof_meta entries must be rejected strictly by decodePlan.
	badMetas := []map[string]any{
		{"verifier": "lean-bv-decide", "logic": "QF_BV", "proof_lock_sha256": lockSHA, "verified_vcs": 1, "kernel_checked": true},                                                    // missing lean_toolchain
		{"verifier": "lean-bv-decide", "logic": "QF_LRA", "proof_lock_sha256": lockSHA, "lean_toolchain": "v4.37.1", "verified_vcs": 1, "kernel_checked": true},                    // wrong logic
		{"verifier": "lean-bv-decide", "logic": "QF_BV", "proof_lock_sha256": "BAD", "lean_toolchain": "v4.37.1", "verified_vcs": 1, "kernel_checked": true},                       // bad hex
		{"verifier": "lean-bv-decide", "logic": "QF_BV", "proof_lock_sha256": lockSHA, "lean_toolchain": "v4.37.1", "verified_vcs": -1, "kernel_checked": true},                    // negative vcs
		{"verifier": "lean-bv-decide", "logic": "QF_BV", "proof_lock_sha256": lockSHA, "lean_toolchain": "v4.37.1", "verified_vcs": 1, "kernel_checked": true, "extra": 1},         // unknown field
		{"verifier": "lean-bv-decide", "logic": "QF_BV", "proof_lock_sha256": lockSHA, "lean_toolchain": "v4.37.1", "axioms": []any{"sorryAx"}, "verified_vcs": 1, "kernel_checked": true}, // forbidden axiom
		{"verifier": "lean-bv-decide", "logic": "QF_BV", "proof_lock_sha256": lockSHA, "lean_toolchain": "v4.37.1", "axioms": []any{"Lean.ofReduceBool"}, "verified_vcs": 1, "kernel_checked": true},
	}
	for i, bm := range badMetas {
		p := basePlan("bad", map[string]any{"proof_meta": bm})
		raw, rerr := os.ReadFile(p)
		if rerr != nil {
			t.Fatal(rerr)
		}
		node, err := rt.ParseStrictJSON(raw)
		if err != nil {
			t.Fatalf("case %d: unexpected strict JSON error: %v", i, err)
		}
		if _, err := decodePlan(node); err == nil {
			t.Errorf("case %d: expected decodePlan error for %+v", i, bm)
		}
	}

	// Ensure target file remained untouched.
	after, err := os.ReadFile(cfgPath)
	if err != nil {
		t.Fatal(err)
	}
	if string(after) != string(orig) {
		t.Fatalf("target file mutated despite rejected apply calls: got %q", string(after))
	}

	// 5. Monotonic policy lock blocks relaxing require_proof_verifier or require_proof_lock_sha256.
	basePol := &policyDoc{RequireProofVerifier: "lean-bv-decide", RequireProofLockSHA256: lockSHA}
	relaxedPol := &policyDoc{RequireProofVerifier: "z3", RequireProofLockSHA256: ""}
	vs := checkPolicyMonotonicLock(basePol, relaxedPol)
	if len(vs) < 2 {
		t.Fatalf("expected 2 monotonic lock violations, got %v", vs)
	}

	// 6. commonProofMeta keeps matching metadata and drops divergent metadata on rebase.
	pmA := &rt.PlanProofMeta{Verifier: "lean-bv-decide", Logic: "QF_BV", ProofLockSHA256: lockSHA, LeanToolchain: "leanprover/lean4:v4.37.1", VerifiedVCs: 4, KernelChecked: true}
	pmB := &rt.PlanProofMeta{Verifier: "lean-bv-decide", Logic: "QF_BV", ProofLockSHA256: strings.Repeat("c", 64), LeanToolchain: "leanprover/lean4:v4.37.1", VerifiedVCs: 2, KernelChecked: true}
	if got := commonProofMeta(nil, []*loadedPlan{{doc: &planDocument{ProofMeta: pmA}}, {doc: &planDocument{ProofMeta: pmA}}}); got == nil || got.ProofLockSHA256 != lockSHA {
		t.Fatalf("expected matching proof_meta preserved on rebase, got %+v", got)
	}
	if got := commonProofMeta(nil, []*loadedPlan{{doc: &planDocument{ProofMeta: pmA}}, {doc: &planDocument{ProofMeta: pmB}}}); got != nil {
		t.Fatalf("expected divergent proof_meta dropped on rebase, got %+v", got)
	}
}
