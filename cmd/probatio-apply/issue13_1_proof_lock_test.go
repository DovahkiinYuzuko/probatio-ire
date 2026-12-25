package main

import (
	"crypto/ed25519"
	"crypto/rand"
	"encoding/base64"
	"encoding/json"
	"os"
	"path/filepath"
	"probatio-ire/runtime/rt"
	"strings"
	"testing"
)

func mustWriteJSON(t *testing.T, path string, v any) []byte {
	t.Helper()
	b, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		t.Fatalf("marshal %s: %v", path, err)
	}
	b = append(b, '\n')
	if err := os.WriteFile(path, b, 0644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
	return b
}

func makeSignedProofLockFixture(t *testing.T, dir, name, fnName string, solver string, sign bool, priv ed25519.PrivateKey) (lockPath, lockSHA, kid string, pl rt.ProofLock) {
	t.Helper()
	entry := rt.ProofLockEntry{
		Func:     fnName,
		VCID:     "vc_1",
		Kind:     "overflow",
		Op:       "+",
		File:     "math.ire",
		Line:     10,
		Col:      5,
		Status:   "PROVED",
		VCSHA256: strings.Repeat("1", 64),
	}
	pl = rt.ProofLock{
		Version: 1,
		Logic:   "QF_BV",
		Solver:  solver,
		Entries: []rt.ProofLockEntry{entry},
	}
	if solver == rt.LeanBVSolverName {
		pl.LeanProof = &rt.LeanProofMeta{
			Toolchain:           "leanprover/lean4:v4.37.1",
			Tactic:              "bv_decide",
			Axioms:              []string{"Classical.choice", "Quot.sound", "_native.bv_decide", "propext"},
			PreludeSHA256:       strings.Repeat("2", 64),
			CoreSoundnessSHA256: strings.Repeat("3", 64),
		}
		pl.Entries[0].LeanVCFileSHA256 = strings.Repeat("4", 64)
	} else {
		seed := 0
		pl.SolverVersion = "Z3 version 5.1.0"
		pl.SolverFlags = []string{"-in", "-smt2"}
		pl.SolverSeed = &seed
	}
	if sign {
		pub := priv.Public().(ed25519.PublicKey)
		kid = rt.Ed25519KeyFingerprint(pub)
		pl.KeyID = kid
		sig := ed25519.Sign(priv, rt.ProofLockTranscript(pl))
		pl.Signature = base64.StdEncoding.EncodeToString(sig)
	}
	lockPath = filepath.Join(dir, name+".proof.lock.json")
	raw := mustWriteJSON(t, lockPath, pl)
	lockSHA = sha256HexBytes(raw)
	return lockPath, lockSHA, kid, pl
}

func writePubKeyFixture(t *testing.T, dir, name string, pub ed25519.PublicKey) (pubPath, kid string) {
	t.Helper()
	kid = rt.Ed25519KeyFingerprint(pub)
	pubPath = filepath.Join(dir, name+".pub.json")
	mustWriteJSON(t, pubPath, rt.PublicKeyFile{
		Version:      rt.Ed25519KeyFormatVersion,
		Algorithm:    rt.Ed25519Algorithm,
		KeyID:        kid,
		PublicKeyB64: base64.StdEncoding.EncodeToString(pub),
	})
	return pubPath, kid
}

func TestIssue13_1DirectProofLockVerificationAndAdversarialCases(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "cfg.json")
	orig := []byte("{\n  \"a\": 1,\n  \"b\": 2\n}\n")
	if err := os.WriteFile(cfgPath, orig, 0644); err != nil {
		t.Fatal(err)
	}
	cfgSHA := sha256HexBytes(orig)

	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	otherPub, _, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}

	pubPath, kid := writePubKeyFixture(t, dir, "signer", pub)
	otherPubPath, _ := writePubKeyFixture(t, dir, "other", otherPub)

	lockPath, lockSHA, _, pl := makeSignedProofLockFixture(t, dir, "lean_signed", "safeAdd", rt.LeanBVSolverName, true, priv)
	_, otherLockSHA, _, _ := makeSignedProofLockFixture(t, dir, "lean_other", "otherFunc", rt.LeanBVSolverName, true, priv)
	if otherLockSHA == lockSHA {
		t.Fatalf("fixture bug: otherLockSHA must differ from lockSHA")
	}
	unsignedLockPath, unsignedLockSHA, _, _ := makeSignedProofLockFixture(t, dir, "lean_unsigned", "safeAdd", rt.LeanBVSolverName, false, nil)
	z3LockPath, z3LockSHA, _, _ := makeSignedProofLockFixture(t, dir, "z3_signed", "safeAdd", "z3", true, priv)

	// Tampered signature copy (flip 1 byte).
	tamperedSig := pl
	sigBytes, err := base64.StdEncoding.DecodeString(pl.Signature)
	if err != nil {
		t.Fatal(err)
	}
	sigBytes[0] ^= 0xff
	tamperedSig.Signature = base64.StdEncoding.EncodeToString(sigBytes)
	tamperedSigPath := filepath.Join(dir, "tampered_sig.proof.lock.json")
	tamperedSigRaw := mustWriteJSON(t, tamperedSigPath, tamperedSig)
	tamperedSigSHA := sha256HexBytes(tamperedSigRaw)

	// Tampered payload copy (retains original signature).
	tamperedBody := pl
	tamperedBody.Entries = append([]rt.ProofLockEntry(nil), pl.Entries...)
	tamperedBody.Entries[0].Line = 999
	tamperedBodyPath := filepath.Join(dir, "tampered_body.proof.lock.json")
	tamperedBodyRaw := mustWriteJSON(t, tamperedBodyPath, tamperedBody)
	tamperedBodySHA := sha256HexBytes(tamperedBodyRaw)

	makePolicy := func(name string, extra map[string]any) string {
		m := map[string]any{
			"policy_version": 2,
			"allowed_files":  []any{"cfg.json"},
			"schemas": map[string]any{
				"Cfg": map[string]any{
					"file": "cfg.json",
					"fields": []any{
						map[string]any{"path": "a", "base": "int"},
						map[string]any{"path": "b", "base": "int"},
					},
				},
			},
		}
		for k, v := range extra {
			m[k] = v
		}
		p := filepath.Join(dir, name+".policy.json")
		mustWriteJSON(t, p, m)
		return p
	}

	makePlan := func(name, key, val string, meta *rt.PlanProofMeta) string {
		m := map[string]any{
			"dry_run": true,
			"count":   1,
			"files":   []any{map[string]any{"schema": "Cfg", "file": "cfg.json", "sha256": cfgSHA}},
			"schemas": map[string]any{
				"Cfg": map[string]any{
					"file": "cfg.json",
					"fields": []any{
						map[string]any{"path": "a", "base": "int"},
						map[string]any{"path": "b", "base": "int"},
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
					"key":    key,
					"allow":  []any{key},
					"new":    val,
				},
			},
		}
		if meta != nil {
			m["proof_meta"] = meta
		}
		p := filepath.Join(dir, name+".plan.json")
		mustWriteJSON(t, p, m)
		return p
	}

	validMeta := &rt.PlanProofMeta{
		Verifier:        rt.LeanBVSolverName,
		Logic:           "QF_BV",
		ProofLockSHA256: lockSHA,
		LeanToolchain:   "leanprover/lean4:v4.37.1",
		Axioms:          []string{"propext", "Classical.choice", "Quot.sound", "_native.bv_decide"},
		VerifiedVCs:     1,
		KernelChecked:   true,
		Signed:          true,
		KeyID:           kid,
	}
	z3Meta := &rt.PlanProofMeta{
		Verifier:        "z3",
		Logic:           "QF_BV",
		ProofLockSHA256: z3LockSHA,
		VerifiedVCs:     1,
		KernelChecked:   false,
		Signed:          true,
		KeyID:           kid,
	}

	signedPol := makePolicy("signed", map[string]any{
		"require_proof_verifier":    rt.LeanBVSolverName,
		"require_proof_lock_sha256": lockSHA,
		"require_proof_lock_signed": true,
		"require_proof_lock_key_id": kid,
	})
	z3Pol := makePolicy("z3", map[string]any{
		"require_proof_verifier":    "z3",
		"require_proof_lock_signed": true,
		"require_proof_lock_key_id": kid,
	})

	// 1. Positive path: signed lean-bv-decide lock passes --check-only.
	goodPlanA := makePlan("good_a", "a", "10", validMeta)
	res, err := applyPlanWithOptions(goodPlanA, applyOptions{
		BaseDir:          dir,
		PolicyPath:       signedPol,
		ProofLockPath:    lockPath,
		ProofLockPubPath: pubPath,
		CheckOnly:        true,
	})
	if err != nil {
		t.Fatalf("valid signed lean-bv-decide apply failed: %v", err)
	}
	if !res.ProofSignedVerified || res.ProofKeyID != kid || !res.ProofKernelChecked {
		t.Fatalf("unexpected proof verification result fields: %+v", res)
	}

	// Positive path: signed z3 lock passes --check-only.
	z3Plan := makePlan("good_z3", "a", "11", z3Meta)
	z3Res, err := applyPlanWithOptions(z3Plan, applyOptions{
		BaseDir:          dir,
		PolicyPath:       z3Pol,
		ProofLockPath:    z3LockPath,
		ProofLockPubPath: pubPath,
		CheckOnly:        true,
	})
	if err != nil {
		t.Fatalf("valid signed z3 apply failed: %v", err)
	}
	if !z3Res.ProofSignedVerified || z3Res.ProofKernelChecked {
		t.Fatalf("unexpected z3 proof verification result fields: %+v", z3Res)
	}

	// 2. Adversarial cases: all must fail with cfg.json unchanged.
	badCases := []struct {
		name string
		plan string
		opts applyOptions
	}{
		{
			name: "missing_proof_lock_with_signed_policy",
			plan: goodPlanA,
			opts: applyOptions{BaseDir: dir, PolicyPath: signedPol, ProofLockPubPath: pubPath},
		},
		{
			name: "missing_pub_with_signed_policy",
			plan: goodPlanA,
			opts: applyOptions{BaseDir: dir, PolicyPath: signedPol, ProofLockPath: lockPath},
		},
		{
			name: "pub_without_lock",
			plan: goodPlanA,
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPubPath: pubPath},
		},
		{
			name: "wrong_public_key",
			plan: goodPlanA,
			opts: applyOptions{BaseDir: dir, PolicyPath: signedPol, ProofLockPath: lockPath, ProofLockPubPath: otherPubPath},
		},
		{
			name: "forged_signature_byte",
			plan: makePlan("bad_sig", "a", "20", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: tamperedSigSHA,
				LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: validMeta.Axioms, VerifiedVCs: 1,
				KernelChecked: true, Signed: true, KeyID: kid,
			}),
			opts: applyOptions{BaseDir: dir, PolicyPath: makePolicy("p_sig", map[string]any{"require_proof_lock_signed": true}), ProofLockPath: tamperedSigPath, ProofLockPubPath: pubPath},
		},
		{
			name: "tampered_lock_payload_with_old_signature",
			plan: makePlan("bad_body", "a", "21", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: tamperedBodySHA,
				LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: validMeta.Axioms, VerifiedVCs: 1,
				KernelChecked: true, Signed: true, KeyID: kid,
			}),
			opts: applyOptions{BaseDir: dir, PolicyPath: makePolicy("p_body", map[string]any{"require_proof_lock_signed": true}), ProofLockPath: tamperedBodyPath, ProofLockPubPath: pubPath},
		},
		{
			name: "transplanted_other_lock",
			plan: makePlan("transplant", "a", "22", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: otherLockSHA,
				LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: validMeta.Axioms, VerifiedVCs: 1,
				KernelChecked: true, Signed: true, KeyID: kid,
			}),
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath},
		},
		{
			name: "unsigned_lock_rejected_by_pub",
			plan: makePlan("unsigned", "a", "23", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: unsignedLockSHA,
				LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: validMeta.Axioms, VerifiedVCs: 1,
				KernelChecked: true, Signed: false,
			}),
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: unsignedLockPath, ProofLockPubPath: pubPath},
		},
		{
			name: "forged_signed_true_on_unsigned_lock",
			plan: makePlan("forged_signed", "a", "24", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: unsignedLockSHA,
				LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: validMeta.Axioms, VerifiedVCs: 1,
				KernelChecked: true, Signed: true, KeyID: kid,
			}),
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: unsignedLockPath},
		},
		{
			name: "forged_verified_vcs",
			plan: makePlan("bad_vcs", "a", "25", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: lockSHA,
				LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: validMeta.Axioms, VerifiedVCs: 99,
				KernelChecked: true, Signed: true, KeyID: kid,
			}),
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath},
		},
		{
			name: "forged_axioms_subset",
			plan: makePlan("bad_axioms", "a", "26", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: lockSHA,
				LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: []string{"propext"}, VerifiedVCs: 1,
				KernelChecked: true, Signed: true, KeyID: kid,
			}),
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath},
		},
		{
			name: "forged_toolchain",
			plan: makePlan("bad_tc", "a", "27", &rt.PlanProofMeta{
				Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: lockSHA,
				LeanToolchain: "leanprover/lean4:v4.99.0", Axioms: validMeta.Axioms, VerifiedVCs: 1,
				KernelChecked: true, Signed: true, KeyID: kid,
			}),
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath},
		},
		{
			name: "plan_missing_proof_meta_with_explicit_lock",
			plan: makePlan("no_meta", "a", "28", nil),
			opts: applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: lockPath},
		},
		{
			name: "policy_key_id_mismatch",
			plan: goodPlanA,
			opts: applyOptions{
				BaseDir:          dir,
				PolicyPath:       makePolicy("wrong_kid", map[string]any{"require_proof_lock_key_id": strings.Repeat("f", 32)}),
				ProofLockPath:    lockPath,
				ProofLockPubPath: pubPath,
			},
		},
		{
			name: "rollback_out_collides_with_proof_lock",
			plan: goodPlanA,
			opts: applyOptions{
				BaseDir:          dir,
				PolicyPath:       signedPol,
				ProofLockPath:    lockPath,
				ProofLockPubPath: pubPath,
				RollbackOut:      lockPath,
			},
		},
		{
			name: "rebase_second_plan_missing_proof_meta",
			plan: goodPlanA,
			opts: applyOptions{
				BaseDir:          dir,
				PolicyPath:       signedPol,
				ProofLockPath:    lockPath,
				ProofLockPubPath: pubPath,
				Rebase:           true,
				ExtraPlans:       []string{makePlan("second_no_meta", "b", "30", nil)},
			},
		},
		{
			name: "rebase_second_plan_different_lock",
			plan: goodPlanA,
			opts: applyOptions{
				BaseDir:          dir,
				PolicyPath:       signedPol,
				ProofLockPath:    lockPath,
				ProofLockPubPath: pubPath,
				Rebase:           true,
				ExtraPlans: []string{makePlan("second_other", "b", "31", &rt.PlanProofMeta{
					Verifier: rt.LeanBVSolverName, Logic: "QF_BV", ProofLockSHA256: otherLockSHA,
					LeanToolchain: "leanprover/lean4:v4.37.1", Axioms: validMeta.Axioms, VerifiedVCs: 1,
					KernelChecked: true, Signed: true, KeyID: kid,
				})},
			},
		},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := applyPlanWithOptions(tc.plan, tc.opts); err == nil {
				t.Fatalf("expected failure for %s, got nil", tc.name)
			}
			after, rerr := os.ReadFile(cfgPath)
			if rerr != nil {
				t.Fatal(rerr)
			}
			if string(after) != string(orig) {
				t.Fatalf("target file mutated on rejected case %s", tc.name)
			}
		})
	}

	// 3. Rebase positive path + rollback under signed policy.
	rbDir := t.TempDir()
	rbCfg := filepath.Join(rbDir, "cfg.json")
	if err := os.WriteFile(rbCfg, orig, 0644); err != nil {
		t.Fatal(err)
	}
	goodPlanB := makePlan("good_b", "b", "20", validMeta)
	rbOut := filepath.Join(rbDir, "unified_rb.json")
	rbRes, err := applyRebasePlansWithOptions([]string{goodPlanA, goodPlanB}, applyOptions{
		BaseDir:          rbDir,
		PolicyPath:       signedPol,
		ProofLockPath:    lockPath,
		ProofLockPubPath: pubPath,
		Rebase:           true,
		RollbackOut:      rbOut,
	})
	if err != nil {
		t.Fatalf("signed rebase apply failed: %v", err)
	}
	if !rbRes.ProofSignedVerified || rbRes.PlansApplied != 2 {
		t.Fatalf("unexpected rebase result: %+v", rbRes)
	}
	// Rollback without --proof-lock under signed policy must fail.
	if _, err := applyPlanWithOptions(rbOut, applyOptions{BaseDir: rbDir, PolicyPath: signedPol, Rollback: true}); err == nil {
		t.Fatalf("expected rollback without --proof-lock to fail under signed policy")
	}
	// Rollback with valid --proof-lock and --proof-lock-pub succeeds.
	if _, err := applyPlanWithOptions(rbOut, applyOptions{BaseDir: rbDir, PolicyPath: signedPol, ProofLockPath: lockPath, ProofLockPubPath: pubPath, Rollback: true}); err != nil {
		t.Fatalf("signed rollback failed: %v", err)
	}

	// 3b. --rebase-after: prior plan missing proof_meta or wrong lock must fail under signed policy.
	rbAfterDir := t.TempDir()
	rbAfterCfg := filepath.Join(rbAfterDir, "cfg.json")
	if err := os.WriteFile(rbAfterCfg, orig, 0644); err != nil {
		t.Fatal(err)
	}
	priorNoMeta := makePlan("prior_no_meta", "a", "10", nil)
	rbAfterOut := filepath.Join(rbAfterDir, "rb_a.json")
	if _, err := applyPlanWithOptions(goodPlanA, applyOptions{BaseDir: rbAfterDir, PolicyPath: signedPol, ProofLockPath: lockPath, ProofLockPubPath: pubPath, RollbackOut: rbAfterOut}); err != nil {
		t.Fatalf("apply plan A for rebase-after failed: %v", err)
	}
	if _, err := applyRebasePlansWithOptions([]string{goodPlanB}, applyOptions{
		BaseDir:          rbAfterDir,
		PolicyPath:       signedPol,
		ProofLockPath:    lockPath,
		ProofLockPubPath: pubPath,
		RebaseAfter:      priorNoMeta,
		CheckOnly:        true,
	}); err == nil {
		t.Fatalf("expected --rebase-after with prior plan omitting proof_meta to fail")
	}
	if _, err := applyRebasePlansWithOptions([]string{goodPlanB}, applyOptions{
		BaseDir:          rbAfterDir,
		PolicyPath:       signedPol,
		ProofLockPath:    lockPath,
		ProofLockPubPath: pubPath,
		RebaseAfter:      rbAfterOut,
		CheckOnly:        true,
	}); err != nil {
		t.Fatalf("expected valid --rebase-after under signed policy to succeed: %v", err)
	}

	// 4. Policy monotonic lock blocks relaxing signed requirement or key_id.
	basePol := &policyDoc{RequireProofLockSigned: true, RequireProofLockKeyID: kid}
	relaxedPol := &policyDoc{RequireProofLockSigned: false, RequireProofLockKeyID: ""}
	vs := checkPolicyMonotonicLock(basePol, relaxedPol)
	if len(vs) < 2 {
		t.Fatalf("expected >= 2 monotonic lock violations, got %v", vs)
	}

	// 5. CLI flag check: --proof-lock-pub without --proof-lock exits 2.
	if code := runCLI([]string{"--proof-lock-pub", pubPath, goodPlanA}); code != 2 {
		t.Fatalf("expected exit 2 for --proof-lock-pub without --proof-lock, got %d", code)
	}

	// 7. Invalid policy require_proof_lock_key_id length rejected.
	badKidPol := makePolicy("bad_kid", map[string]any{"require_proof_lock_key_id": "abc"})
	if _, err := loadPolicy(badKidPol); err == nil {
		t.Fatalf("expected invalid require_proof_lock_key_id to be rejected")
	}

	// 6. Symlinked proof.lock.json must be rejected (in subtest so Windows privilege restriction stays scoped).
	t.Run("symlink_proof_lock_rejected", func(t *testing.T) {
		linkPath := filepath.Join(dir, "symlink.proof.lock.json")
		if serr := os.Symlink(lockPath, linkPath); serr != nil {
			t.Skipf("symlink creation unavailable: %v", serr)
		}
		if _, err := applyPlanWithOptions(goodPlanA, applyOptions{BaseDir: dir, AllowNoPolicy: true, ProofLockPath: linkPath}); err == nil {
			t.Fatalf("expected symlinked proof.lock.json to be rejected")
		}
	})
}

func TestIssue13_4HardeningRegressions(t *testing.T) {
	// 1. commonProofMeta must return nil when any plan or prior omits proof_meta.
	pmA := &rt.PlanProofMeta{
		Verifier:        rt.LeanBVSolverName,
		Logic:           "QF_BV",
		ProofLockSHA256: strings.Repeat("a", 64),
		LeanToolchain:   "leanprover/lean4:v4.37.1",
		VerifiedVCs:     1,
		KernelChecked:   true,
	}
	if got := commonProofMeta(nil, []*loadedPlan{{doc: &planDocument{ProofMeta: pmA}}, {doc: &planDocument{ProofMeta: nil}}}); got != nil {
		t.Fatalf("expected nil when second plan lacks proof_meta, got %+v", got)
	}
	if got := commonProofMeta(nil, []*loadedPlan{{doc: &planDocument{ProofMeta: nil}}, {doc: &planDocument{ProofMeta: pmA}}}); got != nil {
		t.Fatalf("expected nil when first plan lacks proof_meta, got %+v", got)
	}
	if got := commonProofMeta(&loadedPlan{doc: &planDocument{ProofMeta: nil}}, []*loadedPlan{{doc: &planDocument{ProofMeta: pmA}}}); got != nil {
		t.Fatalf("expected nil when prior lacks proof_meta, got %+v", got)
	}

	// 2. manifest_sha256 binding between signed proof.lock.json, plan.json, and policy.json.
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "cfg.json")
	orig := []byte("{\n  \"a\": 1\n}\n")
	if err := os.WriteFile(cfgPath, orig, 0644); err != nil {
		t.Fatal(err)
	}
	cfgSHA := sha256HexBytes(orig)
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	pubPath, kid := writePubKeyFixture(t, dir, "bind_pub", pub)
	wantManifest := strings.Repeat("e", 64)
	otherManifest := strings.Repeat("f", 64)

	lock := rt.ProofLock{
		Version:        1,
		Logic:          "QF_BV",
		Solver:         rt.LeanBVSolverName,
		ManifestSHA256: wantManifest,
		LeanProof: &rt.LeanProofMeta{
			Toolchain:           "leanprover/lean4:v4.37.1",
			Tactic:              "bv_decide",
			Axioms:              []string{"propext"},
			PreludeSHA256:       strings.Repeat("1", 64),
			PreludeCoreSHA256:   strings.Repeat("2", 64),
			CoreSoundnessSHA256: strings.Repeat("3", 64),
			LakefileSHA256:      strings.Repeat("4", 64),
			LakeManifestSHA256:  strings.Repeat("5", 64),
		},
		Entries: []rt.ProofLockEntry{{
			Func: "f", VCID: "vc_1", Kind: "overflow", Op: "+", File: "m.ire", Line: 1, Col: 1,
			Status: "PROVED", VCSHA256: strings.Repeat("6", 64), LeanVCFileSHA256: strings.Repeat("7", 64),
		}},
		KeyID: kid,
	}
	lock.Signature = base64.StdEncoding.EncodeToString(ed25519.Sign(priv, rt.ProofLockTranscript(lock)))
	lockPath := filepath.Join(dir, "bind.proof.lock.json")
	lockRaw := mustWriteJSON(t, lockPath, lock)
	lockSHA := sha256HexBytes(lockRaw)

	writePlan := func(name, manifestSHA string, axioms []string, keyID string) string {
		p := map[string]any{
			"dry_run": true,
			"count":   1,
			"files":   []any{map[string]any{"schema": "Cfg", "file": "cfg.json", "sha256": cfgSHA}},
			"schemas": map[string]any{
				"Cfg": map[string]any{
					"file": "cfg.json",
					"fields": []any{
						map[string]any{"path": "a", "base": "int"},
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
					"key":    "a",
					"allow":  []any{"a"},
					"new":    "2",
				},
			},
			"proof_meta": map[string]any{
				"verifier":          rt.LeanBVSolverName,
				"logic":             "QF_BV",
				"proof_lock_sha256": lockSHA,
				"lean_toolchain":    "leanprover/lean4:v4.37.1",
				"axioms":            axioms,
				"verified_vcs":      1,
				"kernel_checked":    true,
				"signed":            true,
				"key_id":            keyID,
			},
		}
		if manifestSHA != "" {
			p["manifest_sha256"] = manifestSHA
		}
		pp := filepath.Join(dir, name+".plan.json")
		mustWriteJSON(t, pp, p)
		return pp
	}
	polPath := filepath.Join(dir, "bind.policy.json")
	mustWriteJSON(t, polPath, map[string]any{
		"policy_version":            2,
		"manifest_sha256":           wantManifest,
		"allowed_files":             []any{"cfg.json"},
		"require_proof_verifier":    rt.LeanBVSolverName,
		"require_proof_lock_signed": true,
		"require_proof_lock_key_id": kid,
		"schemas": map[string]any{
			"Cfg": map[string]any{
				"file": "cfg.json",
				"fields": []any{
					map[string]any{"path": "a", "base": "int"},
				},
			},
		},
	})
	polNoManifestPath := filepath.Join(dir, "bind_nomanifest.policy.json")
	mustWriteJSON(t, polNoManifestPath, map[string]any{
		"policy_version":            2,
		"allowed_files":             []any{"cfg.json"},
		"require_proof_verifier":    rt.LeanBVSolverName,
		"require_proof_lock_signed": true,
		"require_proof_lock_key_id": kid,
		"schemas": map[string]any{
			"Cfg": map[string]any{
				"file": "cfg.json",
				"fields": []any{
					map[string]any{"path": "a", "base": "int"},
				},
			},
		},
	})

	okPlan := writePlan("ok", wantManifest, []string{"propext"}, kid)
	if _, err := applyPlanWithOptions(okPlan, applyOptions{
		BaseDir: dir, PolicyPath: polPath, CheckOnly: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath,
	}); err != nil {
		t.Fatalf("expected matching manifest_sha256 proof lock to pass: %v", err)
	}
	noManifestPlan := writePlan("no_manifest", "", []string{"propext"}, kid)
	if _, err := applyPlanWithOptions(noManifestPlan, applyOptions{
		BaseDir: dir, PolicyPath: polNoManifestPath, CheckOnly: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath,
	}); err == nil || !strings.Contains(err.Error(), "proof.lock pins manifest_sha256") {
		t.Fatalf("expected proof.lock manifest_sha256 missing rejection, got: %v", err)
	}
	badManifestPlan := writePlan("bad_manifest", otherManifest, []string{"propext"}, kid)
	if _, err := applyPlanWithOptions(badManifestPlan, applyOptions{
		BaseDir: dir, PolicyPath: polNoManifestPath, CheckOnly: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath,
	}); err == nil || !strings.Contains(err.Error(), "proof.lock manifest_sha256") {
		t.Fatalf("expected proof.lock manifest_sha256 mismatch rejection, got: %v", err)
	}
	dupAxPlan := writePlan("dup_ax", wantManifest, []string{"propext", "propext"}, kid)
	if _, err := applyPlanWithOptions(dupAxPlan, applyOptions{
		BaseDir: dir, PolicyPath: polPath, CheckOnly: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath,
	}); err == nil || !strings.Contains(err.Error(), "duplicate axiom") {
		t.Fatalf("expected duplicate proof_meta.axioms rejection, got: %v", err)
	}
	badKeyPlan := writePlan("bad_key", wantManifest, []string{"propext"}, "NOT-HEX")
	if _, err := applyPlanWithOptions(badKeyPlan, applyOptions{
		BaseDir: dir, PolicyPath: polPath, CheckOnly: true, ProofLockPath: lockPath, ProofLockPubPath: pubPath,
	}); err == nil || !strings.Contains(err.Error(), "32 lowercase hex") {
		t.Fatalf("expected non-hex proof_meta.key_id rejection, got: %v", err)
	}

	// 3. LoadProofLockBytes rejects tampered manifest_sha256, duplicate axioms, and bad key_id.
	badManifestLock := lock
	badManifestLock.ManifestSHA256 = "not-sha"
	badRaw, _ := json.Marshal(badManifestLock)
	if _, err := rt.LoadProofLockBytes("bad_manifest.json", badRaw); err == nil {
		t.Fatalf("expected invalid manifest_sha256 to be rejected")
	}
	dupAxLock := lock
	dupLP := *lock.LeanProof
	dupLP.Axioms = []string{"propext", "propext"}
	dupAxLock.LeanProof = &dupLP
	dupRaw, _ := json.Marshal(dupAxLock)
	if _, err := rt.LoadProofLockBytes("dup_ax.json", dupRaw); err == nil {
		t.Fatalf("expected duplicate lean_proof.axioms to be rejected")
	}
	badKeyLock := lock
	badKeyLock.KeyID = "UPPERCASE"
	bkRaw, _ := json.Marshal(badKeyLock)
	if _, err := rt.LoadProofLockBytes("bad_key.json", bkRaw); err == nil {
		t.Fatalf("expected non-hex key_id to be rejected")
	}
}
