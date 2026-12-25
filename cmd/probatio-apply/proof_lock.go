package main

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"probatio-ire/runtime/rt"
	"sort"
	"strings"
)

type loadedProofLock struct {
	path      string
	canonPath string
	info      os.FileInfo
	rawSHA    string
	pl        *rt.ProofLock
}

type loadedProofLockPub struct {
	path      string
	canonPath string
	info      os.FileInfo
	pub       ed25519.PublicKey
	keyID     string
}

func policyRequiresProofLock(pol *policyDoc) bool {
	if pol == nil {
		return false
	}
	return pol.RequireProofVerifier != "" ||
		pol.RequireProofLockSHA256 != "" ||
		pol.RequireProofLockSigned ||
		pol.RequireProofLockKeyID != ""
}

func policyRequiresProofLockSig(pol *policyDoc) bool {
	if pol == nil {
		return false
	}
	return pol.RequireProofLockSigned || pol.RequireProofLockKeyID != ""
}

func loadProofLockInputs(opts applyOptions, pol *policyDoc) (*loadedProofLock, *loadedProofLockPub, error) {
	if opts.ProofLockPubPath != "" && opts.ProofLockPath == "" {
		return nil, nil, fmt.Errorf("--proof-lock-pub requires --proof-lock")
	}
	if policyRequiresProofLockSig(pol) {
		if opts.ProofLockPath == "" {
			return nil, nil, fmt.Errorf("policy requires signed proof.lock.json; pass --proof-lock <file> and --proof-lock-pub <pub.json>")
		}
		if opts.ProofLockPubPath == "" {
			return nil, nil, fmt.Errorf("policy requires signed proof.lock.json; pass --proof-lock-pub <pub.json>")
		}
	} else if policyRequiresProofLock(pol) && opts.ProofLockPath == "" {
		return nil, nil, fmt.Errorf("policy pins proof verification; --proof-lock <file> is required")
	}

	var lockIn *loadedProofLock
	if opts.ProofLockPath != "" {
		li, err := loadProofLockFile(opts.ProofLockPath)
		if err != nil {
			return nil, nil, err
		}
		lockIn = li
	}
	var pubIn *loadedProofLockPub
	if opts.ProofLockPubPath != "" {
		pi, err := loadProofLockPubFile(opts.ProofLockPubPath)
		if err != nil {
			return nil, nil, err
		}
		pubIn = pi
	}
	if err := verifyProofInputsAgainstPolicy(pol, lockIn, pubIn); err != nil {
		return nil, nil, err
	}
	return lockIn, pubIn, nil
}

func loadProofLockFile(lockPath string) (*loadedProofLock, error) {
	abs, err := filepath.Abs(lockPath)
	if err != nil {
		return nil, fmt.Errorf("resolve proof lock %s: %w", lockPath, err)
	}
	parentRoot, baseName, err := openNoSymlinkParentRoot(abs)
	if err != nil {
		return nil, fmt.Errorf("open proof lock %s: %w", lockPath, err)
	}
	defer parentRoot.Close()
	raw, info, err := readFileNoSymlink(parentRoot, baseName, lockPath)
	if err != nil {
		return nil, fmt.Errorf("read proof lock %s: %w", lockPath, err)
	}
	canon, err := canonicalPath(abs)
	if err != nil {
		return nil, fmt.Errorf("resolve proof lock %s: %w", lockPath, err)
	}
	pl, err := rt.LoadProofLockBytes(lockPath, raw)
	if err != nil {
		return nil, err
	}
	sum := sha256.Sum256(raw)
	return &loadedProofLock{
		path:      lockPath,
		canonPath: canon,
		info:      info,
		rawSHA:    hex.EncodeToString(sum[:]),
		pl:        pl,
	}, nil
}

func loadProofLockPubFile(pubPath string) (*loadedProofLockPub, error) {
	abs, err := filepath.Abs(pubPath)
	if err != nil {
		return nil, fmt.Errorf("resolve proof lock public key %s: %w", pubPath, err)
	}
	parentRoot, baseName, err := openNoSymlinkParentRoot(abs)
	if err != nil {
		return nil, fmt.Errorf("open proof lock public key %s: %w", pubPath, err)
	}
	defer parentRoot.Close()
	raw, info, err := readFileNoSymlink(parentRoot, baseName, pubPath)
	if err != nil {
		return nil, fmt.Errorf("read proof lock public key %s: %w", pubPath, err)
	}
	canon, err := canonicalPath(abs)
	if err != nil {
		return nil, fmt.Errorf("resolve proof lock public key %s: %w", pubPath, err)
	}
	pub, kid, err := rt.LoadPublicKeyFileBytes(pubPath, raw)
	if err != nil {
		return nil, err
	}
	return &loadedProofLockPub{
		path:      pubPath,
		canonPath: canon,
		info:      info,
		pub:       pub,
		keyID:     kid,
	}, nil
}

func verifyProofInputsAgainstPolicy(pol *policyDoc, lockIn *loadedProofLock, pubIn *loadedProofLockPub) error {
	if pol != nil && pol.RequireProofVerifier != "" {
		if lockIn == nil {
			return fmt.Errorf("policy requires proof verifier %q; pass --proof-lock <file>", pol.RequireProofVerifier)
		}
		if lockIn.pl.Solver != pol.RequireProofVerifier {
			return fmt.Errorf("policy proof verifier mismatch: proof_lock=%q policy=%q", lockIn.pl.Solver, pol.RequireProofVerifier)
		}
	}
	if pol != nil && pol.RequireProofLockSHA256 != "" {
		if lockIn == nil {
			return fmt.Errorf("policy requires proof_lock_sha256 (%s); pass --proof-lock <file>", pol.RequireProofLockSHA256)
		}
		if lockIn.rawSHA != pol.RequireProofLockSHA256 {
			return fmt.Errorf("policy proof_lock_sha256 mismatch: proof_lock=%s policy=%s", lockIn.rawSHA, pol.RequireProofLockSHA256)
		}
	}
	if pubIn != nil {
		if lockIn == nil {
			return fmt.Errorf("--proof-lock-pub requires --proof-lock")
		}
		if err := rt.VerifyProofLockSignature(lockIn.pl, pubIn.pub); err != nil {
			return fmt.Errorf("proof lock %s: %w", lockIn.path, err)
		}
		if pol != nil && pol.RequireProofLockKeyID != "" && pubIn.keyID != pol.RequireProofLockKeyID {
			return fmt.Errorf("policy require_proof_lock_key_id mismatch: pub=%s policy=%s", pubIn.keyID, pol.RequireProofLockKeyID)
		}
	} else if pol != nil && pol.RequireProofLockKeyID != "" {
		return fmt.Errorf("policy requires require_proof_lock_key_id (%s); pass --proof-lock-pub <pub.json>", pol.RequireProofLockKeyID)
	}
	return nil
}

func verifyPlanProofBinding(planLabel string, doc *planDocument, pol *policyDoc, lockIn *loadedProofLock, pubIn *loadedProofLockPub) error {
	if err := validatePlanProofMetaAgainstPolicy(planLabel, doc, pol); err != nil {
		return err
	}
	if lockIn == nil {
		return nil
	}
	if doc.ProofMeta == nil {
		return fmt.Errorf("%s: --proof-lock provided, but plan omits proof_meta", planLabel)
	}
	pm := doc.ProofMeta
	pl := lockIn.pl
	if pm.ProofLockSHA256 != lockIn.rawSHA {
		return fmt.Errorf("%s: proof_meta.proof_lock_sha256 (%s) does not match actual %s sha256 (%s)", planLabel, pm.ProofLockSHA256, lockIn.path, lockIn.rawSHA)
	}
	if pm.Verifier != pl.Solver {
		return fmt.Errorf("%s: proof_meta.verifier (%q) does not match proof.lock solver (%q)", planLabel, pm.Verifier, pl.Solver)
	}
	if pm.Logic != pl.Logic {
		return fmt.Errorf("%s: proof_meta.logic (%q) does not match proof.lock logic (%q)", planLabel, pm.Logic, pl.Logic)
	}
	if pm.VerifiedVCs != len(pl.Entries) {
		return fmt.Errorf("%s: proof_meta.verified_vcs (%d) does not match proof.lock entries (%d)", planLabel, pm.VerifiedVCs, len(pl.Entries))
	}
	wantKernel := rt.IsLeanBVSolver(pl.Solver)
	if pm.KernelChecked != wantKernel {
		return fmt.Errorf("%s: proof_meta.kernel_checked (%t) does not match verifier %q expectation (%t)", planLabel, pm.KernelChecked, pl.Solver, wantKernel)
	}
	wantSigned := pl.Signature != ""
	if pm.Signed != wantSigned {
		return fmt.Errorf("%s: proof_meta.signed (%t) does not match proof.lock signature state (%t)", planLabel, pm.Signed, wantSigned)
	}
	if pm.KeyID != pl.KeyID {
		return fmt.Errorf("%s: proof_meta.key_id (%q) does not match proof.lock key_id (%q)", planLabel, pm.KeyID, pl.KeyID)
	}
	if wantKernel {
		if pl.LeanProof == nil {
			return fmt.Errorf("%s: proof.lock solver %q is missing lean_proof metadata", planLabel, pl.Solver)
		}
		if pm.LeanToolchain != pl.LeanProof.Toolchain {
			return fmt.Errorf("%s: proof_meta.lean_toolchain (%q) does not match proof.lock (%q)", planLabel, pm.LeanToolchain, pl.LeanProof.Toolchain)
		}
		if err := rt.ValidateLeanAxiomCategoryList(pm.Axioms, true); err != nil {
			return fmt.Errorf("%s: proof_meta.axioms invalid: %w", planLabel, err)
		}
		if !sortedStringsEqual(pm.Axioms, pl.LeanProof.Axioms) {
			pa := append([]string(nil), pm.Axioms...)
			la := append([]string(nil), pl.LeanProof.Axioms...)
			sort.Strings(pa)
			sort.Strings(la)
			return fmt.Errorf("%s: proof_meta.axioms (%s) do not match proof.lock (%s)", planLabel, strings.Join(pa, ","), strings.Join(la, ","))
		}
	}
	if pubIn != nil && pm.KeyID != pubIn.keyID {
		return fmt.Errorf("%s: proof_meta.key_id (%q) does not match verified public key (%q)", planLabel, pm.KeyID, pubIn.keyID)
	}
	if pl.ManifestSHA256 != "" {
		if doc.ManifestSHA256 == "" {
			return fmt.Errorf("%s: proof.lock pins manifest_sha256 (%s), but plan omits manifest_sha256", planLabel, pl.ManifestSHA256)
		}
		if doc.ManifestSHA256 != pl.ManifestSHA256 {
			return fmt.Errorf("%s: proof.lock manifest_sha256 (%s) does not match plan manifest_sha256 (%s)", planLabel, pl.ManifestSHA256, doc.ManifestSHA256)
		}
		if pol != nil && pol.ManifestSHA256 != "" && pl.ManifestSHA256 != pol.ManifestSHA256 {
			return fmt.Errorf("%s: proof.lock manifest_sha256 (%s) does not match policy manifest_sha256 (%s)", planLabel, pl.ManifestSHA256, pol.ManifestSHA256)
		}
	}
	return nil
}

func populateProofResultFields(res *applyResult, pm *rt.PlanProofMeta, pubIn *loadedProofLockPub) {
	if pm != nil {
		res.ProofVerifier = pm.Verifier
		res.ProofLockSHA256 = pm.ProofLockSHA256
		res.ProofVCs = pm.VerifiedVCs
		res.ProofKernelChecked = pm.KernelChecked
		if pm.KeyID != "" {
			res.ProofKeyID = pm.KeyID
		}
	}
	if pubIn != nil {
		res.ProofSignedVerified = true
		res.ProofKeyID = pubIn.keyID
	}
}
