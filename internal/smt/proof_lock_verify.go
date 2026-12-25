package smt

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
	"sort"
	"strconv"
	"strings"
)

type vcKey struct {
	fn   string
	vcID string
}

type semanticVCKey struct {
	fn   string
	kind string
	op   string
	hash string
}

type matchedProofVC struct {
	entry ProofLockEntry
	unit  *FuncUnit
	vc    VC
}

func matchProofLock(lockPath string, units []*FuncUnit, pl *ProofLock) (map[vcKey]bool, []matchedProofVC, error) {
	type emittedVC struct {
		unit *FuncUnit
		vc   VC
		hash string
	}
	emittedByID := make(map[vcKey]emittedVC)
	emittedBySem := make(map[semanticVCKey][]vcKey)
	for _, u := range units {
		if u == nil || !u.Supported {
			continue
		}
		for _, vc := range u.VCs {
			k := vcKey{fn: u.Name, vcID: vc.ID}
			h := VCExprHash(u.Name, u, vc)
			emittedByID[k] = emittedVC{unit: u, vc: vc, hash: h}
			sk := semanticVCKey{fn: u.Name, kind: vc.Kind, op: vc.Op, hash: h}
			emittedBySem[sk] = append(emittedBySem[sk], k)
		}
	}

	sortedEntries := append([]ProofLockEntry(nil), pl.Entries...)
	sort.Slice(sortedEntries, func(i, j int) bool {
		return lessProofLockEntry(sortedEntries[i], sortedEntries[j])
	})

	verified := make(map[vcKey]bool, len(sortedEntries))
	matched := make([]matchedProofVC, 0, len(sortedEntries))
	unmatched := make([]ProofLockEntry, 0)
	// Pass 1: preserve exact (func, vc_id) affinity when semantics match (ignoring file/line/col).
	for _, en := range sortedEntries {
		k := vcKey{fn: en.Func, vcID: en.VCID}
		if ev, ok := emittedByID[k]; ok && !verified[k] && en.Kind == ev.vc.Kind && en.Op == ev.vc.Op && en.VCSHA256 == ev.hash {
			verified[k] = true
			matched = append(matched, matchedProofVC{entry: en, unit: ev.unit, vc: ev.vc})
			continue
		}
		unmatched = append(unmatched, en)
	}

	// Pass 2: match remaining entries deterministically as a multiset in emission occurrence order.
	semCursor := make(map[semanticVCKey]int, len(emittedBySem))
	for _, en := range unmatched {
		sk := semanticVCKey{fn: en.Func, kind: en.Kind, op: en.Op, hash: en.VCSHA256}
		cands := emittedBySem[sk]
		pos := semCursor[sk]
		for pos < len(cands) && verified[cands[pos]] {
			pos++
		}
		if pos < len(cands) {
			ck := cands[pos]
			verified[ck] = true
			ev := emittedByID[ck]
			matched = append(matched, matchedProofVC{entry: en, unit: ev.unit, vc: ev.vc})
			semCursor[sk] = pos + 1
			continue
		}
		semCursor[sk] = pos
		k := vcKey{fn: en.Func, vcID: en.VCID}
		if ev, ok := emittedByID[k]; ok && !verified[k] {
			if en.Kind != ev.vc.Kind || en.Op != ev.vc.Op {
				return nil, nil, fmt.Errorf("proof lock %q: metadata mismatch for %s/%s", lockPath, en.Func, en.VCID)
			}
			return nil, nil, fmt.Errorf("proof lock %q: SHA-256 mismatch for %s/%s; regenerate via probatio-ire prove --solver <bin> --proof-lock-out <file>", lockPath, en.Func, en.VCID)
		}
		return nil, nil, fmt.Errorf("proof lock %q: stale or unknown verification condition %s/%s", lockPath, en.Func, en.VCID)
	}
	return verified, matched, nil
}

// VerifyProofLock strictly validates lockPath against freshly re-emitted SMT-LIB2
// QF_BV VCs for cp using semantic hashes (invariant to file/line/col shifts) without
// mutating cp.
var defaultAllowedSolvers = rt.DefaultAllowedProofSolvers

func canonicalAllowedSolver(raw string) (string, bool) {
	return rt.CanonicalAllowedProofSolver(raw)
}

// ProofLockPolicy pins optional solver provenance and signature requirements when verifying a proof lock.
type ProofLockPolicy struct {
	AllowedSolvers         []string
	ExpectedVersion        string
	ExpectedSeed           string
	ExpectedFlags          []string
	ExpectedManifestSHA256 string
	RequireMetadata        bool
	PublicKey              ed25519.PublicKey
	RequireSignature       bool
}

func validateProofLockPolicy(lockPath string, pl *ProofLock, policy ProofLockPolicy) (sigVerified bool, err error) {
	if policy.RequireSignature || len(policy.PublicKey) > 0 {
		if len(policy.PublicKey) == 0 {
			return false, fmt.Errorf("proof lock %q: policy requires signature verification but no public key was provided", lockPath)
		}
		if err := VerifyProofLockSignature(pl, policy.PublicKey); err != nil {
			return false, fmt.Errorf("proof lock %q: %w", lockPath, err)
		}
		sigVerified = true
	}
	if policy.ExpectedManifestSHA256 != "" && pl.ManifestSHA256 != "" && pl.ManifestSHA256 != policy.ExpectedManifestSHA256 {
		return false, fmt.Errorf("proof lock %q: manifest_sha256 mismatch: lock=%s expected=%s", lockPath, pl.ManifestSHA256, policy.ExpectedManifestSHA256)
	}
	if len(policy.AllowedSolvers) > 0 {
		base := normalizeBinaryBase(pl.Solver)
		matched := false
		for _, allowed := range policy.AllowedSolvers {
			ab := normalizeBinaryBase(allowed)
			if ab == "" {
				continue
			}
			if ab == LeanBVSolverName {
				if base == LeanBVSolverName {
					matched = true
					break
				}
				continue
			}
			if matchCanonicalSolver(base, ab) {
				matched = true
				break
			}
		}
		if !matched {
			return false, fmt.Errorf("proof lock %q: solver %q is not permitted by policy (allowed: %s)", lockPath, pl.Solver, strings.Join(policy.AllowedSolvers, ", "))
		}
	}
	if policy.RequireMetadata {
		if strings.TrimSpace(pl.SolverVersion) == "" {
			return false, fmt.Errorf("proof lock %q: policy requires non-empty solver_version", lockPath)
		}
		if len(pl.SolverFlags) == 0 {
			return false, fmt.Errorf("proof lock %q: policy requires non-empty solver_flags", lockPath)
		}
		if !IsLeanBVSolver(pl.Solver) && pl.SolverSeed == nil {
			return false, fmt.Errorf("proof lock %q: policy requires solver_seed", lockPath)
		}
		if IsLeanBVSolver(pl.Solver) && pl.LeanProof == nil {
			return false, fmt.Errorf("proof lock %q: policy requires lean_proof metadata", lockPath)
		}
	}
	if policy.ExpectedVersion != "" && pl.SolverVersion != policy.ExpectedVersion {
		return false, fmt.Errorf("proof lock %q: solver_version %q does not match policy %q", lockPath, pl.SolverVersion, policy.ExpectedVersion)
	}
	if strings.TrimSpace(policy.ExpectedSeed) != "" {
		wantSeed, err := strconv.Atoi(strings.TrimSpace(policy.ExpectedSeed))
		if err != nil {
			return false, fmt.Errorf("proof lock %q: invalid policy expected seed %q: %w", lockPath, policy.ExpectedSeed, err)
		}
		if pl.SolverSeed == nil || *pl.SolverSeed != wantSeed {
			return false, fmt.Errorf("proof lock %q: solver_seed does not match policy %d", lockPath, wantSeed)
		}
	}
	if policy.ExpectedFlags != nil {
		same := len(pl.SolverFlags) == len(policy.ExpectedFlags)
		for i := 0; same && i < len(policy.ExpectedFlags); i++ {
			if pl.SolverFlags[i] != policy.ExpectedFlags[i] {
				same = false
			}
		}
		if !same {
			return false, fmt.Errorf("proof lock %q: solver_flags %v do not match policy %v", lockPath, pl.SolverFlags, policy.ExpectedFlags)
		}
	}
	if pl.LeanProof != nil {
		if err := ValidateLeanAxiomCategoryList(pl.LeanProof.Axioms, true); err != nil {
			return false, fmt.Errorf("proof lock %q: invalid lean_proof axioms: %w", lockPath, err)
		}
	}
	return sigVerified, nil
}

func verifyLeanVCFileDigests(lockPath string, matched []matchedProofVC, pl *ProofLock) error {
	if pl == nil || !IsLeanBVSolver(pl.Solver) {
		return nil
	}
	if pl.LeanProof == nil {
		return fmt.Errorf("proof lock %q: missing lean_proof metadata", lockPath)
	}
	pdir, err := FindLeanProjectDir()
	if err != nil {
		return fmt.Errorf("proof lock %q: locate formal/lean for provenance check: %w", lockPath, err)
	}
	supportInfo, err := ReadLeanSupportInfo(pdir)
	if err != nil {
		return fmt.Errorf("proof lock %q: read Lean support digests: %w", lockPath, err)
	}
	if pl.LeanProof.Toolchain != supportInfo.Toolchain {
		return fmt.Errorf("proof lock %q: lean toolchain mismatch: lock=%q project=%q", lockPath, pl.LeanProof.Toolchain, supportInfo.Toolchain)
	}
	if pl.LeanProof.PreludeSHA256 != supportInfo.PreludeSHA256 {
		return fmt.Errorf("proof lock %q: prelude_sha256 mismatch: lock=%s project=%s", lockPath, pl.LeanProof.PreludeSHA256, supportInfo.PreludeSHA256)
	}
	if pl.LeanProof.PreludeCoreSHA256 != "" && pl.LeanProof.PreludeCoreSHA256 != supportInfo.PreludeCoreSHA256 {
		return fmt.Errorf("proof lock %q: prelude_core_sha256 mismatch: lock=%s project=%s", lockPath, pl.LeanProof.PreludeCoreSHA256, supportInfo.PreludeCoreSHA256)
	}
	if pl.LeanProof.CoreSoundnessSHA256 != supportInfo.CoreSoundnessSHA256 {
		return fmt.Errorf("proof lock %q: core_soundness_sha256 mismatch: lock=%s project=%s", lockPath, pl.LeanProof.CoreSoundnessSHA256, supportInfo.CoreSoundnessSHA256)
	}
	if pl.LeanProof.LakefileSHA256 != "" && pl.LeanProof.LakefileSHA256 != supportInfo.LakefileSHA256 {
		return fmt.Errorf("proof lock %q: lakefile_sha256 mismatch: lock=%s project=%s", lockPath, pl.LeanProof.LakefileSHA256, supportInfo.LakefileSHA256)
	}
	if pl.LeanProof.LakeManifestSHA256 != "" && pl.LeanProof.LakeManifestSHA256 != supportInfo.LakeManifestSHA256 {
		return fmt.Errorf("proof lock %q: lake_manifest_sha256 mismatch: lock=%s project=%s", lockPath, pl.LeanProof.LakeManifestSHA256, supportInfo.LakeManifestSHA256)
	}
	for _, m := range matched {
		_, _, wantSHA, err := RenderLeanBVFile(m.unit, []VC{m.vc})
		if err != nil {
			return fmt.Errorf("proof lock %q: render Lean VC for %s/%s: %w", lockPath, m.entry.Func, m.entry.VCID, err)
		}
		if m.entry.LeanVCFileSHA256 != wantSHA {
			return fmt.Errorf("proof lock %q: lean_vc_file_sha256 mismatch for %s/%s", lockPath, m.entry.Func, m.entry.VCID)
		}
	}
	return nil
}

// VerifyProofLockWithPolicy validates lockPath against cp and enforces policy provenance constraints.
func VerifyProofLockWithPolicy(cp *checker.CheckedProgram, lockPath string, policy ProofLockPolicy) error {
	pl, err := LoadProofLock(lockPath)
	if err != nil {
		return err
	}
	if _, err := validateProofLockPolicy(lockPath, pl, policy); err != nil {
		return err
	}
	units := EmitProgram(cp)
	verified, matched, err := matchProofLock(lockPath, units, pl)
	if err != nil {
		return err
	}
	if err := verifyLeanVCFileDigests(lockPath, matched, pl); err != nil {
		return err
	}
	for _, u := range units {
		if u == nil || !u.Supported {
			continue
		}
		for _, vc := range u.VCs {
			if !verified[vcKey{fn: u.Name, vcID: vc.ID}] {
				continue
			}
			if status, detail := SelfCheckVC(u, vc); status == SelfCheckRefuted {
				return fmt.Errorf("proof lock %q: self-check refuted %s/%s (%s)", lockPath, u.Name, vc.ID, detail)
			}
		}
	}
	return nil
}

func VerifyProofLock(cp *checker.CheckedProgram, lockPath string) error {
	return VerifyProofLockWithPolicy(cp, lockPath, ProofLockPolicy{})
}

// ApplyProofLock strictly verifies every entry in lockPath against freshly re-emitted
// SMT-LIB2 QF_BV VCs for cp, returning an error on any stale or tampered entry.
// Matching ignores informational file/line/col metadata and binds duplicate identical
// VCs deterministically in occurrence order. An arithmetic AST expression is marked in
// cp.ProvedSafeOps only when every arithmetic VC emitted for its current location matches.
func ApplyProofLock(cp *checker.CheckedProgram, lockPath string) (int, error) {
	return ApplyProofLockWithPolicy(cp, lockPath, ProofLockPolicy{})
}

// ApplyProofLockWithPolicy behaves like ApplyProofLock while enforcing solver provenance
// and Ed25519 signature policy plus lightweight self-check refutation/confirmation.
func ApplyProofLockWithPolicy(cp *checker.CheckedProgram, lockPath string, policy ProofLockPolicy) (int, error) {
	_, _, applied, err := ApplyProofLockWithPolicyVerified(cp, lockPath, policy)
	return applied, err
}

// ApplyProofLockWithPolicyVerified reads lockPath once, validates it against cp and
// policy, promotes proved arithmetic ops, and returns the verified lock and raw SHA-256.
func ApplyProofLockWithPolicyVerified(cp *checker.CheckedProgram, lockPath string, policy ProofLockPolicy) (*ProofLock, string, int, error) {
	raw, err := os.ReadFile(lockPath)
	if err != nil {
		return nil, "", 0, fmt.Errorf("read proof lock %q: %w", lockPath, err)
	}
	rawSum := sha256.Sum256(raw)
	rawSHA := hex.EncodeToString(rawSum[:])
	pl, err := LoadProofLockBytes(lockPath, raw)
	if err != nil {
		return nil, "", 0, err
	}
	sigVerified, err := validateProofLockPolicy(lockPath, pl, policy)
	if err != nil {
		return nil, "", 0, err
	}
	units := EmitProgram(cp)
	verified, matched, err := matchProofLock(lockPath, units, pl)
	if err != nil {
		return nil, "", 0, err
	}
	if err := verifyLeanVCFileDigests(lockPath, matched, pl); err != nil {
		return nil, "", 0, err
	}
	selfStatus := make(map[vcKey]SelfCheckStatus, len(verified))
	for _, u := range units {
		if u == nil || !u.Supported {
			continue
		}
		for _, vc := range u.VCs {
			k := vcKey{fn: u.Name, vcID: vc.ID}
			if !verified[k] {
				continue
			}
			st, detail := SelfCheckVC(u, vc)
			if st == SelfCheckRefuted {
				return nil, "", 0, fmt.Errorf("proof lock %q: self-check refuted %s/%s (%s)", lockPath, u.Name, vc.ID, detail)
			}
			selfStatus[k] = st
		}
	}
	type arithLoc struct {
		fn   string
		file string
		line int
		col  int
		op   string
	}
	arithVCsByLoc := make(map[arithLoc][]vcKey)
	for _, u := range units {
		if u == nil || !u.Supported {
			continue
		}
		for _, vc := range u.VCs {
			if vc.Kind == "overflow" || vc.Kind == "div_zero_or_overflow" {
				loc := arithLoc{fn: u.Name, file: vc.File, line: vc.Line, col: vc.Col, op: vc.Op}
				arithVCsByLoc[loc] = append(arithVCsByLoc[loc], vcKey{fn: u.Name, vcID: vc.ID})
			}
		}
	}

	provedLocs := make(map[arithLoc]bool)
	for loc, keys := range arithVCsByLoc {
		if len(keys) == 0 {
			continue
		}
		allOK := true
		for _, k := range keys {
			if !verified[k] || (!sigVerified && selfStatus[k] != SelfCheckProved) {
				allOK = false
				break
			}
		}
		if allOK {
			provedLocs[loc] = true
		}
	}

	if cp.ProvedSafeOps == nil {
		cp.ProvedSafeOps = make(map[ast.Expr]bool)
	}
	applied := 0
	isInt := func(e ast.Expr) bool {
		t := cp.ExprTypes[e]
		return t != nil && t.PrimitiveKind() == types.KInt
	}
	for _, u := range units {
		if u == nil || !u.Supported {
			continue
		}
		fi := cp.Funcs[u.Name]
		if fi == nil || fi.Decl == nil || fi.Decl.Body == nil {
			continue
		}
		walkASTExprs(fi.Decl.Body, func(e ast.Expr) {
			var pos ast.Pos
			var op string
			switch x := e.(type) {
			case *ast.BinaryExpr:
				switch x.Op {
				case "+", "-", "*", "/", "%":
					if isInt(x.X) && isInt(x.Y) {
						pos = x.Pos
						op = x.Op
					}
				}
			case *ast.UnaryExpr:
				if x.Op == "-" && isInt(x.X) {
					pos = x.Pos
					op = "-"
				}
			}
			if op == "" {
				return
			}
			loc := arithLoc{fn: u.Name, file: filepath.Base(pos.File), line: pos.Line, col: pos.Col, op: op}
			if provedLocs[loc] {
				if !cp.ProvedSafeOps[e] {
					applied++
				}
				cp.ProvedSafeOps[e] = true
			}
		})
	}
	for i := range cp.CheckedOps {
		rec := &cp.CheckedOps[i]
		loc := arithLoc{fn: rec.Func, file: rec.File, line: rec.Line, col: rec.Col, op: rec.Op}
		if provedLocs[loc] {
			rec.Status = "PROVED"
		}
	}
	if cp.Core != nil {
		for _, u := range units {
			if u == nil || !u.Supported {
				continue
			}
			cf := cp.Core.Funcs[u.Name]
			if cf == nil {
				continue
			}
			markCoreStmtsProvedSafe(cf.Body, func(pos ast.Pos, op string) bool {
				return provedLocs[arithLoc{fn: u.Name, file: filepath.Base(pos.File), line: pos.Line, col: pos.Col, op: op}]
			})
		}
	}
	return pl, rawSHA, applied, nil
}

func markCoreStmtsProvedSafe(stmts []checker.CoreStmt, isProved func(ast.Pos, string) bool) {
	for i := range stmts {
		s := &stmts[i]
		if (s.Op == checker.CoreOpBinary || s.Op == checker.CoreOpUnary) && isProved(s.Pos, s.Text) {
			s.ProvedSafe = true
		}
		markCoreStmtsProvedSafe(s.RHSPrep, isProved)
		for j := range s.Branches {
			markCoreStmtsProvedSafe(s.Branches[j].Prep, isProved)
			markCoreStmtsProvedSafe(s.Branches[j].Body, isProved)
		}
		markCoreStmtsProvedSafe(s.Else, isProved)
		markCoreStmtsProvedSafe(s.LoopPrep, isProved)
		markCoreStmtsProvedSafe(s.Body, isProved)
		for j := range s.Arms {
			markCoreStmtsProvedSafe(s.Arms[j].Body, isProved)
		}
	}
}

func walkASTExprs(b *ast.BlockStmt, visit func(ast.Expr)) {
	if b == nil {
		return
	}
	var walkE func(ast.Expr)
	walkE = func(e ast.Expr) {
		if e == nil {
			return
		}
		visit(e)
		switch x := e.(type) {
		case *ast.UnaryExpr:
			walkE(x.X)
		case *ast.BinaryExpr:
			walkE(x.X)
			walkE(x.Y)
		case *ast.TryExpr:
			walkE(x.X)
		case *ast.CallExpr:
			walkE(x.Fun)
			for _, a := range x.Args {
				walkE(a)
			}
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkE(p.Expr)
				}
			}
		case *ast.FieldExpr:
			walkE(x.X)
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkE(f.Value)
			}
		case *ast.WithExpr:
			walkE(x.Base)
			for _, u := range x.Updates {
				walkE(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkE(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkE(en.Key)
				walkE(en.Value)
			}
		case *ast.MatchExpr:
			walkE(x.Subject)
			for i := range x.Arms {
				walkASTExprs(x.Arms[i].Body, visit)
				walkE(x.Arms[i].Expr)
			}
		}
	}
	for _, st := range b.Stmts {
		switch x := st.(type) {
		case *ast.LetStmt:
			walkE(x.Value)
		case *ast.AssignStmt:
			walkE(x.Value)
		case *ast.ReturnStmt:
			walkE(x.Value)
		case *ast.EmitStmt:
			walkE(x.KeyExp)
			walkE(x.Value)
		case *ast.ExprStmt:
			walkE(x.Expr)
		case *ast.BlockStmt:
			walkASTExprs(x, visit)
		case *ast.IfStmt:
			for _, br := range x.Branches {
				walkE(br.Cond)
				walkASTExprs(br.Body, visit)
			}
			walkASTExprs(x.Else, visit)
		case *ast.WhileStmt:
			walkE(x.Cond)
			walkASTExprs(x.Body, visit)
		case *ast.ForInStmt:
			walkE(x.Iter)
			walkASTExprs(x.Body, visit)
		}
	}
}
