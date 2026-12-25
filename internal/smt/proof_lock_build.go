package smt

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"path"
	"probatio-ire/internal/checker"
	"sort"
	"strconv"
	"strings"
)

// VCExprHash returns a canonical length-prefixed SHA-256 hex digest binding a VC
// semantically to the SMT prelude, enclosing function name, VC kind, operator,
// declarations, assumptions, and formula text (excluding informational file/line/col).
func VCExprHash(fnName string, u *FuncUnit, vc VC) string {
	h := sha256.New()
	writePart := func(tag, val string) {
		fmt.Fprintf(h, "%s:%d:%s\n", tag, len(val), val)
	}
	var decls, assumps []string
	if u != nil {
		decls = u.Decls
		assumps = u.Assumptions
	}
	writePart("prelude", unitPrelude(u))
	writePart("fn", fnName)
	writePart("kind", vc.Kind)
	writePart("op", vc.Op)
	writePart("decls_len", strconv.Itoa(len(decls)))
	for _, d := range decls {
		writePart("decl", d)
	}
	writePart("assumps_len", strconv.Itoa(len(assumps)))
	for _, a := range assumps {
		writePart("assump", a)
	}
	writePart("formula", vc.Formula)
	return hex.EncodeToString(h.Sum(nil))
}

func stringSlicesEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// BuildProofLockFromResults creates a deterministic ProofLock containing every
// strictly PROVED verification condition from already-executed solver results.
// If results carry conflicting solver provenance metadata, it fails closed to an empty lock.
func BuildProofLockFromResults(solver string, units []*FuncUnit, results []FuncResult) ProofLock {
	pl, err := BuildProofLockFromResultsStrict(solver, units, results)
	if err != nil {
		return ProofLock{Entries: []ProofLockEntry{}}
	}
	return pl
}

// BuildProofLockFromResultsStrict creates a deterministic ProofLock containing every
// strictly PROVED verification condition from already-executed solver results, returning
// an error if non-empty SolverVersion, SolverFlags, or SolverSeed values disagree.
func BuildProofLockFromResultsStrict(solver string, units []*FuncUnit, results []FuncResult) (ProofLock, error) {
	isLean := IsLeanBVSolver(solver)
	resByFn := make(map[string]map[string]VCResult, len(results))
	leanAxSet := make(map[string]bool)
	var leanToolchain string
	for _, fr := range results {
		vm := make(map[string]VCResult, len(fr.Results))
		for _, vr := range fr.Results {
			vm[vr.ID] = vr
		}
		resByFn[fr.Name] = vm
		if isLean && fr.LeanToolchain != "" {
			if leanToolchain == "" {
				leanToolchain = fr.LeanToolchain
			} else if leanToolchain != fr.LeanToolchain {
				return ProofLock{}, fmt.Errorf("conflicting lean toolchains across unit results: %q vs %q", leanToolchain, fr.LeanToolchain)
			}
		}
	}
	entries := []ProofLockEntry{}
	for _, u := range units {
		if u == nil || !u.Supported {
			continue
		}
		vm := resByFn[u.Name]
		if vm == nil {
			continue
		}
		for _, vc := range u.VCs {
			vr, ok := vm[vc.ID]
			if !ok || vr.Status != "PROVED" {
				continue
			}
			var leanVCFileSHA string
			if isLean {
				if !isLowerSHA256Hex(vr.LeanVCFileSHA256) {
					return ProofLock{}, fmt.Errorf("lean-bv-decide result %s/%s missing valid lean_vc_file_sha256", u.Name, vc.ID)
				}
				if err := ValidateLeanAxiomCategoryList(vr.LeanAxioms, true); err != nil {
					return ProofLock{}, fmt.Errorf("lean-bv-decide result %s/%s invalid axioms: %w", u.Name, vc.ID, err)
				}
				leanVCFileSHA = vr.LeanVCFileSHA256
				for _, ax := range vr.LeanAxioms {
					leanAxSet[ax] = true
				}
			}
			entries = append(entries, ProofLockEntry{
				Func:             u.Name,
				VCID:             vc.ID,
				Kind:             vc.Kind,
				Op:               vc.Op,
				File:             vc.File,
				Line:             vc.Line,
				Col:              vc.Col,
				Status:           "PROVED",
				VCSHA256:         VCExprHash(u.Name, u, vc),
				LeanVCFileSHA256: leanVCFileSHA,
			})
		}
	}
	sort.Slice(entries, func(i, j int) bool {
		return lessProofLockEntry(entries[i], entries[j])
	})
	var solverVer string
	var solverFlags []string
	var solverSeed *int
	for _, fr := range results {
		if fr.SolverVersion != "" {
			if solverVer == "" {
				solverVer = fr.SolverVersion
			} else if fr.SolverVersion != solverVer {
				return ProofLock{}, fmt.Errorf("conflicting solver versions across unit results: %q vs %q", solverVer, fr.SolverVersion)
			}
		}
		if len(fr.SolverFlags) > 0 {
			if len(solverFlags) == 0 {
				solverFlags = append([]string(nil), fr.SolverFlags...)
			} else if !stringSlicesEqual(solverFlags, fr.SolverFlags) {
				return ProofLock{}, fmt.Errorf("conflicting solver flags across unit results: %v vs %v", solverFlags, fr.SolverFlags)
			}
		}
		if fr.SolverSeed != nil {
			if solverSeed == nil {
				solverSeed = cloneIntPtr(fr.SolverSeed)
			} else if *fr.SolverSeed != *solverSeed {
				return ProofLock{}, fmt.Errorf("conflicting solver seeds across unit results: %d vs %d", *solverSeed, *fr.SolverSeed)
			}
		}
	}
	if !isLean && solver != "" && (solverVer == "" || len(solverFlags) == 0 || solverSeed == nil) {
		ver, flags, seed := resolveSolverMetadata(solver)
		if solverVer == "" {
			solverVer = ver
		}
		if len(solverFlags) == 0 && len(flags) > 0 {
			solverFlags = flags
		}
		if solverSeed == nil && seed != nil {
			solverSeed = seed
		}
	}
	if isLean {
		solver = LeanBVSolverName
	} else if trimmed := strings.TrimSpace(solver); trimmed != "" {
		solver = path.Base(strings.ReplaceAll(trimmed, "\\", "/"))
	} else {
		solver = ""
	}
	if len(entries) == 0 {
		return ProofLock{}, fmt.Errorf("cannot build empty proof lock: no PROVED verification conditions")
	}
	var leanMeta *LeanProofMeta
	if isLean {
		if strings.TrimSpace(leanToolchain) == "" {
			return ProofLock{}, fmt.Errorf("lean-bv-decide proof lock requires toolchain metadata")
		}
		axs := make([]string, 0, len(leanAxSet))
		for k := range leanAxSet {
			axs = append(axs, k)
		}
		sort.Strings(axs)
		pdir, perr := FindLeanProjectDir()
		if perr != nil {
			return ProofLock{}, fmt.Errorf("lean-bv-decide proof lock requires formal/lean: %w", perr)
		}
		tc, preludeSHA, coreSHA, derr := LeanSupportDigests(pdir)
		if derr != nil {
			return ProofLock{}, fmt.Errorf("lean-bv-decide proof lock support digests: %w", derr)
		}
		if tc != leanToolchain {
			return ProofLock{}, fmt.Errorf("lean-bv-decide toolchain mismatch: results=%q project=%q", leanToolchain, tc)
		}
		leanMeta = &LeanProofMeta{
			Toolchain:           leanToolchain,
			Tactic:              "bv_decide",
			Axioms:              axs,
			PreludeSHA256:       preludeSHA,
			CoreSoundnessSHA256: coreSHA,
			TCBNote:             LeanBVTCBNote,
		}
	}
	return ProofLock{
		Version:       1,
		Logic:         "QF_BV",
		Solver:        solver,
		SolverVersion: solverVer,
		SolverFlags:   solverFlags,
		SolverSeed:    solverSeed,
		LeanProof:     leanMeta,
		Entries:       entries,
	}, nil
}

func compareVCID(a, b string) int {
	if a == b {
		return 0
	}
	ai := strings.LastIndexByte(a, '_')
	bi := strings.LastIndexByte(b, '_')
	if ai > 0 && bi > 0 && a[:ai] == b[:bi] {
		an, aerr := strconv.Atoi(a[ai+1:])
		bn, berr := strconv.Atoi(b[bi+1:])
		if aerr == nil && berr == nil {
			if an < bn {
				return -1
			}
			if an > bn {
				return 1
			}
		}
	}
	if a < b {
		return -1
	}
	return 1
}

func lessProofLockEntry(a, b ProofLockEntry) bool {
	if a.Func != b.Func {
		return a.Func < b.Func
	}
	if a.Kind != b.Kind {
		return a.Kind < b.Kind
	}
	if a.Op != b.Op {
		return a.Op < b.Op
	}
	if a.VCSHA256 != b.VCSHA256 {
		return a.VCSHA256 < b.VCSHA256
	}
	if c := compareVCID(a.VCID, b.VCID); c != 0 {
		return c < 0
	}
	if a.File != b.File {
		return a.File < b.File
	}
	if a.Line != b.Line {
		return a.Line < b.Line
	}
	return a.Col < b.Col
}

// BuildProofLock emits SMT-LIB2 units for cp, runs solverBin across units with a
// bounded worker pool, and builds the resulting ProofLock deterministically.
func BuildProofLock(ctx context.Context, cp *checker.CheckedProgram, solverBin string) (ProofLock, error) {
	if strings.TrimSpace(solverBin) == "" {
		return ProofLock{}, fmt.Errorf("solver binary is required to build proof lock")
	}
	units := EmitProgram(cp)
	results := CheckUnits(ctx, solverBin, units)
	return BuildProofLockFromResultsStrict(solverBin, units, results)
}
