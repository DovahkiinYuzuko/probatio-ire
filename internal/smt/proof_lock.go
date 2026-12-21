package smt

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

// ProofLock records SHA-256 digests of SMT-LIB2 QF_BV verification conditions
// discharged by an external solver so `emit-go` and `build` can safely omit
// redundant runtime arithmetic overflow/division traps only when VCs match verbatim.
type ProofLock struct {
	Version       int              `json:"version"`
	Logic         string           `json:"logic"`
	Solver        string           `json:"solver"`
	SolverVersion string           `json:"solver_version,omitempty"`
	SolverFlags   []string         `json:"solver_flags,omitempty"`
	SolverSeed    *int             `json:"solver_seed,omitempty"`
	Entries       []ProofLockEntry `json:"entries"`
	KeyID         string           `json:"key_id,omitempty"`
	Signature     string           `json:"signature,omitempty"`
}

const proofLockTranscriptMagic = "probatio-ire-proof-lock-v1"

// proofLockKeyFingerprint returns the deterministic 32-hex key identifier matching witness.KeyFingerprint.
func proofLockKeyFingerprint(pub ed25519.PublicKey) string {
	sum := sha256.Sum256(pub)
	return hex.EncodeToString(sum[:16])
}

func proofLockTranscript(pl ProofLock) []byte {
	var buf bytes.Buffer
	write := func(tag, val string) {
		fmt.Fprintf(&buf, "%s:%d:%s\n", tag, len(val), val)
	}
	write("magic", proofLockTranscriptMagic)
	write("version", strconv.Itoa(pl.Version))
	write("logic", pl.Logic)
	write("solver", pl.Solver)
	write("solver_version", pl.SolverVersion)
	write("solver_flags_len", strconv.Itoa(len(pl.SolverFlags)))
	for _, f := range pl.SolverFlags {
		write("solver_flag", f)
	}
	if pl.SolverSeed != nil {
		write("solver_seed", strconv.Itoa(*pl.SolverSeed))
	} else {
		write("solver_seed", "<none>")
	}
	entries := append([]ProofLockEntry(nil), pl.Entries...)
	sort.Slice(entries, func(i, j int) bool {
		return lessProofLockEntry(entries[i], entries[j])
	})
	write("entries_len", strconv.Itoa(len(entries)))
	for _, e := range entries {
		write("func", e.Func)
		write("vc_id", e.VCID)
		write("kind", e.Kind)
		write("op", e.Op)
		write("file", e.File)
		write("line", strconv.Itoa(e.Line))
		write("col", strconv.Itoa(e.Col))
		write("status", e.Status)
		write("vc_sha256", e.VCSHA256)
	}
	return buf.Bytes()
}

// SignProofLock signs pl with priv using Ed25519 and sets KeyID and Signature.
func SignProofLock(pl *ProofLock, priv ed25519.PrivateKey) error {
	if pl == nil {
		return fmt.Errorf("proof lock is nil")
	}
	if len(priv) != ed25519.PrivateKeySize {
		return fmt.Errorf("invalid ed25519 private key length")
	}
	if len(pl.Entries) == 0 {
		return fmt.Errorf("cannot sign empty proof lock: entries must be non-empty")
	}
	pub := priv.Public().(ed25519.PublicKey)
	pl.KeyID = proofLockKeyFingerprint(pub)
	sig := ed25519.Sign(priv, proofLockTranscript(*pl))
	pl.Signature = base64.StdEncoding.EncodeToString(sig)
	return nil
}

// VerifyProofLockSignature validates pl's Ed25519 signature and key fingerprint against pub.
func VerifyProofLockSignature(pl *ProofLock, pub ed25519.PublicKey) error {
	if pl == nil {
		return fmt.Errorf("proof lock is nil")
	}
	if len(pub) != ed25519.PublicKeySize {
		return fmt.Errorf("invalid ed25519 public key length")
	}
	if pl.KeyID == "" || pl.Signature == "" {
		return fmt.Errorf("proof lock is unsigned")
	}
	wantKID := proofLockKeyFingerprint(pub)
	if pl.KeyID != wantKID {
		return fmt.Errorf("proof lock key_id %q does not match public key %q", pl.KeyID, wantKID)
	}
	sig, err := base64.StdEncoding.DecodeString(pl.Signature)
	if err != nil || len(sig) != ed25519.SignatureSize {
		return fmt.Errorf("proof lock signature is invalid base64 or wrong length")
	}
	if !ed25519.Verify(pub, proofLockTranscript(*pl), sig) {
		return fmt.Errorf("proof lock Ed25519 signature verification failed")
	}
	return nil
}

// ProofLockEntry pins one solver-proved SMT verification condition.
type ProofLockEntry struct {
	Func     string `json:"func"`
	VCID     string `json:"vc_id"`
	Kind     string `json:"kind"`
	Op       string `json:"op"`
	File     string `json:"file"`
	Line     int    `json:"line"`
	Col      int    `json:"col"`
	Status   string `json:"status"`
	VCSHA256 string `json:"vc_sha256"`
}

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
	resByFn := make(map[string]map[string]string, len(results))
	for _, fr := range results {
		vm := make(map[string]string, len(fr.Results))
		for _, vr := range fr.Results {
			vm[vr.ID] = vr.Status
		}
		resByFn[fr.Name] = vm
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
			if vm[vc.ID] != "PROVED" {
				continue
			}
			entries = append(entries, ProofLockEntry{
				Func:     u.Name,
				VCID:     vc.ID,
				Kind:     vc.Kind,
				Op:       vc.Op,
				File:     vc.File,
				Line:     vc.Line,
				Col:      vc.Col,
				Status:   "PROVED",
				VCSHA256: VCExprHash(u.Name, u, vc),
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
	if solver != "" && (solverVer == "" || len(solverFlags) == 0 || solverSeed == nil) {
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
	if trimmed := strings.TrimSpace(solver); trimmed != "" {
		solver = path.Base(strings.ReplaceAll(trimmed, "\\", "/"))
	} else {
		solver = ""
	}
	if len(entries) == 0 {
		return ProofLock{}, fmt.Errorf("cannot build empty proof lock: no PROVED verification conditions")
	}
	return ProofLock{
		Version:       1,
		Logic:         "QF_BV",
		Solver:        solver,
		SolverVersion: solverVer,
		SolverFlags:   solverFlags,
		SolverSeed:    solverSeed,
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

// FormatProofLockJSON encodes a ProofLock deterministically as formatted JSON.
func FormatProofLockJSON(pl ProofLock) ([]byte, error) {
	if pl.Entries == nil {
		pl.Entries = []ProofLockEntry{}
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(pl); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// LoadProofLock strictly parses and validates a proof.lock.json file using
// rt.ParseStrictJSON (rejecting duplicate keys, trailing bytes, unknown fields,
// invalid digests, and non-PROVED entries).
func LoadProofLock(path string) (*ProofLock, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read proof lock %q: %w", path, err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("parse proof lock %q: %w", path, err)
	}
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("proof lock %q: root must be a JSON object", path)
	}
	allowedRoot := map[string]bool{
		"version":        true,
		"logic":          true,
		"solver":         true,
		"solver_version": true,
		"solver_flags":   true,
		"solver_seed":    true,
		"entries":        true,
		"key_id":         true,
		"signature":      true,
	}
	for _, f := range root.Fields {
		if !allowedRoot[f.Key] {
			return nil, fmt.Errorf("proof lock %q: unknown field %q", path, f.Key)
		}
	}
	ver, err := plExpectInt(root, "version", "root")
	if err != nil {
		return nil, err
	}
	if ver != 1 {
		return nil, fmt.Errorf("proof lock %q: unsupported version %d (expected 1)", path, ver)
	}
	logic, err := plExpectString(root, "logic", "root")
	if err != nil {
		return nil, err
	}
	if logic != "QF_BV" {
		return nil, fmt.Errorf("proof lock %q: unsupported logic %q (expected QF_BV)", path, logic)
	}
	solver, err := plExpectString(root, "solver", "root")
	if err != nil {
		return nil, err
	}
	if solver == "" {
		return nil, fmt.Errorf("proof lock %q: solver must be non-empty", path)
	}
	if strings.ContainsAny(solver, `/\`) {
		return nil, fmt.Errorf("proof lock %q: solver %q must be a solver basename without path separators", path, solver)
	}
	if _, ok := canonicalAllowedSolver(solver); !ok {
		return nil, fmt.Errorf("proof lock %q: disallowed solver %q (allowed: %s)", path, solver, strings.Join(defaultAllowedSolvers, ", "))
	}
	var solverVer string
	if idx, has := root.Index["solver_version"]; has {
		n := root.Fields[idx].Node
		if n.Kind != rt.JSONString {
			return nil, fmt.Errorf("proof lock %q: root.solver_version: expected string", path)
		}
		if strings.TrimSpace(n.Str) == "" {
			return nil, fmt.Errorf("proof lock %q: root.solver_version must be non-empty when present", path)
		}
		solverVer = n.Str
	}
	var solverFlags []string
	if idx, has := root.Index["solver_flags"]; has {
		n := root.Fields[idx].Node
		if n.Kind != rt.JSONArray {
			return nil, fmt.Errorf("proof lock %q: root.solver_flags: expected array", path)
		}
		solverFlags = make([]string, 0, len(n.Elems))
		for i, el := range n.Elems {
			if el.Kind != rt.JSONString {
				return nil, fmt.Errorf("proof lock %q: root.solver_flags[%d]: expected string", path, i)
			}
			solverFlags = append(solverFlags, el.Str)
		}
	}
	var solverSeed *int
	if _, has := root.Index["solver_seed"]; has {
		n, err := plExpectInt(root, "solver_seed", "root")
		if err != nil {
			return nil, fmt.Errorf("proof lock %q: %w", path, err)
		}
		s := int(n)
		solverSeed = &s
	}
	var keyID, signature string
	_, hasKeyID := root.Index["key_id"]
	_, hasSig := root.Index["signature"]
	if hasKeyID != hasSig {
		return nil, fmt.Errorf("proof lock %q: key_id and signature must both be present or both omitted", path)
	}
	if hasKeyID {
		var err error
		keyID, err = plExpectString(root, "key_id", "root")
		if err != nil || strings.TrimSpace(keyID) == "" {
			return nil, fmt.Errorf("proof lock %q: root.key_id must be a non-empty string", path)
		}
		signature, err = plExpectString(root, "signature", "root")
		if err != nil || strings.TrimSpace(signature) == "" {
			return nil, fmt.Errorf("proof lock %q: root.signature must be a non-empty string", path)
		}
	}
	enIdx, ok := root.Index["entries"]
	if !ok {
		return nil, fmt.Errorf("proof lock %q: missing required field \"entries\"", path)
	}
	enNode := root.Fields[enIdx].Node
	if enNode.Kind != rt.JSONArray {
		return nil, fmt.Errorf("proof lock %q: entries must be an array", path)
	}
	if len(enNode.Elems) == 0 {
		return nil, fmt.Errorf("proof lock %q: entries must be non-empty", path)
	}
	allowedEntry := map[string]bool{
		"func": true, "vc_id": true, "kind": true, "op": true,
		"file": true, "line": true, "col": true, "status": true, "vc_sha256": true,
	}
	seenID := make(map[string]bool, len(enNode.Elems))
	entries := make([]ProofLockEntry, 0, len(enNode.Elems))
	for i, el := range enNode.Elems {
		ctx := fmt.Sprintf("entries[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("proof lock %q: %s must be an object", path, ctx)
		}
		for _, f := range el.Fields {
			if !allowedEntry[f.Key] {
				return nil, fmt.Errorf("proof lock %q: %s has unknown field %q", path, ctx, f.Key)
			}
		}
		fn, err := plExpectString(el, "func", ctx)
		if err != nil {
			return nil, err
		}
		vcID, err := plExpectString(el, "vc_id", ctx)
		if err != nil {
			return nil, err
		}
		kind, err := plExpectString(el, "kind", ctx)
		if err != nil {
			return nil, err
		}
		op, err := plExpectString(el, "op", ctx)
		if err != nil {
			return nil, err
		}
		file, err := plExpectString(el, "file", ctx)
		if err != nil {
			return nil, err
		}
		line, err := plExpectInt(el, "line", ctx)
		if err != nil || line <= 0 {
			return nil, fmt.Errorf("proof lock %q: %s.line must be a positive integer", path, ctx)
		}
		col, err := plExpectInt(el, "col", ctx)
		if err != nil || col <= 0 {
			return nil, fmt.Errorf("proof lock %q: %s.col must be a positive integer", path, ctx)
		}
		status, err := plExpectString(el, "status", ctx)
		if err != nil {
			return nil, err
		}
		if status != "PROVED" {
			return nil, fmt.Errorf("proof lock %q: %s.status must be \"PROVED\" (got %q)", path, ctx, status)
		}
		digest, err := plExpectString(el, "vc_sha256", ctx)
		if err != nil {
			return nil, err
		}
		if !isLowerSHA256Hex(digest) {
			return nil, fmt.Errorf("proof lock %q: %s.vc_sha256 is not a valid 64-char lowercase hex SHA-256", path, ctx)
		}
		dupKey := fn + "\x00" + vcID
		if seenID[dupKey] {
			return nil, fmt.Errorf("proof lock %q: duplicate entry for %s/%s", path, fn, vcID)
		}
		seenID[dupKey] = true
		entries = append(entries, ProofLockEntry{
			Func:     fn,
			VCID:     vcID,
			Kind:     kind,
			Op:       op,
			File:     file,
			Line:     int(line),
			Col:      int(col),
			Status:   status,
			VCSHA256: digest,
		})
	}
	return &ProofLock{
		Version:       int(ver),
		Logic:         logic,
		Solver:        solver,
		SolverVersion: solverVer,
		SolverFlags:   solverFlags,
		SolverSeed:    solverSeed,
		Entries:       entries,
		KeyID:         keyID,
		Signature:     signature,
	}, nil
}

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

func matchProofLock(lockPath string, units []*FuncUnit, pl *ProofLock) (map[vcKey]bool, error) {
	type emittedVC struct {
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
			emittedByID[k] = emittedVC{vc: vc, hash: h}
			sk := semanticVCKey{fn: u.Name, kind: vc.Kind, op: vc.Op, hash: h}
			emittedBySem[sk] = append(emittedBySem[sk], k)
		}
	}

	sortedEntries := append([]ProofLockEntry(nil), pl.Entries...)
	sort.Slice(sortedEntries, func(i, j int) bool {
		return lessProofLockEntry(sortedEntries[i], sortedEntries[j])
	})

	verified := make(map[vcKey]bool, len(sortedEntries))
	unmatched := make([]ProofLockEntry, 0)
	// Pass 1: preserve exact (func, vc_id) affinity when semantics match (ignoring file/line/col).
	for _, en := range sortedEntries {
		k := vcKey{fn: en.Func, vcID: en.VCID}
		if ev, ok := emittedByID[k]; ok && !verified[k] && en.Kind == ev.vc.Kind && en.Op == ev.vc.Op && en.VCSHA256 == ev.hash {
			verified[k] = true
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
			verified[cands[pos]] = true
			semCursor[sk] = pos + 1
			continue
		}
		semCursor[sk] = pos
		k := vcKey{fn: en.Func, vcID: en.VCID}
		if ev, ok := emittedByID[k]; ok && !verified[k] {
			if en.Kind != ev.vc.Kind || en.Op != ev.vc.Op {
				return nil, fmt.Errorf("proof lock %q: metadata mismatch for %s/%s", lockPath, en.Func, en.VCID)
			}
			return nil, fmt.Errorf("proof lock %q: SHA-256 mismatch for %s/%s; regenerate via probatio-ire prove --solver <bin> --proof-lock-out <file>", lockPath, en.Func, en.VCID)
		}
		return nil, fmt.Errorf("proof lock %q: stale or unknown verification condition %s/%s", lockPath, en.Func, en.VCID)
	}
	return verified, nil
}

// VerifyProofLock strictly validates lockPath against freshly re-emitted SMT-LIB2
// QF_BV VCs for cp using semantic hashes (invariant to file/line/col shifts) without
// mutating cp.
var defaultAllowedSolvers = []string{"z3", "cvc5", "bitwuzla", "yices-smt2", "boolector"}

func canonicalAllowedSolver(raw string) (string, bool) {
	if strings.TrimSpace(raw) == "" {
		return "", false
	}
	for _, r := range raw {
		if r < 0x20 || r == 0x7f {
			return "", false
		}
	}
	base := normalizeBinaryBase(raw)
	for _, canon := range defaultAllowedSolvers {
		if matchCanonicalSolver(base, canon) {
			return canon, true
		}
	}
	return "", false
}

// ProofLockPolicy pins optional solver provenance and signature requirements when verifying a proof lock.
type ProofLockPolicy struct {
	AllowedSolvers   []string
	ExpectedVersion  string
	ExpectedSeed     string
	ExpectedFlags    []string
	RequireMetadata  bool
	PublicKey        ed25519.PublicKey
	RequireSignature bool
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
	if len(policy.AllowedSolvers) > 0 {
		base := normalizeBinaryBase(pl.Solver)
		matched := false
		for _, allowed := range policy.AllowedSolvers {
			ab := normalizeBinaryBase(allowed)
			if ab != "" && matchCanonicalSolver(base, ab) {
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
		if pl.SolverSeed == nil {
			return false, fmt.Errorf("proof lock %q: policy requires solver_seed", lockPath)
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
	return sigVerified, nil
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
	verified, err := matchProofLock(lockPath, units, pl)
	if err != nil {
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
	pl, err := LoadProofLock(lockPath)
	if err != nil {
		return 0, err
	}
	sigVerified, err := validateProofLockPolicy(lockPath, pl, policy)
	if err != nil {
		return 0, err
	}
	units := EmitProgram(cp)
	verified, err := matchProofLock(lockPath, units, pl)
	if err != nil {
		return 0, err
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
				return 0, fmt.Errorf("proof lock %q: self-check refuted %s/%s (%s)", lockPath, u.Name, vc.ID, detail)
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
	return applied, nil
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

func plExpectString(obj *rt.JsonNode, key, ctx string) (string, error) {
	idx, ok := obj.Index[key]
	if !ok {
		return "", fmt.Errorf("proof lock %s: missing required field %q", ctx, key)
	}
	v := obj.Fields[idx].Node
	if v.Kind != rt.JSONString {
		return "", fmt.Errorf("proof lock %s.%s: expected string", ctx, key)
	}
	return v.Str, nil
}

func plExpectInt(obj *rt.JsonNode, key, ctx string) (int64, error) {
	idx, ok := obj.Index[key]
	if !ok {
		return 0, fmt.Errorf("proof lock %s: missing required field %q", ctx, key)
	}
	v := obj.Fields[idx].Node
	if v.Kind != rt.JSONNumber {
		return 0, fmt.Errorf("proof lock %s.%s: expected integer", ctx, key)
	}
	n, err := strconv.ParseInt(string(v.Raw), 10, 64)
	if err != nil {
		return 0, fmt.Errorf("proof lock %s.%s: expected integer: %w", ctx, key, err)
	}
	return n, nil
}

func isLowerSHA256Hex(s string) bool {
	if len(s) != 64 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}
