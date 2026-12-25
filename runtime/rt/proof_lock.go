package rt

import (
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"fmt"
	"math"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

const proofLockTranscriptMagic = "probatio-ire-proof-lock-v1"

// DefaultAllowedProofSolvers lists the canonical verifiers accepted in proof.lock.json.
var DefaultAllowedProofSolvers = []string{"z3", "cvc5", "bitwuzla", "yices-smt2", "boolector", LeanBVSolverName}

var canonicalVersionSuffixRe = regexp.MustCompile(`^[0-9]+(\.[0-9]+)*$`)

// LeanProofMeta records Lean 4 `bv_decide` verification provenance and axiom classes.
type LeanProofMeta struct {
	Toolchain           string   `json:"toolchain"`
	Tactic              string   `json:"tactic"`
	Axioms              []string `json:"axioms"`
	PreludeSHA256       string   `json:"prelude_sha256,omitempty"`
	PreludeCoreSHA256   string   `json:"prelude_core_sha256,omitempty"`
	CoreSoundnessSHA256 string   `json:"core_soundness_sha256,omitempty"`
	LakefileSHA256      string   `json:"lakefile_sha256,omitempty"`
	LakeManifestSHA256  string   `json:"lake_manifest_sha256,omitempty"`
	TCBNote             string   `json:"tcb_note,omitempty"`
}

// ProofLock records SHA-256 digests of SMT-LIB2 QF_BV verification conditions
// discharged by an external solver or Lean 4 `bv_decide`.
type ProofLock struct {
	Version        int              `json:"version"`
	Logic          string           `json:"logic"`
	Solver         string           `json:"solver"`
	SolverVersion  string           `json:"solver_version,omitempty"`
	SolverFlags    []string         `json:"solver_flags,omitempty"`
	SolverSeed     *int             `json:"solver_seed,omitempty"`
	ManifestSHA256 string           `json:"manifest_sha256,omitempty"`
	LeanProof      *LeanProofMeta   `json:"lean_proof,omitempty"`
	Entries        []ProofLockEntry `json:"entries"`
	KeyID          string           `json:"key_id,omitempty"`
	Signature      string           `json:"signature,omitempty"`
}

// ProofLockEntry pins one solver-proved SMT verification condition.
type ProofLockEntry struct {
	Func             string `json:"func"`
	VCID             string `json:"vc_id"`
	Kind             string `json:"kind"`
	Op               string `json:"op"`
	File             string `json:"file"`
	Line             int    `json:"line"`
	Col              int    `json:"col"`
	Status           string `json:"status"`
	VCSHA256         string `json:"vc_sha256"`
	LeanVCFileSHA256 string `json:"lean_vc_file_sha256,omitempty"`
}

// NormalizeBinaryBase strips directory prefixes, lowercases, and trims `.exe`.
func NormalizeBinaryBase(p string) string {
	p = strings.TrimSpace(p)
	if i := strings.LastIndexAny(p, `/\`); i >= 0 {
		p = p[i+1:]
	}
	return strings.TrimSuffix(strings.ToLower(p), ".exe")
}

// MatchCanonicalSolver reports whether base matches canon or canon with a numeric version suffix.
func MatchCanonicalSolver(base, canon string) bool {
	base = strings.TrimSuffix(strings.ToLower(strings.TrimSpace(base)), ".exe")
	canon = strings.ToLower(strings.TrimSpace(canon))
	if base == canon {
		return true
	}
	if strings.HasPrefix(base, canon+"-") || strings.HasPrefix(base, canon+".") {
		return canonicalVersionSuffixRe.MatchString(base[len(canon)+1:])
	}
	return false
}

// IsLeanBVSolver reports whether solverBin selects the Lean 4 `bv_decide` backend.
// Only the exact canonical basename is accepted so version suffixes cannot bypass checks.
func IsLeanBVSolver(solverBin string) bool {
	return NormalizeBinaryBase(solverBin) == LeanBVSolverName
}

// CanonicalAllowedProofSolver returns the canonical verifier name when raw is allowed.
func CanonicalAllowedProofSolver(raw string) (string, bool) {
	if strings.TrimSpace(raw) == "" {
		return "", false
	}
	for _, r := range raw {
		if r < 0x20 || r == 0x7f {
			return "", false
		}
	}
	base := NormalizeBinaryBase(raw)
	if base == LeanBVSolverName {
		return LeanBVSolverName, true
	}
	for _, canon := range DefaultAllowedProofSolvers {
		if canon == LeanBVSolverName {
			continue
		}
		if MatchCanonicalSolver(base, canon) {
			return canon, true
		}
	}
	return "", false
}

// ValidateLeanAxiomCategoryList validates normalized axiom category names stored
// in proof.lock.json (`lean_proof.axioms`), rejecting unknown and duplicate entries.
func ValidateLeanAxiomCategoryList(cats []string, allowNativeBVDecide bool) error {
	seen := make(map[string]bool, len(cats))
	for _, c := range cats {
		if err := ValidateProofAxiomCategory(c, allowNativeBVDecide); err != nil {
			return err
		}
		if seen[c] {
			return fmt.Errorf("duplicate axiom category %q", c)
		}
		seen[c] = true
	}
	return nil
}

func compareProofLockVCID(a, b string) int {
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

// LessProofLockEntry defines the deterministic total ordering of ProofLock entries.
func LessProofLockEntry(a, b ProofLockEntry) bool {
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
	if c := compareProofLockVCID(a.VCID, b.VCID); c != 0 {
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

// ProofLockTranscript returns the canonical length-prefixed transcript bytes signed by Ed25519.
func ProofLockTranscript(pl ProofLock) []byte {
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
	if pl.ManifestSHA256 != "" {
		write("manifest_sha256", pl.ManifestSHA256)
	}
	if pl.LeanProof != nil {
		write("lean_toolchain", pl.LeanProof.Toolchain)
		write("lean_tactic", pl.LeanProof.Tactic)
		axs := append([]string(nil), pl.LeanProof.Axioms...)
		sort.Strings(axs)
		write("lean_axioms_len", strconv.Itoa(len(axs)))
		for _, ax := range axs {
			write("lean_axiom", ax)
		}
		if pl.LeanProof.PreludeSHA256 != "" {
			write("lean_prelude_sha256", pl.LeanProof.PreludeSHA256)
		}
		if pl.LeanProof.PreludeCoreSHA256 != "" {
			write("lean_prelude_core_sha256", pl.LeanProof.PreludeCoreSHA256)
		}
		write("lean_core_soundness_sha256", pl.LeanProof.CoreSoundnessSHA256)
		if pl.LeanProof.LakefileSHA256 != "" {
			write("lean_lakefile_sha256", pl.LeanProof.LakefileSHA256)
		}
		if pl.LeanProof.LakeManifestSHA256 != "" {
			write("lean_lake_manifest_sha256", pl.LeanProof.LakeManifestSHA256)
		}
		write("lean_tcb_note", pl.LeanProof.TCBNote)
	}
	entries := append([]ProofLockEntry(nil), pl.Entries...)
	sort.Slice(entries, func(i, j int) bool {
		return LessProofLockEntry(entries[i], entries[j])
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
		if e.LeanVCFileSHA256 != "" {
			write("lean_vc_file_sha256", e.LeanVCFileSHA256)
		}
	}
	return buf.Bytes()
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
	wantKID := Ed25519KeyFingerprint(pub)
	if pl.KeyID != wantKID {
		return fmt.Errorf("proof lock key_id %q does not match public key %q", pl.KeyID, wantKID)
	}
	sig, err := base64.StdEncoding.DecodeString(pl.Signature)
	if err != nil || len(sig) != ed25519.SignatureSize {
		return fmt.Errorf("proof lock signature is invalid base64 or wrong length")
	}
	if !ed25519.Verify(pub, ProofLockTranscript(*pl), sig) {
		return fmt.Errorf("proof lock Ed25519 signature verification failed")
	}
	return nil
}

// LoadProofLockBytes strictly parses and validates raw proof.lock.json bytes
// without re-reading the filesystem (avoiding TOCTOU when callers also hash raw).
func LoadProofLockBytes(path string, raw []byte) (*ProofLock, error) {
	root, err := ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("parse proof lock %q: %w", path, err)
	}
	if root.Kind != JSONObject {
		return nil, fmt.Errorf("proof lock %q: root must be a JSON object", path)
	}
	allowedRoot := map[string]bool{
		"version":         true,
		"logic":           true,
		"solver":          true,
		"solver_version":  true,
		"solver_flags":    true,
		"solver_seed":     true,
		"manifest_sha256": true,
		"lean_proof":      true,
		"entries":         true,
		"key_id":          true,
		"signature":       true,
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
	if _, ok := CanonicalAllowedProofSolver(solver); !ok {
		return nil, fmt.Errorf("proof lock %q: disallowed solver %q (allowed: %s)", path, solver, strings.Join(DefaultAllowedProofSolvers, ", "))
	}
	var solverVer string
	if idx, has := root.Index["solver_version"]; has {
		n := root.Fields[idx].Node
		if n.Kind != JSONString {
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
		if n.Kind != JSONArray {
			return nil, fmt.Errorf("proof lock %q: root.solver_flags: expected array", path)
		}
		solverFlags = make([]string, 0, len(n.Elems))
		for i, el := range n.Elems {
			if el.Kind != JSONString {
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
		if n < int64(math.MinInt) || n > int64(math.MaxInt) {
			return nil, fmt.Errorf("proof lock %q: root.solver_seed out of int range: %d", path, n)
		}
		s := int(n)
		solverSeed = &s
	}
	var manifestSHA string
	if _, has := root.Index["manifest_sha256"]; has {
		var err error
		manifestSHA, err = plExpectString(root, "manifest_sha256", "root")
		if err != nil {
			return nil, fmt.Errorf("proof lock %q: %w", path, err)
		}
		if !IsLowerSHA256Hex(manifestSHA) {
			return nil, fmt.Errorf("proof lock %q: root.manifest_sha256 must be 64 lowercase hex chars", path)
		}
	}
	var leanProof *LeanProofMeta
	if idx, has := root.Index["lean_proof"]; has {
		lp, err := parseLeanProofMeta(path, root.Fields[idx].Node)
		if err != nil {
			return nil, err
		}
		leanProof = lp
	}
	if IsLeanBVSolver(solver) && leanProof == nil {
		return nil, fmt.Errorf("proof lock %q: solver %q requires lean_proof metadata", path, solver)
	}
	if !IsLeanBVSolver(solver) && leanProof != nil {
		return nil, fmt.Errorf("proof lock %q: lean_proof metadata is only valid for %s", path, LeanBVSolverName)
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
		if err != nil || !IsLowerKeyIDHex(keyID) {
			return nil, fmt.Errorf("proof lock %q: root.key_id must be 32 lowercase hex chars", path)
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
	if enNode.Kind != JSONArray {
		return nil, fmt.Errorf("proof lock %q: entries must be an array", path)
	}
	if len(enNode.Elems) == 0 {
		return nil, fmt.Errorf("proof lock %q: entries must be non-empty", path)
	}
	allowedEntry := map[string]bool{
		"func": true, "vc_id": true, "kind": true, "op": true,
		"file": true, "line": true, "col": true, "status": true, "vc_sha256": true,
		"lean_vc_file_sha256": true,
	}
	seenID := make(map[string]bool, len(enNode.Elems))
	entries := make([]ProofLockEntry, 0, len(enNode.Elems))
	for i, el := range enNode.Elems {
		ctx := fmt.Sprintf("entries[%d]", i)
		if el.Kind != JSONObject {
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
		if err != nil || line <= 0 || line > int64(math.MaxInt) {
			return nil, fmt.Errorf("proof lock %q: %s.line must be a positive integer within int range", path, ctx)
		}
		col, err := plExpectInt(el, "col", ctx)
		if err != nil || col <= 0 || col > int64(math.MaxInt) {
			return nil, fmt.Errorf("proof lock %q: %s.col must be a positive integer within int range", path, ctx)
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
		if !IsLowerSHA256Hex(digest) {
			return nil, fmt.Errorf("proof lock %q: %s.vc_sha256 is not a valid 64-char lowercase hex SHA-256", path, ctx)
		}
		var leanVCFileSHA string
		if _, has := el.Index["lean_vc_file_sha256"]; has {
			leanVCFileSHA, err = plExpectString(el, "lean_vc_file_sha256", ctx)
			if err != nil {
				return nil, err
			}
			if !IsLowerSHA256Hex(leanVCFileSHA) {
				return nil, fmt.Errorf("proof lock %q: %s.lean_vc_file_sha256 is not a valid 64-char lowercase hex SHA-256", path, ctx)
			}
		}
		if IsLeanBVSolver(solver) && leanVCFileSHA == "" {
			return nil, fmt.Errorf("proof lock %q: %s missing required lean_vc_file_sha256 for %s", path, ctx, solver)
		}
		if !IsLeanBVSolver(solver) && leanVCFileSHA != "" {
			return nil, fmt.Errorf("proof lock %q: %s lean_vc_file_sha256 is only valid for %s", path, ctx, LeanBVSolverName)
		}
		dupKey := fn + "\x00" + vcID
		if seenID[dupKey] {
			return nil, fmt.Errorf("proof lock %q: duplicate entry for %s/%s", path, fn, vcID)
		}
		seenID[dupKey] = true
		entries = append(entries, ProofLockEntry{
			Func:             fn,
			VCID:             vcID,
			Kind:             kind,
			Op:               op,
			File:             file,
			Line:             int(line),
			Col:              int(col),
			Status:           status,
			VCSHA256:         digest,
			LeanVCFileSHA256: leanVCFileSHA,
		})
	}
	return &ProofLock{
		Version:        int(ver),
		Logic:          logic,
		Solver:         solver,
		SolverVersion:  solverVer,
		SolverFlags:    solverFlags,
		SolverSeed:     solverSeed,
		ManifestSHA256: manifestSHA,
		LeanProof:      leanProof,
		Entries:        entries,
		KeyID:          keyID,
		Signature:      signature,
	}, nil
}

func parseLeanProofMeta(path string, n *JsonNode) (*LeanProofMeta, error) {
	if n.Kind != JSONObject {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof: expected object", path)
	}
	allowed := map[string]bool{
		"toolchain":             true,
		"tactic":                true,
		"axioms":                true,
		"prelude_sha256":        true,
		"prelude_core_sha256":   true,
		"core_soundness_sha256": true,
		"lakefile_sha256":       true,
		"lake_manifest_sha256":  true,
		"tcb_note":              true,
	}
	for _, f := range n.Fields {
		if !allowed[f.Key] {
			return nil, fmt.Errorf("proof lock %q: root.lean_proof: unknown field %q", path, f.Key)
		}
	}
	tc, err := plExpectString(n, "toolchain", "root.lean_proof")
	if err != nil || strings.TrimSpace(tc) == "" {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof.toolchain must be a non-empty string", path)
	}
	tactic, err := plExpectString(n, "tactic", "root.lean_proof")
	if err != nil || tactic != "bv_decide" {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof.tactic must be \"bv_decide\"", path)
	}
	axIdx, ok := n.Index["axioms"]
	if !ok {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof missing required field \"axioms\"", path)
	}
	axNode := n.Fields[axIdx].Node
	if axNode.Kind != JSONArray {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof.axioms: expected array", path)
	}
	axs := make([]string, 0, len(axNode.Elems))
	for i, el := range axNode.Elems {
		if el.Kind != JSONString {
			return nil, fmt.Errorf("proof lock %q: root.lean_proof.axioms[%d]: expected string", path, i)
		}
		axs = append(axs, el.Str)
	}
	if err := ValidateLeanAxiomCategoryList(axs, true); err != nil {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof.axioms: %w", path, err)
	}
	preludeSHA, err := plExpectString(n, "prelude_sha256", "root.lean_proof")
	if err != nil {
		return nil, err
	}
	if !IsLowerSHA256Hex(preludeSHA) {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof.prelude_sha256 must be 64 lowercase hex chars", path)
	}
	var preludeCoreSHA string
	if _, has := n.Index["prelude_core_sha256"]; has {
		preludeCoreSHA, err = plExpectString(n, "prelude_core_sha256", "root.lean_proof")
		if err != nil || !IsLowerSHA256Hex(preludeCoreSHA) {
			return nil, fmt.Errorf("proof lock %q: root.lean_proof.prelude_core_sha256 must be 64 lowercase hex chars", path)
		}
	}
	coreSHA, err := plExpectString(n, "core_soundness_sha256", "root.lean_proof")
	if err != nil {
		return nil, err
	}
	if !IsLowerSHA256Hex(coreSHA) {
		return nil, fmt.Errorf("proof lock %q: root.lean_proof.core_soundness_sha256 must be 64 lowercase hex chars", path)
	}
	var lakefileSHA string
	if _, has := n.Index["lakefile_sha256"]; has {
		lakefileSHA, err = plExpectString(n, "lakefile_sha256", "root.lean_proof")
		if err != nil || !IsLowerSHA256Hex(lakefileSHA) {
			return nil, fmt.Errorf("proof lock %q: root.lean_proof.lakefile_sha256 must be 64 lowercase hex chars", path)
		}
	}
	var lakeManifestSHA string
	if _, has := n.Index["lake_manifest_sha256"]; has {
		lakeManifestSHA, err = plExpectString(n, "lake_manifest_sha256", "root.lean_proof")
		if err != nil || !IsLowerSHA256Hex(lakeManifestSHA) {
			return nil, fmt.Errorf("proof lock %q: root.lean_proof.lake_manifest_sha256 must be 64 lowercase hex chars", path)
		}
	}
	var tcbNote string
	if _, has := n.Index["tcb_note"]; has {
		tcbNote, err = plExpectString(n, "tcb_note", "root.lean_proof")
		if err != nil {
			return nil, err
		}
	}
	return &LeanProofMeta{
		Toolchain:           tc,
		Tactic:              tactic,
		Axioms:              axs,
		PreludeSHA256:       preludeSHA,
		PreludeCoreSHA256:   preludeCoreSHA,
		CoreSoundnessSHA256: coreSHA,
		LakefileSHA256:      lakefileSHA,
		LakeManifestSHA256:  lakeManifestSHA,
		TCBNote:             tcbNote,
	}, nil
}

func plExpectString(obj *JsonNode, key, ctx string) (string, error) {
	idx, ok := obj.Index[key]
	if !ok {
		return "", fmt.Errorf("proof lock %s: missing required field %q", ctx, key)
	}
	v := obj.Fields[idx].Node
	if v.Kind != JSONString {
		return "", fmt.Errorf("proof lock %s.%s: expected string", ctx, key)
	}
	return v.Str, nil
}

func plExpectInt(obj *JsonNode, key, ctx string) (int64, error) {
	idx, ok := obj.Index[key]
	if !ok {
		return 0, fmt.Errorf("proof lock %s: missing required field %q", ctx, key)
	}
	v := obj.Fields[idx].Node
	if v.Kind != JSONNumber {
		return 0, fmt.Errorf("proof lock %s.%s: expected integer", ctx, key)
	}
	n, err := strconv.ParseInt(string(v.Raw), 10, 64)
	if err != nil {
		return 0, fmt.Errorf("proof lock %s.%s: expected integer: %w", ctx, key, err)
	}
	return n, nil
}
