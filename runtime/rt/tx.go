package rt

import (
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
)

// ConstraintRule serializes a single named-type refinement rule inside a plan file.
type ConstraintRule struct {
	Kind    string   `json:"kind"`
	MinInt  *int64   `json:"min_int,omitempty"`
	MaxInt  *int64   `json:"max_int,omitempty"`
	MinFlt  *float64 `json:"min_flt,omitempty"`
	MaxFlt  *float64 `json:"max_flt,omitempty"`
	IsFloat bool     `json:"is_float,omitempty"`
	Arg     string   `json:"arg,omitempty"`
}

// Int64Ptr returns a pointer to v (helper for generated schema rule literals).
func Int64Ptr(v int64) *int64 { return &v }

// Float64Ptr returns a pointer to v (helper for generated schema rule literals).
func Float64Ptr(v float64) *float64 { return &v }

// SchemaFieldRule describes the strict validation contract for a single schema field.
type SchemaFieldRule struct {
	Path           string           `json:"path"`
	Base           string           `json:"base"` // "string", "int", "float64", "bool"
	Optional       bool             `json:"optional,omitempty"`
	IsUnion        bool             `json:"is_union,omitempty"`
	StringLiterals []string         `json:"string_literals,omitempty"`
	IntLiterals    []int64          `json:"int_literals,omitempty"`
	FloatLiterals  []float64        `json:"float_literals,omitempty"`
	BoolLiterals   []bool           `json:"bool_literals,omitempty"`
	Constraints    []ConstraintRule `json:"constraints,omitempty"`
}

// SchemaRule bundles a schema's bound file and field rules for external plan appliers.
type SchemaRule struct {
	File   string            `json:"file"`
	Fields []SchemaFieldRule `json:"fields"`
}

// PlanFileSpec pins the expected pre-apply SHA-256 hash of a schema file.
type PlanFileSpec struct {
	Schema string `json:"schema"`
	File   string `json:"file"`
	SHA256 string `json:"sha256"`
}

// InvariantRule serializes a 2-state business invariant declared in .ire
// referencing pre-apply old(Schema.key) and post-apply new(Schema.key) values.
type InvariantRule struct {
	Name    string   `json:"name"`
	Expr    string   `json:"expr"`
	Schemas []string `json:"schemas,omitempty"`
}

// InvariantError reports that a staged transaction violated a declared 2-state invariant.
type InvariantError struct {
	Name   string
	Expr   string
	Reason string
}

func (e *InvariantError) Error() string {
	if e.Reason != "" {
		return fmt.Sprintf("rollback: invariant %s (%s) violated: %s", e.Name, e.Expr, e.Reason)
	}
	return fmt.Sprintf("rollback: invariant %s (%s) violated", e.Name, e.Expr)
}

// PlanWitness carries verifiable proof-tag preconditions attached to a dry-run plan.
type PlanWitness struct {
	ID         string            `json:"id"`
	Tag        string            `json:"tag"`
	BoundKey   string            `json:"bound_key,omitempty"`
	Flow       string            `json:"flow"`
	FileSHA256 map[string]string `json:"file_sha256,omitempty"`
	Reads      map[string]string `json:"reads,omitempty"` // "Schema.key" -> raw JSON literal
	Proves     string            `json:"proves,omitempty"`
	Consumed   bool              `json:"consumed,omitempty"`
	Scope      string            `json:"scope,omitempty"`
}

// PlanRead records an external pre-apply snapshot read performed by Tx before
// any staged mutation on an overlapping key.
type PlanRead struct {
	Schema  string `json:"schema"`
	File    string `json:"file"`
	Key     string `json:"key"`
	Value   string `json:"value,omitempty"`
	Missing bool   `json:"missing,omitempty"`
}

// PlanDoc is the serialized root schema of a Probatio Ire dry-run plan.
type PlanDoc struct {
	DryRun         bool                  `json:"dry_run"`
	Count          int                   `json:"count"`
	ManifestSHA256 string                `json:"manifest_sha256,omitempty"`
	Args           []string              `json:"args,omitempty"`
	Files          []PlanFileSpec        `json:"files"`
	BaseFiles      []PlanFileSpec        `json:"base_files,omitempty"`
	Schemas        map[string]SchemaRule `json:"schemas"`
	Reads          []PlanRead            `json:"reads"`
	Plan           []PlanOp              `json:"plan"`
	Witnesses      []PlanWitness         `json:"witnesses,omitempty"`
}

// SchemaSpec registers one schema file and its strict compiled validator.
type SchemaSpec struct {
	Name     string
	File     string
	Validate func(root *JsonNode) error
	Rule     *SchemaRule
}

// TraceEvent records a single ordered schema access event attributed to a flow.
type TraceEvent struct {
	Sequence  int    `json:"sequence"`
	Flow      string `json:"flow"`
	Operation string `json:"operation"` // "read", "write", or "delete"
	Schema    string `json:"schema"`
	File      string `json:"file,omitempty"`
	Key       string `json:"key"`
	Origin    string `json:"origin"`
	Result    string `json:"result"` // "success", "missing", or "error"
}

// PlanOp records a single staged mutation produced by `emit`.
type PlanOp struct {
	Flow        string   `json:"flow,omitempty"`
	Schema      string   `json:"schema"`
	File        string   `json:"file"`
	Op          string   `json:"op"` // "set" or "delete"
	Key         string   `json:"key"`
	Dynamic     bool     `json:"dynamic,omitempty"`
	Allow       []string `json:"allow,omitempty"`
	NewRaw      []byte   `json:"-"`
	OldJSON     string   `json:"old,omitempty"`
	NewJSON     string   `json:"new,omitempty"`
	Origin      string   `json:"origin,omitempty"`
	WitnessRefs []string `json:"witness_refs,omitempty"`
}

// ErrFieldMissing is wrapped by ReadNode when a declared key is absent from a document.
var ErrFieldMissing = errors.New("missing required field")

// BoundaryError reports a dynamic write/delete targeting a key outside allow.
type BoundaryError struct {
	File    string
	Key     string
	Allowed []string
}

func (e *BoundaryError) Error() string {
	return fmt.Sprintf("rollback on %s: key %q is outside write boundary [%s]", e.File, e.Key, strings.Join(e.Allowed, ", "))
}

// SchemaError reports that staged writes violated the schema's type constraints.
type SchemaError struct {
	File   string
	Reason string
}

func (e *SchemaError) Error() string {
	return fmt.Sprintf("rollback on %s: schema validation failed: %s", e.File, e.Reason)
}

// ConflictError reports that the on-disk file changed between snapshot read and commit.
type ConflictError struct {
	File        string
	ExpectedSHA string
	ActualSHA   string
}

func (e *ConflictError) Error() string {
	exp := e.ExpectedSHA
	if len(exp) > 12 {
		exp = exp[:12]
	}
	act := e.ActualSHA
	if len(act) > 12 {
		act = act[:12]
	}
	return fmt.Sprintf("rollback on %s: concurrent external modification detected (expected sha256 %s, got %s)", e.File, exp, act)
}

type fileSnap struct {
	schemaName       string
	displayPath      string
	canonPath        string
	format           string
	raw              []byte
	sha              string
	perm             os.FileMode
	info             os.FileInfo
	doc              VerbatimDoc
	tree             *JsonNode
	cachedOverlay    *JsonNode
	cachedOverlayDoc VerbatimDoc
	cachedOpCount    int
}

type namedFileInfo struct {
	name string
	info os.FileInfo
}

var (
	fileLocksMu sync.Mutex
	fileLocks   = make(map[string]*sync.Mutex)

	// Package-internal test hook for injecting atomic write failures during Commit.
	txWriteAtomicInRootFn = writeAtomicInRoot
)

func lockForFile(canon string) *sync.Mutex {
	key := canonMapKey(canon)
	fileLocksMu.Lock()
	defer fileLocksMu.Unlock()
	m, ok := fileLocks[key]
	if !ok {
		m = &sync.Mutex{}
		fileLocks[key] = m
	}
	return m
}

func canonicalPath(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	resolved, err := filepath.EvalSymlinks(abs)
	if err != nil {
		if os.IsNotExist(err) {
			if resolvedDir, derr := filepath.EvalSymlinks(filepath.Dir(abs)); derr == nil {
				return filepath.Clean(filepath.Join(resolvedDir, filepath.Base(abs))), nil
			}
			return filepath.Clean(abs), nil
		}
		return "", err
	}
	return filepath.Clean(resolved), nil
}

func stepNoSymlinkRoot(start *os.Root, segs []string, display string) (*os.Root, error) {
	cur, err := start.OpenRoot(".")
	if err != nil {
		return nil, fmt.Errorf("stat %s: %w", display, err)
	}
	for _, seg := range segs {
		if seg == "" || seg == "." {
			continue
		}
		fi, err := cur.Lstat(seg)
		if err != nil {
			_ = cur.Close()
			return nil, fmt.Errorf("stat %s: %w", display, err)
		}
		if fi.Mode()&os.ModeSymlink != 0 {
			_ = cur.Close()
			return nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		next, err := cur.OpenRoot(seg)
		if err != nil {
			if fi2, lerr := cur.Lstat(seg); lerr == nil && fi2.Mode()&os.ModeSymlink != 0 {
				_ = cur.Close()
				return nil, fmt.Errorf("symlink not permitted along path %q", display)
			}
			_ = cur.Close()
			return nil, fmt.Errorf("open dir %s: %w", display, err)
		}
		di, err := next.Stat(".")
		if err != nil {
			_ = next.Close()
			_ = cur.Close()
			return nil, fmt.Errorf("stat %s: %w", display, err)
		}
		if !os.SameFile(fi, di) {
			_ = next.Close()
			_ = cur.Close()
			return nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		_ = cur.Close()
		cur = next
	}
	return cur, nil
}

func rejectLeafSymlink(root *os.Root, baseName, display string, mustExist bool) (os.FileInfo, error) {
	fi, err := root.Lstat(baseName)
	if err != nil {
		if !mustExist && errors.Is(err, os.ErrNotExist) {
			return nil, nil
		}
		return nil, fmt.Errorf("stat %s: %w", display, err)
	}
	if fi.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("symlink not permitted along path %q", display)
	}
	return fi, nil
}

// openSchemaFileRoot anchors schemaFile inside an os.Root while rejecting leaf
// symlinks (and intermediate/parent symlinks plus '..' traversal for relative paths).
func openSchemaFileRoot(schemaFile string) (*os.Root, string, string, error) {
	if schemaFile == "" {
		return nil, "", "", fmt.Errorf("schema path must not be empty")
	}
	clean := filepath.Clean(schemaFile)
	if !filepath.IsAbs(clean) {
		sep := string(filepath.Separator)
		if clean == "." || clean == ".." || strings.HasPrefix(clean, ".."+sep) {
			return nil, "", "", fmt.Errorf("relative schema path %q escapes working directory", schemaFile)
		}
		cwdRoot, err := os.OpenRoot(".")
		if err != nil {
			return nil, "", "", fmt.Errorf("open working directory root: %w", err)
		}
		defer cwdRoot.Close()
		parts := strings.Split(clean, sep)
		parentRoot, err := stepNoSymlinkRoot(cwdRoot, parts[:len(parts)-1], schemaFile)
		if err != nil {
			return nil, "", "", err
		}
		baseName := parts[len(parts)-1]
		if _, err := rejectLeafSymlink(parentRoot, baseName, schemaFile, true); err != nil {
			_ = parentRoot.Close()
			return nil, "", "", err
		}
		canon, err := canonicalPath(clean)
		if err != nil {
			_ = parentRoot.Close()
			return nil, "", "", err
		}
		return parentRoot, baseName, canon, nil
	}

	dir := filepath.Dir(clean)
	baseName := filepath.Base(clean)
	if dir == clean || baseName == "" || baseName == "." || baseName == ".." || baseName == string(filepath.Separator) {
		return nil, "", "", fmt.Errorf("schema path %q has invalid file name", schemaFile)
	}
	resolvedDir, err := filepath.EvalSymlinks(dir)
	if err != nil {
		return nil, "", "", fmt.Errorf("resolve directory for %s: %w", schemaFile, err)
	}
	parentRoot, err := os.OpenRoot(resolvedDir)
	if err != nil {
		return nil, "", "", fmt.Errorf("open directory root for %s: %w", schemaFile, err)
	}
	if _, err := rejectLeafSymlink(parentRoot, baseName, schemaFile, true); err != nil {
		_ = parentRoot.Close()
		return nil, "", "", err
	}
	canon := filepath.Clean(filepath.Join(resolvedDir, baseName))
	return parentRoot, baseName, canon, nil
}

func readFileNoSymlink(root *os.Root, baseName, display string) ([]byte, os.FileInfo, error) {
	linfo, err := rejectLeafSymlink(root, baseName, display, true)
	if err != nil {
		return nil, nil, err
	}
	f, err := root.Open(baseName)
	if err != nil {
		if fi2, lerr := root.Lstat(baseName); lerr == nil && fi2.Mode()&os.ModeSymlink != 0 {
			return nil, nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		return nil, nil, fmt.Errorf("read %s: %w", display, err)
	}
	defer f.Close()
	finfo, err := f.Stat()
	if err != nil {
		return nil, nil, fmt.Errorf("stat %s: %w", display, err)
	}
	if !os.SameFile(linfo, finfo) {
		return nil, nil, fmt.Errorf("symlink not permitted along path %q", display)
	}
	data, err := io.ReadAll(f)
	if err != nil {
		return nil, nil, fmt.Errorf("read %s: %w", display, err)
	}
	return data, finfo, nil
}

// Tx buffers all reads (snapshot + SHA-256) and staged `emit` Plan operations
// for a Probatio Ire execution. Nothing reaches disk until Commit succeeds completely.
type Tx struct {
	schemas      map[string]*SchemaSpec
	snaps        map[string]*fileSnap // canonPath -> snapshot
	reads        map[string]PlanRead  // schema + "\x00" + key -> initial external read
	ops          []PlanOp
	witnesses    []PlanWitness
	witnessSeq   uint64
	invariants   []InvariantRule
	dryRun       bool
	dryRunOut    io.Writer
	traceEnabled bool
	traceEvents  []TraceEvent
	manifestSHA  string
	programArgs  []string
	writeSeq     uint64
	discardGen   uint64
	mutSeqs      map[string]uint64
}

func NewTx(schemas []*SchemaSpec, dryRun bool, traceEnabled bool) (*Tx, error) {
	sm := make(map[string]*SchemaSpec, len(schemas))
	seenCanon := make(map[string]string, len(schemas))
	seenInfos := make([]namedFileInfo, 0, len(schemas))
	for _, sc := range schemas {
		c, err := canonicalPath(sc.File)
		if err != nil {
			return nil, fmt.Errorf("resolve schema %s path %q: %w", sc.Name, sc.File, err)
		}
		ckey := canonMapKey(c)
		if prev, dup := seenCanon[ckey]; dup {
			return nil, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev, sc.Name, c)
		}
		if fi, serr := os.Stat(c); serr == nil {
			for _, prev := range seenInfos {
				if os.SameFile(prev.info, fi) {
					return nil, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev.name, sc.Name, c)
				}
			}
			seenInfos = append(seenInfos, namedFileInfo{name: sc.Name, info: fi})
		}
		seenCanon[ckey] = sc.Name
		sm[sc.Name] = sc
	}
	return &Tx{
		schemas:      sm,
		snaps:        make(map[string]*fileSnap),
		dryRun:       dryRun,
		dryRunOut:    os.Stdout,
		traceEnabled: traceEnabled,
		traceEvents:  []TraceEvent{},
	}, nil
}

func (tx *Tx) SetDryRunWriter(w io.Writer) { tx.dryRunOut = w }

// SetPlanMetadata pins optional manifest digest and CLI user args emitted in dry-run plans.
func (tx *Tx) SetPlanMetadata(manifestSHA string, args []string) {
	tx.manifestSHA = manifestSHA
	if len(args) > 0 {
		tx.programArgs = append([]string(nil), args...)
	} else {
		tx.programArgs = nil
	}
}

// SetInvariants registers program-level 2-state invariants enforced before Commit writes to disk.
func (tx *Tx) SetInvariants(invs []InvariantRule) {
	if len(invs) == 0 {
		tx.invariants = nil
		return
	}
	cp := make([]InvariantRule, len(invs))
	for i, inv := range invs {
		cp[i] = InvariantRule{
			Name:    inv.Name,
			Expr:    inv.Expr,
			Schemas: append([]string(nil), inv.Schemas...),
		}
	}
	tx.invariants = cp
}

// RecordWitness appends a defensive copy of w to be serialized inside a dry-run plan.
func (tx *Tx) RecordWitness(w PlanWitness) {
	cp := w
	if len(w.FileSHA256) > 0 {
		cp.FileSHA256 = CopyMap(w.FileSHA256)
	} else {
		cp.FileSHA256 = nil
	}
	if len(w.Reads) > 0 {
		cp.Reads = CopyMap(w.Reads)
	} else {
		cp.Reads = nil
	}
	tx.witnesses = append(tx.witnesses, cp)
}

// RecordMintWitness records a deterministic witness entry when a flow mints a proof tag,
// capturing current file SHA-256 digests and effective read values for readCaps, and returns its witness ID.
func (tx *Tx) RecordMintWitness(flowName, tagName, boundKey, proves, scope string, readCaps []string) string {
	if tx == nil {
		return ""
	}
	tx.witnessSeq++
	id := "w" + strconv.FormatUint(tx.witnessSeq, 10)

	var fileSHAs map[string]string
	var reads map[string]string
	sortedCaps := dedupSortedStrings(readCaps)
	for _, rc := range sortedCaps {
		schemaName, keyPath, hasDot := strings.Cut(rc, ".")
		sc, ok := tx.schemas[schemaName]
		if !ok {
			continue
		}
		snap, err := tx.snapshot(sc)
		if err != nil {
			continue
		}
		if fileSHAs == nil {
			fileSHAs = make(map[string]string)
		}
		fileSHAs[snap.displayPath] = snap.sha
		doc, err := tx.effectiveDoc(sc, snap)
		if err != nil {
			continue
		}
		if hasDot && keyPath != "" && keyPath != "*" {
			if node, exists := doc.GetPath(keyPath); exists {
				raw := node.Bytes()
				tx.recordExternalRead(schemaName, sc.File, keyPath, raw, false)
				if reads == nil {
					reads = make(map[string]string)
				}
				reads[schemaName+"."+keyPath] = string(raw)
			} else {
				tx.recordExternalRead(schemaName, sc.File, keyPath, nil, true)
			}
		} else if sc.Rule != nil {
			for _, f := range sc.Rule.Fields {
				if node, exists := doc.GetPath(f.Path); exists {
					raw := node.Bytes()
					tx.recordExternalRead(schemaName, sc.File, f.Path, raw, false)
					if reads == nil {
						reads = make(map[string]string)
					}
					reads[schemaName+"."+f.Path] = string(raw)
				} else {
					tx.recordExternalRead(schemaName, sc.File, f.Path, nil, true)
				}
			}
		}
	}
	tx.RecordWitness(PlanWitness{
		ID:         id,
		Tag:        tagName,
		BoundKey:   boundKey,
		Flow:       flowName,
		FileSHA256: fileSHAs,
		Reads:      reads,
		Proves:     strings.TrimSpace(proves),
		Scope:      scope,
	})
	return id
}

// MarkWitnessConsumed marks an already-recorded witness ID as consumed by a single-use flow.
func (tx *Tx) MarkWitnessConsumed(id string) {
	if tx == nil || id == "" {
		return
	}
	for i := range tx.witnesses {
		if tx.witnesses[i].ID == id {
			tx.witnesses[i].Consumed = true
			return
		}
	}
}

func dedupSortedStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(in))
	out := make([]string, 0, len(in))
	for _, s := range in {
		if s == "" || seen[s] {
			continue
		}
		seen[s] = true
		out = append(out, s)
	}
	if len(out) == 0 {
		return nil
	}
	sort.Strings(out)
	return out
}

func (tx *Tx) findSnapByCanon(canon string) (*fileSnap, bool) {
	if s, ok := tx.snaps[canon]; ok {
		return s, true
	}
	wantKey := canonMapKey(canon)
	for k, s := range tx.snaps {
		if canonMapKey(k) == wantKey {
			return s, true
		}
	}
	return nil, false
}

func (tx *Tx) snapshot(sc *SchemaSpec) (*fileSnap, error) {
	parentRoot, baseName, canon, err := openSchemaFileRoot(sc.File)
	if err != nil {
		return nil, fmt.Errorf("read %s (%s): %w", sc.Name, sc.File, err)
	}
	defer parentRoot.Close()

	if s, ok := tx.findSnapByCanon(canon); ok {
		if s.schemaName != sc.Name {
			return nil, fmt.Errorf("schemas %s and %s alias the same physical file %s", s.schemaName, sc.Name, canon)
		}
		return s, nil
	}
	raw, info, err := readFileNoSymlink(parentRoot, baseName, sc.File)
	if err != nil {
		return nil, fmt.Errorf("read %s (%s): %w", sc.Name, sc.File, err)
	}
	for _, other := range tx.snaps {
		if other.schemaName != sc.Name && other.info != nil && os.SameFile(other.info, info) {
			return nil, fmt.Errorf("schemas %s and %s alias the same physical file %s", other.schemaName, sc.Name, canon)
		}
	}
	format := DetectFormat(sc.File)
	var tree *JsonNode
	var doc VerbatimDoc
	if format == "json" {
		tree, err = ParseStrictJSON(raw)
		if err != nil {
			return nil, fmt.Errorf("parse %s (%s): %w", sc.Name, sc.File, err)
		}
		if tree.Kind != JSONObject {
			return nil, fmt.Errorf("parse %s (%s): root JSON value must be an object", sc.Name, sc.File)
		}
		doc = &jsonDocAdapter{root: tree}
	} else {
		doc, err = ParseDocumentWithFormat(format, raw)
		if err != nil {
			return nil, fmt.Errorf("parse %s (%s): %w", sc.Name, sc.File, err)
		}
	}
	sum := sha256.Sum256(raw)
	s := &fileSnap{
		schemaName:  sc.Name,
		displayPath: filepath.ToSlash(filepath.Clean(sc.File)),
		canonPath:   canon,
		format:      format,
		raw:         raw,
		sha:         hex.EncodeToString(sum[:]),
		perm:        info.Mode().Perm(),
		info:        info,
		doc:         doc,
		tree:        tree,
	}
	tx.snaps[canon] = s
	return s, nil
}

// effectiveDoc returns the schema's VerbatimDoc with any staged tx.ops overlaid
// onto an incrementally cached clone of the original snapshot, preserving
// snap.raw and snap.sha (and snap.cachedOverlay pointer reuse for JSON files).
func (tx *Tx) effectiveDoc(sc *SchemaSpec, snap *fileSnap) (VerbatimDoc, error) {
	if snap.schemaName != sc.Name {
		return nil, fmt.Errorf("schemas %s and %s alias the same physical file %s", snap.schemaName, sc.Name, snap.canonPath)
	}
	if snap.format == "json" {
		tree, err := tx.effectiveTree(sc, snap)
		if err != nil {
			return nil, err
		}
		return &jsonDocAdapter{root: tree}, nil
	}
	if len(tx.ops) == 0 {
		snap.cachedOverlayDoc = nil
		snap.cachedOpCount = 0
		return snap.doc, nil
	}
	if snap.cachedOverlayDoc != nil && snap.cachedOpCount == len(tx.ops) {
		return snap.cachedOverlayDoc, nil
	}
	startIdx := 0
	overlay := snap.cachedOverlayDoc
	if overlay != nil && snap.cachedOpCount < len(tx.ops) {
		startIdx = snap.cachedOpCount
	} else {
		hasPending := false
		for _, op := range tx.ops {
			if op.Schema == sc.Name {
				hasPending = true
				break
			}
		}
		if !hasPending {
			snap.cachedOverlayDoc = nil
			snap.cachedOpCount = len(tx.ops)
			return snap.doc, nil
		}
		var err error
		overlay, err = ParseDocumentWithFormat(snap.format, snap.raw)
		if err != nil {
			return nil, fmt.Errorf("clone snapshot %s: %w", sc.File, err)
		}
	}
	invalidate := func() {
		snap.cachedOverlayDoc = nil
		snap.cachedOpCount = 0
	}
	for _, op := range tx.ops[startIdx:] {
		if op.Schema != sc.Name {
			continue
		}
		if op.Dynamic {
			if _, err := ValidateDotPath(op.Key); err != nil {
				invalidate()
				return nil, &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
			}
			if !KeyAllowed(op.Allow, op.Key) {
				invalidate()
				return nil, &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
			}
		}
		if sc.Rule != nil && !SchemaHasDeclaredKey(sc.Rule, op.Key) {
			invalidate()
			return nil, &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
		}
		switch op.Op {
		case "set":
			valNode, err := ParseStrictJSON(op.NewRaw)
			if err != nil {
				invalidate()
				return nil, &SchemaError{File: sc.File, Reason: fmt.Sprintf("%s: invalid JSON value: %v", op.Key, err)}
			}
			if err := overlay.SetPath(op.Key, valNode.Bytes()); err != nil {
				invalidate()
				return nil, &SchemaError{File: sc.File, Reason: err.Error()}
			}
		case "delete":
			if _, err := ValidateDotPath(op.Key); err != nil {
				invalidate()
				return nil, &SchemaError{File: sc.File, Reason: err.Error()}
			}
			if _, existed := overlay.GetPath(op.Key); existed {
				if !overlay.DeletePath(op.Key) {
					invalidate()
					return nil, &SchemaError{File: sc.File, Reason: fmt.Sprintf("failed to delete key %q", op.Key)}
				}
			}
		}
	}
	snap.cachedOverlayDoc = overlay
	snap.cachedOpCount = len(tx.ops)
	return overlay, nil
}

// effectiveTree returns the schema's JSON tree with any staged tx.ops overlaid
// onto an incrementally cached clone of the original snapshot, preserving
// snap.raw and snap.sha.
func (tx *Tx) effectiveTree(sc *SchemaSpec, snap *fileSnap) (*JsonNode, error) {
	if snap.schemaName != sc.Name {
		return nil, fmt.Errorf("schemas %s and %s alias the same physical file %s", snap.schemaName, sc.Name, snap.canonPath)
	}
	if len(tx.ops) == 0 {
		snap.cachedOverlay = nil
		snap.cachedOpCount = 0
		return snap.tree, nil
	}
	if snap.cachedOverlay != nil && snap.cachedOpCount == len(tx.ops) {
		return snap.cachedOverlay, nil
	}
	startIdx := 0
	overlay := snap.cachedOverlay
	if overlay != nil && snap.cachedOpCount < len(tx.ops) {
		startIdx = snap.cachedOpCount
	} else {
		overlay = nil
		hasPending := false
		for _, op := range tx.ops {
			if op.Schema == sc.Name {
				hasPending = true
				break
			}
		}
		if !hasPending {
			snap.cachedOverlay = nil
			snap.cachedOpCount = len(tx.ops)
			return snap.tree, nil
		}
		var err error
		overlay, err = ParseStrictJSON(snap.raw)
		if err != nil {
			return nil, fmt.Errorf("clone snapshot %s: %w", sc.File, err)
		}
	}
	for _, op := range tx.ops[startIdx:] {
		if op.Schema != sc.Name {
			continue
		}
		invalidate := func() {
			snap.cachedOverlay = nil
			snap.cachedOpCount = 0
		}
		if op.Dynamic {
			if _, err := ValidateDotPath(op.Key); err != nil {
				invalidate()
				return nil, &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
			}
			if !KeyAllowed(op.Allow, op.Key) {
				invalidate()
				return nil, &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
			}
		}
		if sc.Rule != nil && !SchemaHasDeclaredKey(sc.Rule, op.Key) {
			invalidate()
			return nil, &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
		}
		switch op.Op {
		case "set":
			valNode, err := ParseStrictJSON(op.NewRaw)
			if err != nil {
				invalidate()
				return nil, &SchemaError{File: sc.File, Reason: fmt.Sprintf("%s: invalid JSON value: %v", op.Key, err)}
			}
			if err := overlay.SetPath(op.Key, valNode); err != nil {
				invalidate()
				return nil, &SchemaError{File: sc.File, Reason: err.Error()}
			}
		case "delete":
			if _, err := overlay.DeletePath(op.Key); err != nil {
				invalidate()
				return nil, &SchemaError{File: sc.File, Reason: err.Error()}
			}
		}
	}
	snap.cachedOverlay = overlay
	snap.cachedOpCount = len(tx.ops)
	return overlay, nil
}

// ReadNode fetches a single strictly parsed node at key (reflecting staged
// Read-Your-Own-Writes mutations) while keeping the original snapshot SHA-256 immutable.
func (tx *Tx) ReadNode(flowName, schemaName, key, origin string) (*JsonNode, error) {
	sc, ok := tx.schemas[schemaName]
	if !ok {
		tx.recordEvent(flowName, "read", schemaName, "", key, origin, "error")
		return nil, fmt.Errorf("unknown schema %q at %s", schemaName, origin)
	}
	snap, err := tx.snapshot(sc)
	if err != nil {
		tx.recordEvent(flowName, "read", schemaName, sc.File, key, origin, "error")
		return nil, fmt.Errorf("%s: %w", origin, err)
	}
	doc, err := tx.effectiveDoc(sc, snap)
	if err != nil {
		tx.recordEvent(flowName, "read", schemaName, sc.File, key, origin, "error")
		return nil, fmt.Errorf("%s: %w", origin, err)
	}
	node, exists := doc.GetPath(key)
	if !exists {
		tx.recordExternalRead(schemaName, sc.File, key, nil, true)
		tx.recordEvent(flowName, "read", schemaName, sc.File, key, origin, "missing")
		return nil, fmt.Errorf("%s: %w %s.%s in %s", origin, ErrFieldMissing, schemaName, key, sc.File)
	}
	tx.recordExternalRead(schemaName, sc.File, key, node.Bytes(), false)
	tx.recordEvent(flowName, "read", schemaName, sc.File, key, origin, "success")
	return node.Clone(), nil
}

// ViewKeys returns a projected deep-copy JsonView containing only allow keys,
// reflecting any staged Read-Your-Own-Writes mutations for the schema.
func (tx *Tx) ViewKeys(flowName, schemaName, origin string, allow ...string) Result[JsonView] {
	sc, ok := tx.schemas[schemaName]
	if !ok {
		return Err[JsonView](fmt.Sprintf("unknown schema %q at %s", schemaName, origin))
	}
	snap, err := tx.snapshot(sc)
	if err != nil {
		return Err[JsonView](fmt.Sprintf("%s: %v", origin, err))
	}
	doc, err := tx.effectiveDoc(sc, snap)
	if err != nil {
		return Err[JsonView](fmt.Sprintf("%s: %v", origin, err))
	}
	out := NewEmptyObject()
	for _, k := range allow {
		node, exists := doc.GetPath(k)
		if !exists {
			tx.recordExternalRead(schemaName, sc.File, k, nil, true)
			tx.recordEvent(flowName, "read", schemaName, sc.File, k, origin, "missing")
			continue
		}
		raw := node.Bytes()
		tx.recordExternalRead(schemaName, sc.File, k, raw, false)
		tx.recordEvent(flowName, "read", schemaName, sc.File, k, origin, "success")
		cloned, err := ParseStrictJSON(raw)
		if err != nil {
			return Err[JsonView](fmt.Sprintf("%s: clone %s: %v", origin, k, err))
		}
		if err := out.SetPath(k, cloned); err != nil {
			return Err[JsonView](fmt.Sprintf("%s: project %s: %v", origin, k, err))
		}
	}
	return Ok(JsonView{root: out})
}

func (tx *Tx) StageSet(flowName, schemaName, key string, raw []byte, origin string) {
	tx.StageSetWithWitnesses(flowName, schemaName, key, raw, origin, nil)
}

func (tx *Tx) StageSetWithWitnesses(flowName, schemaName, key string, raw []byte, origin string, witnessRefs []string) {
	sc := tx.schemas[schemaName]
	file := schemaName
	if sc != nil {
		file = sc.File
	}
	tx.ops = append(tx.ops, PlanOp{
		Flow:        flowName,
		Schema:      schemaName,
		File:        filepath.ToSlash(filepath.Clean(file)),
		Op:          "set",
		Key:         key,
		NewRaw:      sliceCopy(raw),
		Origin:      origin,
		WitnessRefs: dedupSortedStrings(witnessRefs),
	})
	tx.recordMutation(schemaName, key)
}

func (tx *Tx) StageDelete(flowName, schemaName, key, origin string) {
	tx.StageDeleteWithWitnesses(flowName, schemaName, key, origin, nil)
}

func (tx *Tx) StageDeleteWithWitnesses(flowName, schemaName, key, origin string, witnessRefs []string) {
	sc := tx.schemas[schemaName]
	file := schemaName
	if sc != nil {
		file = sc.File
	}
	tx.ops = append(tx.ops, PlanOp{
		Flow:        flowName,
		Schema:      schemaName,
		File:        filepath.ToSlash(filepath.Clean(file)),
		Op:          "delete",
		Key:         key,
		Origin:      origin,
		WitnessRefs: dedupSortedStrings(witnessRefs),
	})
	tx.recordMutation(schemaName, key)
}

func (tx *Tx) StageSetDynamic(flowName, schemaName string, allow []string, key string, val JsonVal, origin string) {
	tx.StageSetDynamicWithWitnesses(flowName, schemaName, allow, key, val, origin, nil)
}

func (tx *Tx) StageSetDynamicWithWitnesses(flowName, schemaName string, allow []string, key string, val JsonVal, origin string, witnessRefs []string) {
	sc := tx.schemas[schemaName]
	file := schemaName
	if sc != nil {
		file = sc.File
	}
	tx.ops = append(tx.ops, PlanOp{
		Flow:        flowName,
		Schema:      schemaName,
		File:        filepath.ToSlash(filepath.Clean(file)),
		Op:          "set",
		Key:         key,
		Dynamic:     true,
		Allow:       append([]string(nil), allow...),
		NewRaw:      sliceCopy(val.Raw),
		Origin:      origin,
		WitnessRefs: dedupSortedStrings(witnessRefs),
	})
	tx.recordMutation(schemaName, key)
}

func (tx *Tx) StageDeleteDynamic(flowName, schemaName string, allow []string, key string, origin string) {
	tx.StageDeleteDynamicWithWitnesses(flowName, schemaName, allow, key, origin, nil)
}

func (tx *Tx) StageDeleteDynamicWithWitnesses(flowName, schemaName string, allow []string, key string, origin string, witnessRefs []string) {
	sc := tx.schemas[schemaName]
	file := schemaName
	if sc != nil {
		file = sc.File
	}
	tx.ops = append(tx.ops, PlanOp{
		Flow:        flowName,
		Schema:      schemaName,
		File:        filepath.ToSlash(filepath.Clean(file)),
		Op:          "delete",
		Key:         key,
		Dynamic:     true,
		Allow:       append([]string(nil), allow...),
		Origin:      origin,
		WitnessRefs: dedupSortedStrings(witnessRefs),
	})
	tx.recordMutation(schemaName, key)
}

func (tx *Tx) recordExternalRead(schemaName, file, key string, raw []byte, missing bool) {
	if tx == nil || schemaName == "" || key == "" {
		return
	}
	// If this transaction has already staged an overlapping write on schemaName.key,
	// the read observes Read-Your-Own-Writes rather than the external pre-apply snapshot.
	if tx.maxSeqForCap(schemaName+"."+key) > 0 {
		return
	}
	if tx.reads == nil {
		tx.reads = make(map[string]PlanRead)
	}
	rk := schemaName + "\x00" + key
	if _, already := tx.reads[rk]; already {
		return
	}
	entry := PlanRead{
		Schema:  schemaName,
		File:    filepath.ToSlash(filepath.Clean(file)),
		Key:     key,
		Missing: missing,
	}
	if !missing {
		entry.Value = string(raw)
	}
	tx.reads[rk] = entry
}

func (tx *Tx) sortedReads() []PlanRead {
	if len(tx.reads) == 0 {
		return []PlanRead{}
	}
	out := make([]PlanRead, 0, len(tx.reads))
	for _, r := range tx.reads {
		out = append(out, r)
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Schema != out[j].Schema {
			return out[i].Schema < out[j].Schema
		}
		return out[i].Key < out[j].Key
	})
	return out
}

func (tx *Tx) recordMutation(schemaName, key string) {
	tx.writeSeq++
	if tx.mutSeqs == nil {
		tx.mutSeqs = make(map[string]uint64)
	}
	tx.mutSeqs[schemaName+"\x00"+key] = tx.writeSeq
}

// KeyPatternsOverlap reports whether two dot-path patterns overlap (exact match, prefix, or wildcard).
func KeyPatternsOverlap(pattern, key string) bool {
	if pattern == "" || pattern == "*" || key == "" || key == "*" {
		return true
	}
	return key == pattern || strings.HasPrefix(key, pattern+".") || strings.HasPrefix(pattern, key+".")
}

func (tx *Tx) maxSeqForCap(capSpec string) uint64 {
	schema, pattern, _ := strings.Cut(capSpec, ".")
	prefix := schema + "\x00"
	var maxSeq uint64
	for mk, seq := range tx.mutSeqs {
		if !strings.HasPrefix(mk, prefix) {
			continue
		}
		writtenKey := mk[len(prefix):]
		if KeyPatternsOverlap(pattern, writtenKey) && seq > maxSeq {
			maxSeq = seq
		}
	}
	return maxSeq
}

// ParseTagScope strictly parses a TagScope string ("d=<gen>|<len>:<cap>=<seq>;...")
// and returns (discardGen, map[capSpec]seq, err). Empty or malformed scopes fail closed.
func ParseTagScope(scope string) (uint64, map[string]uint64, error) {
	if !strings.HasPrefix(scope, "d=") {
		return 0, nil, fmt.Errorf("scope %q missing d= prefix", scope)
	}
	rest := scope[2:]
	bar := strings.IndexByte(rest, '|')
	if bar <= 0 {
		return 0, nil, fmt.Errorf("scope %q missing '|' delimiter", scope)
	}
	dgen, err := strconv.ParseUint(rest[:bar], 10, 64)
	if err != nil {
		return 0, nil, fmt.Errorf("scope %q has invalid discard generation: %w", scope, err)
	}
	rest = rest[bar+1:]
	if len(rest) == 0 {
		return 0, nil, fmt.Errorf("scope %q has empty capability list", scope)
	}
	caps := make(map[string]uint64)
	for len(rest) > 0 {
		colon := strings.IndexByte(rest, ':')
		if colon <= 0 {
			return 0, nil, fmt.Errorf("scope %q malformed capability length prefix", scope)
		}
		clen, err := strconv.Atoi(rest[:colon])
		if err != nil || clen <= 0 || clen >= len(rest)-colon-1 {
			return 0, nil, fmt.Errorf("scope %q invalid capability length %q", scope, rest[:colon])
		}
		capSpec := rest[colon+1 : colon+1+clen]
		rest = rest[colon+1+clen:]
		if !strings.HasPrefix(rest, "=") {
			return 0, nil, fmt.Errorf("scope %q missing '=' after %q", scope, capSpec)
		}
		semi := strings.IndexByte(rest, ';')
		if semi <= 1 {
			return 0, nil, fmt.Errorf("scope %q missing ';' after %q", scope, capSpec)
		}
		wantSeq, err := strconv.ParseUint(rest[1:semi], 10, 64)
		if err != nil {
			return 0, nil, fmt.Errorf("scope %q invalid sequence for %q: %w", scope, capSpec, err)
		}
		if _, dup := caps[capSpec]; dup {
			return 0, nil, fmt.Errorf("scope %q contains duplicate capability %q", scope, capSpec)
		}
		caps[capSpec] = wantSeq
		rest = rest[semi+1:]
	}
	return dgen, caps, nil
}

// TagScope snapshots the transaction's mutation generation for the provided
// read capability specs ("Schema.key" or "Schema.*") so minted proof tag
// witnesses can detect overlapping staged writes at runtime.
func (tx *Tx) TagScope(readCaps ...string) string {
	if tx == nil || len(readCaps) == 0 {
		return ""
	}
	sorted := append([]string(nil), readCaps...)
	sort.Strings(sorted)
	var b strings.Builder
	b.WriteString("d=")
	b.WriteString(strconv.FormatUint(tx.discardGen, 10))
	b.WriteByte('|')
	prev := ""
	for i, c := range sorted {
		if i > 0 && c == prev {
			continue
		}
		prev = c
		b.WriteString(strconv.Itoa(len(c)))
		b.WriteByte(':')
		b.WriteString(c)
		b.WriteByte('=')
		b.WriteString(strconv.FormatUint(tx.maxSeqForCap(c), 10))
		b.WriteByte(';')
	}
	return b.String()
}

// CheckTagScope reports whether no overlapping staged writes (or Discard/Commit calls)
// have occurred since scope was produced by TagScope. Malformed scopes (including
// empty-capability scopes like "d=0|") or a nil transaction with a non-empty scope
// fail closed (returning false).
func (tx *Tx) CheckTagScope(scope string) bool {
	if scope == "" {
		return true
	}
	if tx == nil {
		return false
	}
	dgen, caps, err := ParseTagScope(scope)
	if err != nil || dgen != tx.discardGen {
		return false
	}
	for capSpec, wantSeq := range caps {
		if tx.maxSeqForCap(capSpec) != wantSeq {
			return false
		}
	}
	return true
}

// Discard drops all staged operations without touching disk and advances the
// discard generation so previously minted read-dependent proof scopes expire.
func (tx *Tx) Discard() {
	tx.reads = nil
	tx.ops = nil
	tx.mutSeqs = nil
	tx.witnesses = nil
	tx.witnessSeq = 0
	tx.discardGen++
	tx.writeSeq++
	for _, s := range tx.snaps {
		s.cachedOverlay = nil
		s.cachedOverlayDoc = nil
		s.cachedOpCount = 0
	}
}

// PendingCount returns how many operations are currently queued in the Plan.
func (tx *Tx) PendingCount() int { return len(tx.ops) }

// Commit validates every staged op's allowlist, re-checks SHA-256 snapshots for
// concurrent external modifications under in-process and cross-process advisory
// locks, applies ops onto verbatim documents (.json/.env/.toml/.yaml), validates
// full schemas, and only then atomically replaces each touched file (with
// best-effort reverse-order restoration if a subsequent write fails).
func (tx *Tx) Commit() error {
	if len(tx.ops) == 0 && len(tx.snaps) == 0 {
		if tx.dryRun {
			files, rules := tx.collectPlanMetadata(nil)
			return writeDryRunPlan(tx.dryRunOut, tx.manifestSHA, tx.programArgs, files, rules, tx.sortedReads(), nil, tx.witnesses)
		}
		tx.discardGen++
		tx.writeSeq++
		tx.reads = nil
		tx.mutSeqs = nil
		tx.witnesses = nil
		return nil
	}

	type pendingFile struct {
		schemaName  string
		sc          *SchemaSpec
		displayPath string
		canonPath   string
		format      string
		parentRoot  *os.Root
		baseName    string
		diskRaw     []byte
		sha         string
		perm        os.FileMode
		info        os.FileInfo
		preDoc      VerbatimDoc
		doc         VerbatimDoc
		tree        *JsonNode
		hasWrites   bool
		needPre     bool
		touched     []string
	}

	var openRoots []*os.Root
	defer func() {
		for _, r := range openRoots {
			_ = r.Close()
		}
	}()

	// Group write targets AND read-only snapshots by canonical key and lock in sorted order.
	byKey := make(map[string]*pendingFile, len(tx.snaps)+len(tx.ops))
	var keys []string
	opKeys := make([]string, len(tx.ops))
	for i, op := range tx.ops {
		sc, ok := tx.schemas[op.Schema]
		if !ok {
			return fmt.Errorf("unknown schema %q in staged plan", op.Schema)
		}
		if op.Dynamic {
			if _, err := ValidateDotPath(op.Key); err != nil {
				return &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
			}
			if !KeyAllowed(op.Allow, op.Key) {
				return &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
			}
		}
		if sc.Rule != nil && !SchemaHasDeclaredKey(sc.Rule, op.Key) {
			return &BoundaryError{File: op.File, Key: op.Key, Allowed: op.Allow}
		}
		parentRoot, baseName, canon, err := openSchemaFileRoot(sc.File)
		if err != nil {
			return err
		}
		ckey := canonMapKey(canon)
		opKeys[i] = ckey
		if pf, exists := byKey[ckey]; !exists {
			openRoots = append(openRoots, parentRoot)
			byKey[ckey] = &pendingFile{
				schemaName:  sc.Name,
				sc:          sc,
				displayPath: sc.File,
				canonPath:   canon,
				format:      DetectFormat(sc.File),
				parentRoot:  parentRoot,
				baseName:    baseName,
				hasWrites:   true,
			}
			keys = append(keys, ckey)
		} else {
			_ = parentRoot.Close()
			if pf.schemaName != sc.Name || (pf.sc != nil && pf.sc.Name != sc.Name) {
				return fmt.Errorf("schemas %s and %s alias the same physical file %s", pf.schemaName, sc.Name, canon)
			}
			pf.hasWrites = true
		}
	}
	for _, snap := range tx.snaps {
		ckey := canonMapKey(snap.canonPath)
		sc := tx.schemas[snap.schemaName]
		if pf, exists := byKey[ckey]; exists {
			if pf.schemaName != snap.schemaName || (pf.sc != nil && pf.sc.Name != snap.schemaName) {
				return fmt.Errorf("schemas %s and %s alias the same physical file %s", pf.schemaName, snap.schemaName, snap.canonPath)
			}
			continue
		}
		targetFile := snap.displayPath
		if sc != nil {
			targetFile = sc.File
		}
		parentRoot, baseName, canon, err := openSchemaFileRoot(targetFile)
		if err != nil {
			return fmt.Errorf("stat %s: %w", snap.displayPath, err)
		}
		openRoots = append(openRoots, parentRoot)
		byKey[ckey] = &pendingFile{
			schemaName:  snap.schemaName,
			sc:          sc,
			displayPath: snap.displayPath,
			canonPath:   canon,
			format:      snap.format,
			parentRoot:  parentRoot,
			baseName:    baseName,
			hasWrites:   false,
		}
		keys = append(keys, ckey)
	}
	invSchemas := make(map[string]bool)
	if len(tx.ops) > 0 && len(tx.invariants) > 0 {
		for _, inv := range tx.invariants {
			for _, sname := range inv.Schemas {
				invSchemas[sname] = true
			}
			oldKeys, newKeys, err := ExtractTwoStateRefs(inv.Expr)
			if err != nil {
				return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: err.Error()}
			}
			for _, rk := range append(oldKeys, newKeys...) {
				if sname, _, ok := strings.Cut(rk, "."); ok && sname != "" {
					invSchemas[sname] = true
				}
			}
		}
		invNames := make([]string, 0, len(invSchemas))
		for sname := range invSchemas {
			invNames = append(invNames, sname)
		}
		sort.Strings(invNames)
		for _, sname := range invNames {
			sc, ok := tx.schemas[sname]
			if !ok {
				return fmt.Errorf("invariant references unknown schema %q", sname)
			}
			parentRoot, baseName, canon, err := openSchemaFileRoot(sc.File)
			if err != nil {
				return fmt.Errorf("invariant schema %s: %w", sname, err)
			}
			ckey := canonMapKey(canon)
			if pf, exists := byKey[ckey]; exists {
				_ = parentRoot.Close()
				if pf.schemaName != sc.Name {
					return fmt.Errorf("schemas %s and %s alias the same physical file %s", pf.schemaName, sc.Name, canon)
				}
				pf.needPre = true
				continue
			}
			openRoots = append(openRoots, parentRoot)
			byKey[ckey] = &pendingFile{
				schemaName:  sc.Name,
				sc:          sc,
				displayPath: sc.File,
				canonPath:   canon,
				format:      DetectFormat(sc.File),
				parentRoot:  parentRoot,
				baseName:    baseName,
				hasWrites:   false,
				needPre:     true,
			}
			keys = append(keys, ckey)
		}
	}
	sort.Strings(keys)

	reqs := make([]lockRequest, 0, len(keys))
	for _, k := range keys {
		pf := byKey[k]
		m := lockForFile(pf.canonPath)
		m.Lock()
		defer m.Unlock()
		reqs = append(reqs, lockRequest{path: pf.canonPath, skipReadOnly: !pf.hasWrites})
	}
	if !tx.dryRun && len(reqs) > 0 {
		flocks, err := acquireFileLockRequests(reqs, DefaultLockTimeout, "")
		if err != nil {
			return err
		}
		defer flocks.Release()
	}

	// Load fresh disk bytes through anchored os.Root handles, check physical aliasing
	// via os.SameFile, and verify SHA-256 matches every prior snapshot read.
	var loaded []*pendingFile
	for _, k := range keys {
		pf := byKey[k]
		diskRaw, info, err := readFileNoSymlink(pf.parentRoot, pf.baseName, pf.displayPath)
		if err != nil {
			return err
		}
		for _, prev := range loaded {
			if prev.schemaName != pf.schemaName && prev.info != nil && os.SameFile(prev.info, info) {
				return fmt.Errorf("schemas %s and %s alias the same physical file %s", prev.schemaName, pf.schemaName, pf.canonPath)
			}
		}
		pf.info = info
		pf.diskRaw = diskRaw
		loaded = append(loaded, pf)

		sum := sha256.Sum256(diskRaw)
		actualSHA := hex.EncodeToString(sum[:])
		if snap, wasRead := tx.findSnapByCanon(pf.canonPath); wasRead {
			if snap.schemaName != pf.schemaName {
				return fmt.Errorf("schemas %s and %s alias the same physical file %s", snap.schemaName, pf.schemaName, pf.canonPath)
			}
			if snap.sha != actualSHA {
				return &ConflictError{File: pf.displayPath, ExpectedSHA: snap.sha, ActualSHA: actualSHA}
			}
		}
		pf.sha = actualSHA
		pf.perm = info.Mode().Perm()
		if pf.needPre {
			if pf.format == "json" {
				preTree, err := ParseStrictJSON(diskRaw)
				if err != nil {
					return fmt.Errorf("parse %s: %w", pf.displayPath, err)
				}
				if preTree.Kind != JSONObject {
					return fmt.Errorf("parse %s: root JSON value must be an object", pf.displayPath)
				}
				pf.preDoc = &jsonDocAdapter{root: preTree}
			} else {
				preDoc, err := ParseDocumentWithFormat(pf.format, diskRaw)
				if err != nil {
					return fmt.Errorf("parse %s: %w", pf.displayPath, err)
				}
				pf.preDoc = preDoc
			}
		}
		if !pf.hasWrites {
			if pf.needPre {
				pf.doc = pf.preDoc
			}
			continue
		}
		if pf.format == "json" {
			tree, err := ParseStrictJSON(diskRaw)
			if err != nil {
				return fmt.Errorf("parse %s: %w", pf.displayPath, err)
			}
			if tree.Kind != JSONObject {
				return fmt.Errorf("parse %s: root JSON value must be an object", pf.displayPath)
			}
			pf.tree = tree
			pf.doc = &jsonDocAdapter{root: tree}
		} else {
			doc, err := ParseDocumentWithFormat(pf.format, diskRaw)
			if err != nil {
				return fmt.Errorf("parse %s: %w", pf.displayPath, err)
			}
			pf.doc = doc
		}
	}

	if len(tx.ops) == 0 {
		if tx.dryRun {
			files, rules := tx.collectPlanMetadata(nil)
			return writeDryRunPlan(tx.dryRunOut, tx.manifestSHA, tx.programArgs, files, rules, tx.sortedReads(), nil, tx.witnesses)
		}
		tx.reads = nil
		tx.mutSeqs = nil
		tx.witnesses = nil
		tx.discardGen++
		tx.writeSeq++
		tx.snaps = make(map[string]*fileSnap)
		return nil
	}

	// Apply staged plan strictly in memory.
	rendered := make([]PlanOp, len(tx.ops))
	for i, op := range tx.ops {
		pf := byKey[opKeys[i]]
		prev, existed := pf.doc.GetPath(op.Key)
		if existed {
			op.OldJSON = string(prev.Bytes())
		}
		switch op.Op {
		case "set":
			valNode, err := ParseStrictJSON(op.NewRaw)
			if err != nil {
				return &SchemaError{File: pf.sc.File, Reason: fmt.Sprintf("%s: invalid JSON value: %v", op.Key, err)}
			}
			if pf.format == "json" {
				if err := pf.tree.SetPath(op.Key, valNode); err != nil {
					return &SchemaError{File: pf.sc.File, Reason: err.Error()}
				}
			} else {
				if err := pf.doc.SetPath(op.Key, valNode.Bytes()); err != nil {
					return &SchemaError{File: pf.sc.File, Reason: err.Error()}
				}
			}
			op.NewJSON = string(valNode.Bytes())
		case "delete":
			if pf.format == "json" {
				if _, err := pf.tree.DeletePath(op.Key); err != nil {
					return &SchemaError{File: pf.sc.File, Reason: err.Error()}
				}
			} else {
				if _, err := ValidateDotPath(op.Key); err != nil {
					return &SchemaError{File: pf.sc.File, Reason: err.Error()}
				}
				if existed && !pf.doc.DeletePath(op.Key) {
					return &SchemaError{File: pf.sc.File, Reason: fmt.Sprintf("failed to delete key %q", op.Key)}
				}
			}
		}
		if !op.Dynamic && len(op.Allow) == 0 {
			op.Allow = []string{op.Key}
		}
		pf.touched = append(pf.touched, op.Key)
		rendered[i] = op
	}

	// Full schema validation across ALL touched files before writing a single byte.
	encoded := make(map[string][]byte, len(keys))
	for _, k := range keys {
		pf := byKey[k]
		if !pf.hasWrites {
			continue
		}
		if pf.sc.Validate != nil {
			valRoot := pf.tree
			if valRoot == nil {
				var err error
				valRoot, err = DocToJSONNode(pf.doc)
				if err != nil {
					return &SchemaError{File: pf.sc.File, Reason: err.Error()}
				}
			}
			if err := pf.sc.Validate(valRoot); err != nil {
				return &SchemaError{File: pf.sc.File, Reason: err.Error()}
			}
		}
		if pf.format == "json" {
			encoded[k] = pf.tree.FormatPretty()
		} else {
			encoded[k] = pf.doc.Bytes()
		}
	}

	if len(tx.invariants) > 0 {
		bySchemaPF := make(map[string]*pendingFile, len(byKey))
		for _, pf := range byKey {
			bySchemaPF[pf.schemaName] = pf
		}
		readField := func(doc VerbatimDoc, schemaName, keyPath string) ([]byte, error) {
			if doc == nil {
				return nil, fmt.Errorf("schema %q snapshot unavailable", schemaName)
			}
			node, exists := doc.GetPath(keyPath)
			if !exists {
				if sc := tx.schemas[schemaName]; sc != nil && sc.Rule != nil {
					for _, f := range sc.Rule.Fields {
						if f.Path == keyPath && f.Optional {
							return []byte("null"), nil
						}
					}
				}
				return nil, fmt.Errorf("field %s.%s missing", schemaName, keyPath)
			}
			return node.Bytes(), nil
		}
		for _, inv := range tx.invariants {
			oldKeys, newKeys, err := ExtractTwoStateRefs(inv.Expr)
			if err != nil {
				return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: err.Error()}
			}
			oldEnv := make(map[string][]byte, len(oldKeys))
			for _, rk := range oldKeys {
				sname, kpath, _ := strings.Cut(rk, ".")
				pf := bySchemaPF[sname]
				if pf == nil {
					return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: fmt.Sprintf("missing schema %q", sname)}
				}
				rawVal, rerr := readField(pf.preDoc, sname, kpath)
				if rerr != nil {
					return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: rerr.Error()}
				}
				oldEnv[rk] = rawVal
			}
			newEnv := make(map[string][]byte, len(newKeys))
			for _, rk := range newKeys {
				sname, kpath, _ := strings.Cut(rk, ".")
				pf := bySchemaPF[sname]
				if pf == nil {
					return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: fmt.Sprintf("missing schema %q", sname)}
				}
				rawVal, rerr := readField(pf.doc, sname, kpath)
				if rerr != nil {
					return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: rerr.Error()}
				}
				newEnv[rk] = rawVal
			}
			pass, sup, eerr := EvalTwoStateInvariant(inv.Expr, oldEnv, newEnv)
			if eerr != nil {
				return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: eerr.Error()}
			}
			if !sup {
				return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: "unsupported invariant syntax"}
			}
			if !pass {
				return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: "predicate evaluated to false"}
			}
		}
	}

	if tx.dryRun {
		shas := make(map[string]string, len(byKey))
		for _, pf := range byKey {
			if pf.sc != nil {
				shas[pf.sc.Name] = pf.sha
			}
		}
		files, rules := tx.collectPlanMetadata(shas)
		return writeDryRunPlan(tx.dryRunOut, tx.manifestSHA, tx.programArgs, files, rules, tx.sortedReads(), rendered, tx.witnesses)
	}

	// Write temp + fsync + atomic rename per touched file, restoring previously replaced
	// files in reverse order (best-effort) if a subsequent write fails.
	var committed []*pendingFile
	for _, k := range keys {
		pf := byKey[k]
		if !pf.hasWrites {
			continue
		}
		if err := txWriteAtomicInRootFn(pf.parentRoot, filepath.Dir(pf.canonPath), pf.baseName, pf.displayPath, encoded[k], pf.perm); err != nil {
			var rbErrs []string
			for i := len(committed) - 1; i >= 0; i-- {
				prev := committed[i]
				if rerr := writeAtomicInRoot(prev.parentRoot, filepath.Dir(prev.canonPath), prev.baseName, prev.displayPath, prev.diskRaw, prev.perm); rerr != nil {
					rbErrs = append(rbErrs, fmt.Sprintf("%s: %v", prev.displayPath, rerr))
				}
			}
			if len(rbErrs) > 0 {
				return fmt.Errorf("atomic write %s: %w (rollback failures: %s)", pf.displayPath, err, strings.Join(rbErrs, "; "))
			}
			if len(committed) > 0 {
				return fmt.Errorf("atomic write %s: %w (rolled back %d file(s))", pf.displayPath, err, len(committed))
			}
			return err
		}
		committed = append(committed, pf)
	}
	for _, op := range rendered {
		traceOp := "write"
		if op.Op == "delete" {
			traceOp = "delete"
		}
		tx.recordEvent(op.Flow, traceOp, op.Schema, op.File, op.Key, op.Origin, "success")
	}
	tx.reads = nil
	tx.ops = nil
	tx.mutSeqs = nil
	tx.witnesses = nil
	tx.witnessSeq = 0
	tx.discardGen++
	tx.writeSeq++
	tx.snaps = make(map[string]*fileSnap)
	return nil
}

// WriteTrace writes observed flow-scoped access events.
func (tx *Tx) WriteTrace(path string) error {
	events := tx.traceEvents
	if events == nil {
		events = []TraceEvent{}
	}
	payload := struct {
		Events []TraceEvent `json:"events"`
	}{
		Events: events,
	}
	var buf strings.Builder
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(payload); err != nil {
		return err
	}
	return writeAtomicSync(path, []byte(buf.String()), 0644)
}

func (tx *Tx) recordEvent(flowName, op, schemaName, file, key, origin, result string) {
	if !tx.traceEnabled {
		return
	}
	if flowName == "" {
		flowName = "unknown"
	}
	cleanFile := ""
	if file != "" {
		cleanFile = filepath.ToSlash(filepath.Clean(file))
	}
	tx.traceEvents = append(tx.traceEvents, TraceEvent{
		Sequence:  len(tx.traceEvents) + 1,
		Flow:      flowName,
		Operation: op,
		Schema:    schemaName,
		File:      cleanFile,
		Key:       key,
		Origin:    origin,
		Result:    result,
	})
}

func KeyAllowed(allow []string, key string) bool {
	for _, a := range allow {
		if a == "" || key == a || strings.HasPrefix(key, a+".") {
			return true
		}
	}
	return false
}

// SchemaHasDeclaredKey reports whether key matches an explicitly declared field path
// in rule (protecting undeclared verbatim keys even under whole-schema writes).
func SchemaHasDeclaredKey(rule *SchemaRule, key string) bool {
	if rule == nil {
		return true
	}
	for _, f := range rule.Fields {
		if f.Path == key {
			return true
		}
	}
	return false
}

func (tx *Tx) collectPlanMetadata(touchedSHAs map[string]string) ([]PlanFileSpec, map[string]SchemaRule) {
	bySchema := make(map[string]PlanFileSpec)
	for _, sc := range tx.schemas {
		if sha, ok := touchedSHAs[sc.Name]; ok {
			bySchema[sc.Name] = PlanFileSpec{Schema: sc.Name, File: filepath.ToSlash(filepath.Clean(sc.File)), SHA256: sha}
			continue
		}
		if canon, err := canonicalPath(sc.File); err == nil {
			if snap, ok := tx.findSnapByCanon(canon); ok && snap.schemaName == sc.Name {
				bySchema[sc.Name] = PlanFileSpec{Schema: sc.Name, File: filepath.ToSlash(filepath.Clean(sc.File)), SHA256: snap.sha}
			}
		}
	}
	names := make([]string, 0, len(bySchema))
	for name := range bySchema {
		names = append(names, name)
	}
	sort.Strings(names)
	files := make([]PlanFileSpec, 0, len(names))
	rules := make(map[string]SchemaRule, len(names))
	for _, name := range names {
		fs := bySchema[name]
		files = append(files, fs)
		sc := tx.schemas[name]
		if sc != nil && sc.Rule != nil {
			cpFields := append([]SchemaFieldRule(nil), sc.Rule.Fields...)
			if cpFields == nil {
				cpFields = []SchemaFieldRule{}
			}
			rules[name] = SchemaRule{File: filepath.ToSlash(filepath.Clean(sc.File)), Fields: cpFields}
		} else {
			rules[name] = SchemaRule{File: fs.File, Fields: []SchemaFieldRule{}}
		}
	}
	return files, rules
}

func writeDryRunPlan(w io.Writer, manifestSHA string, args []string, files []PlanFileSpec, schemas map[string]SchemaRule, reads []PlanRead, ops []PlanOp, witnesses []PlanWitness) error {
	if files == nil {
		files = []PlanFileSpec{}
	}
	if schemas == nil {
		schemas = map[string]SchemaRule{}
	}
	if reads == nil {
		reads = []PlanRead{}
	}
	if ops == nil {
		ops = []PlanOp{}
	}
	payload := PlanDoc{
		DryRun:         true,
		Count:          len(ops),
		ManifestSHA256: manifestSHA,
		Args:           args,
		Files:          files,
		Schemas:        schemas,
		Reads:          reads,
		Plan:           ops,
		Witnesses:      witnesses,
	}
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	return enc.Encode(payload)
}

func createTempFileInRoot(root *os.Root, prefix, suffix string, perm os.FileMode) (*os.File, string, error) {
	var rnd [12]byte
	for attempt := 0; attempt < 64; attempt++ {
		if _, err := rand.Read(rnd[:]); err != nil {
			return nil, "", fmt.Errorf("generate temp suffix: %w", err)
		}
		name := prefix + hex.EncodeToString(rnd[:]) + suffix
		f, err := root.OpenFile(name, os.O_CREATE|os.O_EXCL|os.O_WRONLY, perm|0600)
		if err == nil {
			return f, name, nil
		}
		if errors.Is(err, os.ErrExist) {
			continue
		}
		return nil, "", err
	}
	return nil, "", fmt.Errorf("create temp file: exhausted collision retries")
}

func removeTmpInRoot(root *os.Root, name string) {
	if err := root.Remove(name); err != nil && !errors.Is(err, os.ErrNotExist) {
		_ = root.Chmod(name, 0600)
		_ = root.Remove(name)
	}
}

func writeAtomicInRoot(root *os.Root, _ string, baseName, display string, data []byte, perm os.FileMode) error {
	if _, err := rejectLeafSymlink(root, baseName, display, false); err != nil {
		return err
	}
	tmp, tmpName, err := createTempFileInRoot(root, ".probatio-ire-", ".tmp", perm)
	if err != nil {
		return err
	}
	cleanup := func() {
		_ = tmp.Close()
		removeTmpInRoot(root, tmpName)
	}
	if _, err := tmp.Write(data); err != nil {
		cleanup()
		return err
	}
	if err := tmp.Chmod(perm); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Sync(); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Close(); err != nil {
		removeTmpInRoot(root, tmpName)
		return err
	}
	if _, err := rejectLeafSymlink(root, baseName, display, false); err != nil {
		removeTmpInRoot(root, tmpName)
		return err
	}
	if err := root.Rename(tmpName, baseName); err != nil {
		if runtime.GOOS == "windows" && errors.Is(err, os.ErrPermission) {
			if _, lerr := rejectLeafSymlink(root, baseName, display, false); lerr == nil {
				_ = root.Chmod(baseName, 0600)
				if retryErr := root.Rename(tmpName, baseName); retryErr == nil {
					syncDirRoot(root)
					return nil
				}
			}
		}
		removeTmpInRoot(root, tmpName)
		return err
	}
	syncDirRoot(root)
	return nil
}

func syncDirRoot(root *os.Root) {
	d, err := root.Open(".")
	if err == nil {
		_ = d.Sync()
		_ = d.Close()
	}
}

// WriteFileAtomic writes data to path via temp file, chmod, fsync, close, and rename.
func WriteFileAtomic(path string, data []byte, perm os.FileMode) error {
	return writeAtomicSync(path, data, perm)
}

func writeAtomicSync(path string, data []byte, perm os.FileMode) error {
	dir := filepath.Dir(path)
	tmp, err := os.CreateTemp(dir, ".probatio-ire-*.tmp")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	cleanup := func() {
		_ = tmp.Close()
		removeFileForce(tmpName)
	}
	if _, err := tmp.Write(data); err != nil {
		cleanup()
		return err
	}
	if err := tmp.Chmod(perm); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Sync(); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Close(); err != nil {
		removeFileForce(tmpName)
		return err
	}
	if err := os.Rename(tmpName, path); err != nil {
		if runtime.GOOS == "windows" && errors.Is(err, os.ErrPermission) {
			if fi, lerr := os.Lstat(path); lerr == nil && fi.Mode()&os.ModeSymlink == 0 {
				_ = os.Chmod(path, 0600)
				if retryErr := os.Rename(tmpName, path); retryErr == nil {
					syncParentDir(dir)
					return nil
				}
			}
		}
		removeFileForce(tmpName)
		return err
	}
	syncParentDir(dir)
	return nil
}

func syncParentDir(dir string) {
	d, err := os.Open(dir)
	if err != nil {
		return
	}
	_ = d.Sync()
	_ = d.Close()
}
