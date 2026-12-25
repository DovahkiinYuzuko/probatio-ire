package rt

import (
	"crypto/sha256"
	"encoding/hex"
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

type refFileLock struct {
	mu   sync.Mutex
	refs int
}

var (
	fileLocksMu sync.Mutex
	fileLocks   = make(map[string]*refFileLock)

	// Package-internal test hook for injecting atomic write failures during Commit.
	txWriteAtomicInRootFn = writeAtomicInRoot
)

func acquireInProcessLock(canon string) (string, *refFileLock) {
	key := canonMapKey(canon)
	fileLocksMu.Lock()
	entry, ok := fileLocks[key]
	if !ok {
		entry = &refFileLock{}
		fileLocks[key] = entry
	}
	entry.refs++
	fileLocksMu.Unlock()
	entry.mu.Lock()
	return key, entry
}

func releaseInProcessLock(key string, entry *refFileLock) {
	entry.mu.Unlock()
	fileLocksMu.Lock()
	entry.refs--
	if entry.refs == 0 {
		delete(fileLocks, key)
	}
	fileLocksMu.Unlock()
}

// Tx buffers all reads (snapshot + SHA-256) and staged `emit` Plan operations
// for a Probatio Ire execution. Nothing reaches disk until Commit succeeds completely.
type Tx struct {
	schemas         map[string]*SchemaSpec
	snaps           map[string]*fileSnap // canonPath -> snapshot
	snapsByCanonKey map[string]*fileSnap // canonMapKey(canonPath) -> snapshot
	snapsBySchema   map[string]*fileSnap // schemaName -> snapshot
	reads           map[string]PlanRead  // schema + "\x00" + key -> initial external read
	ops          []PlanOp
	witnesses    []PlanWitness
	witnessSeq   uint64
	invariants   []InvariantRule
	dryRun       bool
	dryRunOut    io.Writer
	inMemory     bool
	memFiles     map[string][]byte
	traceEnabled bool
	traceEvents  []TraceEvent
	manifestSHA  string
	programArgs  []string
	writeSeq     uint64
	discardGen   uint64
	mutSeqs      map[string]uint64
}

func NewTx(schemas []*SchemaSpec, dryRun bool, traceEnabled bool) (*Tx, error) {
	if runtime.GOOS == "js" {
		return nil, ErrFSUnsupportedInWasm
	}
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
		schemas:         sm,
		snaps:           make(map[string]*fileSnap),
		snapsByCanonKey: make(map[string]*fileSnap),
		snapsBySchema:   make(map[string]*fileSnap),
		dryRun:          dryRun,
		dryRunOut:       os.Stdout,
		traceEnabled:    traceEnabled,
		traceEvents:     []TraceEvent{},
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
	if s, ok := tx.snapsByCanonKey[canonMapKey(canon)]; ok {
		return s, true
	}
	return nil, false
}

func (tx *Tx) snapshot(sc *SchemaSpec) (*fileSnap, error) {
	if tx.inMemory {
		return tx.snapshotMemory(sc)
	}
	if s, ok := tx.snapsBySchema[sc.Name]; ok {
		return s, nil
	}
	parentRoot, baseName, canon, err := openSchemaFileRoot(sc.File)
	if err != nil {
		return nil, fmt.Errorf("read %s (%s): %w", sc.Name, sc.File, err)
	}
	defer parentRoot.Close()

	if s, ok := tx.findSnapByCanon(canon); ok {
		if s.schemaName != sc.Name {
			return nil, fmt.Errorf("schemas %s and %s alias the same physical file %s", s.schemaName, sc.Name, canon)
		}
		tx.snapsBySchema[sc.Name] = s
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
	tx.snapsByCanonKey[canonMapKey(canon)] = s
	tx.snapsBySchema[sc.Name] = s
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
		if snap.tree != nil {
			overlay = snap.tree.Clone()
		} else {
			var err error
			overlay, err = ParseStrictJSON(snap.raw)
			if err != nil {
				return nil, fmt.Errorf("clone snapshot %s: %w", sc.File, err)
			}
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
		cloned := node.Clone()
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
