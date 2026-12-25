package rt

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"path/filepath"
	"sort"
	"strings"
	"sync"
)

// ErrFSUnsupportedInWasm is returned when host filesystem operations are invoked
// under GOOS=js / GOARCH=wasm.
var ErrFSUnsupportedInWasm = errors.New("host filesystem access is not supported in js/wasm target")

var execCtxMu sync.Mutex

// WithExecutionContext runs fn with isolated programArgs and print output writer,
// restoring previous values on return (including panic unwinding).
func WithExecutionContext(args []string, stdout io.Writer, fn func()) {
	execCtxMu.Lock()
	prevArgs := programArgs
	prevOut := printWriter
	SetProgramArgs(args)
	printWriter = stdout
	defer func() {
		programArgs = prevArgs
		printWriter = prevOut
		execCtxMu.Unlock()
	}()
	fn()
}

func normMemKey(p string) string {
	return filepath.ToSlash(filepath.Clean(strings.ReplaceAll(p, "\\", "/")))
}

// NewMemoryTx creates a dry-run in-memory transaction backed solely by initialFiles.
// It never touches the host filesystem and works identically on native Go and js/wasm.
func NewMemoryTx(schemas []*SchemaSpec, initialFiles map[string][]byte, traceEnabled bool) (*Tx, error) {
	sm := make(map[string]*SchemaSpec, len(schemas))
	seenFile := make(map[string]string, len(schemas))
	for _, sc := range schemas {
		if sc == nil {
			continue
		}
		nf := normMemKey(sc.File)
		if prev, dup := seenFile[nf]; dup {
			return nil, fmt.Errorf("schemas %s and %s alias the same virtual file %s", prev, sc.Name, nf)
		}
		seenFile[nf] = sc.Name
		sm[sc.Name] = sc
	}
	mem := make(map[string][]byte, len(initialFiles))
	for k, v := range initialFiles {
		mem[normMemKey(k)] = CopyBytes(v)
	}
	return &Tx{
		schemas:         sm,
		snaps:           make(map[string]*fileSnap),
		snapsByCanonKey: make(map[string]*fileSnap),
		snapsBySchema:   make(map[string]*fileSnap),
		dryRun:          true,
		dryRunOut:       io.Discard,
		inMemory:        true,
		memFiles:        mem,
		traceEnabled:    traceEnabled,
		traceEvents:     []TraceEvent{},
	}, nil
}

func (tx *Tx) lookupMemoryFile(sc *SchemaSpec) ([]byte, string, bool) {
	nf := normMemKey(sc.File)
	if raw, ok := tx.memFiles[nf]; ok {
		return raw, nf, true
	}
	if raw, ok := tx.memFiles[sc.File]; ok {
		return raw, nf, true
	}
	if raw, ok := tx.memFiles[sc.Name]; ok {
		return raw, nf, true
	}
	return nil, nf, false
}

func (tx *Tx) snapshotMemory(sc *SchemaSpec) (*fileSnap, error) {
	if s, ok := tx.snapsBySchema[sc.Name]; ok {
		return s, nil
	}
	raw, nf, ok := tx.lookupMemoryFile(sc)
	if !ok {
		return nil, fmt.Errorf("read %s (%s): virtual file not provided in RunOptions.Files", sc.Name, nf)
	}
	rawCopy := CopyBytes(raw)
	format := DetectFormat(sc.File)
	var tree *JsonNode
	var doc VerbatimDoc
	var err error
	if format == "json" {
		tree, err = ParseStrictJSON(rawCopy)
		if err != nil {
			return nil, fmt.Errorf("parse %s (%s): %w", sc.Name, nf, err)
		}
		if tree.Kind != JSONObject {
			return nil, fmt.Errorf("parse %s (%s): root JSON value must be an object", sc.Name, nf)
		}
		doc = &jsonDocAdapter{root: tree}
	} else {
		doc, err = ParseDocumentWithFormat(format, rawCopy)
		if err != nil {
			return nil, fmt.Errorf("parse %s (%s): %w", sc.Name, nf, err)
		}
	}
	sum := sha256.Sum256(rawCopy)
	s := &fileSnap{
		schemaName:  sc.Name,
		displayPath: nf,
		canonPath:   nf,
		format:      format,
		raw:         rawCopy,
		sha:         hex.EncodeToString(sum[:]),
		doc:         doc,
		tree:        tree,
	}
	tx.snaps[nf] = s
	tx.snapsByCanonKey[nf] = s
	tx.snapsBySchema[sc.Name] = s
	return s, nil
}

func (tx *Tx) commitMemory() error {
	if len(tx.ops) == 0 && len(tx.snaps) == 0 {
		files, rules := tx.collectPlanMetadata(nil)
		return writeDryRunPlan(tx.dryRunOut, tx.manifestSHA, tx.programArgs, files, rules, tx.sortedReads(), nil, tx.witnesses)
	}

	type memPending struct {
		schemaName string
		sc         *SchemaSpec
		snap       *fileSnap
		preDoc     VerbatimDoc
		doc        VerbatimDoc
		tree       *JsonNode
		hasWrites  bool
		needPre    bool
	}

	bySchema := make(map[string]*memPending, len(tx.snaps)+len(tx.ops))
	var schemaOrder []string
	ensurePending := func(sc *SchemaSpec, hasWrites, needPre bool) (*memPending, error) {
		if mp, ok := bySchema[sc.Name]; ok {
			if hasWrites {
				mp.hasWrites = true
			}
			if needPre {
				mp.needPre = true
			}
			return mp, nil
		}
		snap, err := tx.snapshotMemory(sc)
		if err != nil {
			return nil, err
		}
		mp := &memPending{
			schemaName: sc.Name,
			sc:         sc,
			snap:       snap,
			hasWrites:  hasWrites,
			needPre:    needPre,
		}
		bySchema[sc.Name] = mp
		schemaOrder = append(schemaOrder, sc.Name)
		return mp, nil
	}

	for _, op := range tx.ops {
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
		if _, err := ensurePending(sc, true, false); err != nil {
			return err
		}
	}
	for _, snap := range tx.snaps {
		sc := tx.schemas[snap.schemaName]
		if sc == nil {
			continue
		}
		if _, err := ensurePending(sc, false, false); err != nil {
			return err
		}
	}

	type parsedInvRefs struct {
		oldKeys []string
		newKeys []string
	}
	var invRefs []parsedInvRefs
	if len(tx.ops) > 0 && len(tx.invariants) > 0 {
		invRefs = make([]parsedInvRefs, len(tx.invariants))
		invSchemas := make(map[string]bool)
		for idx, inv := range tx.invariants {
			for _, sname := range inv.Schemas {
				invSchemas[sname] = true
			}
			oldKeys, newKeys, err := ExtractTwoStateRefs(inv.Expr)
			if err != nil {
				return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: err.Error()}
			}
			invRefs[idx] = parsedInvRefs{oldKeys: oldKeys, newKeys: newKeys}
			for _, rk := range oldKeys {
				if sname, _, ok := strings.Cut(rk, "."); ok && sname != "" {
					invSchemas[sname] = true
				}
			}
			for _, rk := range newKeys {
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
			if _, err := ensurePending(sc, false, true); err != nil {
				return fmt.Errorf("invariant schema %s: %w", sname, err)
			}
		}
	}
	sort.Strings(schemaOrder)

	for _, name := range schemaOrder {
		mp := bySchema[name]
		if mp.needPre {
			mp.preDoc = mp.snap.doc
		}
		if !mp.hasWrites {
			if mp.needPre {
				mp.doc = mp.preDoc
			}
			continue
		}
		if mp.snap.format == "json" {
			tree := mp.snap.tree.Clone()
			mp.tree = tree
			mp.doc = &jsonDocAdapter{root: tree}
		} else {
			doc, err := ParseDocumentWithFormat(mp.snap.format, mp.snap.raw)
			if err != nil {
				return fmt.Errorf("parse %s: %w", mp.snap.displayPath, err)
			}
			mp.doc = doc
		}
	}

	if len(tx.ops) == 0 {
		files, rules := tx.collectPlanMetadata(nil)
		return writeDryRunPlan(tx.dryRunOut, tx.manifestSHA, tx.programArgs, files, rules, tx.sortedReads(), nil, tx.witnesses)
	}

	rendered := make([]PlanOp, len(tx.ops))
	for i, op := range tx.ops {
		mp := bySchema[op.Schema]
		prev, existed := mp.doc.GetPath(op.Key)
		if existed {
			op.OldJSON = string(prev.Bytes())
		}
		switch op.Op {
		case "set":
			valNode, err := ParseStrictJSON(op.NewRaw)
			if err != nil {
				return &SchemaError{File: mp.sc.File, Reason: fmt.Sprintf("%s: invalid JSON value: %v", op.Key, err)}
			}
			if mp.snap.format == "json" {
				if err := mp.tree.SetPath(op.Key, valNode); err != nil {
					return &SchemaError{File: mp.sc.File, Reason: err.Error()}
				}
				op.NewJSON = string(valNode.Bytes())
			} else {
				valBytes := valNode.Bytes()
				if err := mp.doc.SetPath(op.Key, valBytes); err != nil {
					return &SchemaError{File: mp.sc.File, Reason: err.Error()}
				}
				op.NewJSON = string(valBytes)
			}
		case "delete":
			if mp.snap.format == "json" {
				if _, err := mp.tree.DeletePath(op.Key); err != nil {
					return &SchemaError{File: mp.sc.File, Reason: err.Error()}
				}
			} else {
				if _, err := ValidateDotPath(op.Key); err != nil {
					return &SchemaError{File: mp.sc.File, Reason: err.Error()}
				}
				if existed && !mp.doc.DeletePath(op.Key) {
					return &SchemaError{File: mp.sc.File, Reason: fmt.Sprintf("failed to delete key %q", op.Key)}
				}
			}
		}
		if !op.Dynamic && len(op.Allow) == 0 {
			op.Allow = []string{op.Key}
		}
		rendered[i] = op
	}

	for _, name := range schemaOrder {
		mp := bySchema[name]
		if !mp.hasWrites || mp.sc.Validate == nil {
			continue
		}
		valRoot := mp.tree
		if valRoot == nil {
			var err error
			valRoot, err = DocToJSONNode(mp.doc)
			if err != nil {
				return &SchemaError{File: mp.sc.File, Reason: err.Error()}
			}
		}
		if err := mp.sc.Validate(valRoot); err != nil {
			return &SchemaError{File: mp.sc.File, Reason: err.Error()}
		}
	}

	if len(tx.invariants) > 0 {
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
		for idx, inv := range tx.invariants {
			oldEnv := make(map[string][]byte, len(invRefs[idx].oldKeys))
			for _, rk := range invRefs[idx].oldKeys {
				sname, kpath, _ := strings.Cut(rk, ".")
				mp := bySchema[sname]
				if mp == nil {
					return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: fmt.Sprintf("missing schema %q", sname)}
				}
				rawVal, rerr := readField(mp.preDoc, sname, kpath)
				if rerr != nil {
					return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: rerr.Error()}
				}
				oldEnv[rk] = rawVal
			}
			newEnv := make(map[string][]byte, len(invRefs[idx].newKeys))
			for _, rk := range invRefs[idx].newKeys {
				sname, kpath, _ := strings.Cut(rk, ".")
				mp := bySchema[sname]
				if mp == nil {
					return &InvariantError{Name: inv.Name, Expr: inv.Expr, Reason: fmt.Sprintf("missing schema %q", sname)}
				}
				rawVal, rerr := readField(mp.doc, sname, kpath)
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

	shas := make(map[string]string, len(bySchema))
	for name, mp := range bySchema {
		shas[name] = mp.snap.sha
	}
	files, rules := tx.collectPlanMetadata(shas)
	return writeDryRunPlan(tx.dryRunOut, tx.manifestSHA, tx.programArgs, files, rules, tx.sortedReads(), rendered, tx.witnesses)
}

// WriteTraceTo writes observed flow-scoped access events as JSON to w without touching disk.
func (tx *Tx) WriteTraceTo(w io.Writer) error {
	events := tx.traceEvents
	if events == nil {
		events = []TraceEvent{}
	}
	payload := struct {
		Events []TraceEvent `json:"events"`
	}{
		Events: events,
	}
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	return enc.Encode(payload)
}
