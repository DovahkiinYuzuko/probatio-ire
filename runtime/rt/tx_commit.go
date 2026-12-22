package rt

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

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
	schemaToKey := make(map[string]string, len(tx.snaps)+len(tx.ops))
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
		if ckey, seen := schemaToKey[sc.Name]; seen {
			opKeys[i] = ckey
			byKey[ckey].hasWrites = true
			continue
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
			schemaToKey[sc.Name] = ckey
			keys = append(keys, ckey)
		} else {
			_ = parentRoot.Close()
			if pf.schemaName != sc.Name || (pf.sc != nil && pf.sc.Name != sc.Name) {
				return fmt.Errorf("schemas %s and %s alias the same physical file %s", pf.schemaName, sc.Name, canon)
			}
			schemaToKey[sc.Name] = ckey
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
			schemaToKey[snap.schemaName] = ckey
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
		schemaToKey[snap.schemaName] = ckey
		keys = append(keys, ckey)
	}
	type parsedInvRefs struct {
		oldKeys []string
		newKeys []string
	}
	var invRefs []parsedInvRefs
	invSchemas := make(map[string]bool)
	if len(tx.ops) > 0 && len(tx.invariants) > 0 {
		invRefs = make([]parsedInvRefs, len(tx.invariants))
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
			if ckey, seen := schemaToKey[sname]; seen {
				byKey[ckey].needPre = true
				continue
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
				schemaToKey[sc.Name] = ckey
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
			schemaToKey[sc.Name] = ckey
			keys = append(keys, ckey)
		}
	}
	sort.Strings(keys)

	reqs := make([]lockRequest, 0, len(keys))
	for _, k := range keys {
		pf := byKey[k]
		lkey, lentry := acquireInProcessLock(pf.canonPath)
		defer releaseInProcessLock(lkey, lentry)
		reqs = append(reqs, lockRequest{path: pf.canonPath, skipReadOnly: !pf.hasWrites, alreadyCanon: true})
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
		snap, wasRead := tx.findSnapByCanon(pf.canonPath)
		if wasRead {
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
			if wasRead && snap.doc != nil && snap.format == pf.format {
				pf.preDoc = snap.doc
			} else if pf.format == "json" {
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
			var tree *JsonNode
			if wasRead && snap.tree != nil {
				tree = snap.tree.Clone()
			} else if pf.preDoc != nil {
				if ja, ok := pf.preDoc.(*jsonDocAdapter); ok && ja.root != nil {
					tree = ja.root.Clone()
				}
			}
			if tree == nil {
				var err error
				tree, err = ParseStrictJSON(diskRaw)
				if err != nil {
					return fmt.Errorf("parse %s: %w", pf.displayPath, err)
				}
				if tree.Kind != JSONObject {
					return fmt.Errorf("parse %s: root JSON value must be an object", pf.displayPath)
				}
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
		tx.snapsByCanonKey = make(map[string]*fileSnap)
		tx.snapsBySchema = make(map[string]*fileSnap)
		return nil
	}

	// Apply staged plan strictly in memory.
	rendered := make([]PlanOp, len(tx.ops))
	for i, op := range tx.ops {
		pf := byKey[opKeys[i]]
		var prev *JsonNode
		var existed bool
		if tx.dryRun || (op.Op == "delete" && pf.format != "json") {
			prev, existed = pf.doc.GetPath(op.Key)
			if tx.dryRun && existed {
				op.OldJSON = string(prev.Bytes())
			}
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
				if tx.dryRun {
					op.NewJSON = string(valNode.Bytes())
				}
			} else {
				valBytes := valNode.Bytes()
				if err := pf.doc.SetPath(op.Key, valBytes); err != nil {
					return &SchemaError{File: pf.sc.File, Reason: err.Error()}
				}
				if tx.dryRun {
					op.NewJSON = string(valBytes)
				}
			}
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
		for idx, inv := range tx.invariants {
			oldKeys := invRefs[idx].oldKeys
			newKeys := invRefs[idx].newKeys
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
	tx.snapsByCanonKey = make(map[string]*fileSnap)
	tx.snapsBySchema = make(map[string]*fileSnap)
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

func (tx *Tx) collectPlanMetadata(touchedSHAs map[string]string) ([]PlanFileSpec, map[string]SchemaRule) {
	bySchema := make(map[string]PlanFileSpec)
	for _, sc := range tx.schemas {
		if sha, ok := touchedSHAs[sc.Name]; ok {
			bySchema[sc.Name] = PlanFileSpec{Schema: sc.Name, File: filepath.ToSlash(filepath.Clean(sc.File)), SHA256: sha}
			continue
		}
		if snap, ok := tx.snapsBySchema[sc.Name]; ok && snap.schemaName == sc.Name {
			bySchema[sc.Name] = PlanFileSpec{Schema: sc.Name, File: filepath.ToSlash(filepath.Clean(sc.File)), SHA256: snap.sha}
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
