package main

import (
	"fmt"
	"probatio-ire/runtime/rt"
	"sort"
	"strings"
)

func maxSeqForCapMap(mutSeqs map[string]uint64, capSpec string) uint64 {
	schema, pattern, _ := strings.Cut(capSpec, ".")
	prefix := schema + "\x00"
	var maxSeq uint64
	for mk, seq := range mutSeqs {
		if !strings.HasPrefix(mk, prefix) {
			continue
		}
		writtenKey := mk[len(prefix):]
		if rt.KeyPatternsOverlap(pattern, writtenKey) && seq > maxSeq {
			maxSeq = seq
		}
	}
	return maxSeq
}

func captureInvariantEnv(refs map[string]bool, bySchema map[string]*targetFile, out map[string][]byte) error {
	keys := make([]string, 0, len(refs))
	for rk := range refs {
		keys = append(keys, rk)
	}
	sort.Strings(keys)
	for _, rk := range keys {
		schemaName, keyPath, ok := strings.Cut(rk, ".")
		if !ok || schemaName == "" || keyPath == "" {
			return fmt.Errorf("invalid invariant field reference %q", rk)
		}
		tf, exists := bySchema[schemaName]
		if !exists {
			return fmt.Errorf("invariant references unknown schema %q", schemaName)
		}
		node, found := tf.GetPath(keyPath)
		if !found {
			isOpt := false
			for _, f := range tf.rule.Fields {
				if f.Path == keyPath && f.Optional {
					isOpt = true
					break
				}
			}
			if isOpt {
				out[rk] = []byte("null")
				continue
			}
			return fmt.Errorf("invariant field %s.%s missing from %s", schemaName, keyPath, tf.spec.File)
		}
		out[rk] = append([]byte(nil), node.Bytes()...)
	}
	return nil
}

func verifyWitnessReadsAndProves(w rt.PlanWitness, bySchema map[string]*targetFile) (unsupported int, err error) {
	wEnv := make(map[string][]byte, len(w.Reads))
	readKeys := make([]string, 0, len(w.Reads))
	for rk := range w.Reads {
		readKeys = append(readKeys, rk)
	}
	sort.Strings(readKeys)
	for _, ref := range readKeys {
		wantRaw := w.Reads[ref]
		schemaName, key, ok := strings.Cut(ref, ".")
		if !ok || schemaName == "" || key == "" {
			return 0, fmt.Errorf("witness %q has invalid read reference %q (expected Schema.key)", w.ID, ref)
		}
		tf, exists := bySchema[schemaName]
		if !exists {
			return 0, fmt.Errorf("witness %q read %q references unknown schema %q", w.ID, ref, schemaName)
		}
		wantNode, perr := rt.ParseStrictJSON([]byte(wantRaw))
		if perr != nil {
			return 0, fmt.Errorf("witness %q read %q has invalid JSON %q: %w", w.ID, ref, wantRaw, perr)
		}
		liveNode, found := tf.GetPath(key)
		if !found {
			return 0, fmt.Errorf("witness %q read %q is missing from live file %s", w.ID, ref, tf.spec.File)
		}
		liveBytes := liveNode.Bytes()
		if rt.CanonicalJSONKey(liveBytes) != rt.CanonicalJSONKey(wantNode.Bytes()) {
			return 0, fmt.Errorf("witness %q read mismatch for %s (witness=%s, live=%s)", w.ID, ref, wantRaw, string(liveBytes))
		}
		wEnv[ref] = liveBytes
	}
	if strings.TrimSpace(w.Proves) != "" {
		pass, sup, eerr := rt.EvalSimpleProves(w.Proves, wEnv)
		if eerr != nil {
			return 0, fmt.Errorf("witness %q proves %q error: %w", w.ID, w.Proves, eerr)
		}
		if !sup {
			return 1, fmt.Errorf("witness %q proves %q uses unsupported syntax", w.ID, w.Proves)
		}
		if !pass {
			return 0, fmt.Errorf("witness %q proves condition %q evaluated to false", w.ID, w.Proves)
		}
	}
	return 0, nil
}

func verifyPlanWitnessesStatic(doc *planDocument, bySchema map[string]*targetFile) (byID map[string]rt.PlanWitness, checkedUnref int, unsupported int, err error) {
	byID = make(map[string]rt.PlanWitness, len(doc.Witnesses))
	shaByFile := make(map[string]string, len(bySchema))
	for _, tf := range bySchema {
		shaByFile[tf.spec.File] = tf.spec.SHA256
	}
	for _, w := range doc.Witnesses {
		byID[w.ID] = w
		if w.Scope != "" {
			dgen, _, serr := rt.ParseTagScope(w.Scope)
			if serr != nil {
				return nil, 0, 0, fmt.Errorf("witness %q has malformed scope: %w", w.ID, serr)
			}
			if dgen != 0 {
				return nil, 0, 0, fmt.Errorf("witness %q has non-zero discard generation %d in scope", w.ID, dgen)
			}
		}
		for ref, wantSHA := range w.FileSHA256 {
			liveSHA, ok := shaByFile[ref]
			if !ok {
				if tf, sok := bySchema[ref]; sok {
					liveSHA = tf.spec.SHA256
					ok = true
				}
			}
			if !ok {
				return nil, 0, 0, fmt.Errorf("witness %q references unknown file/schema %q in file_sha256", w.ID, ref)
			}
			if liveSHA != wantSHA {
				return nil, 0, 0, fmt.Errorf("witness %q file_sha256 mismatch for %q (witness=%s, live=%s)", w.ID, ref, wantSHA, liveSHA)
			}
		}
	}
	referenced := make(map[string]bool)
	consumedBy := make(map[string]int)
	for i, op := range doc.Plan {
		for _, wid := range op.WitnessRefs {
			w, ok := byID[wid]
			if !ok {
				return nil, 0, 0, fmt.Errorf("plan[%d]: references unknown witness %q", i, wid)
			}
			referenced[wid] = true
			if w.Consumed {
				if prevIdx, used := consumedBy[wid]; used {
					return nil, 0, 0, fmt.Errorf("plan[%d]: consumed witness %q already referenced by plan[%d]", i, wid, prevIdx)
				}
				consumedBy[wid] = i
			}
		}
	}
	for _, w := range doc.Witnesses {
		if referenced[w.ID] {
			continue
		}
		if w.Scope != "" {
			_, caps, _ := rt.ParseTagScope(w.Scope)
			for capSpec, wantSeq := range caps {
				if wantSeq != 0 {
					return nil, checkedUnref, unsupported, fmt.Errorf("unreferenced witness %q scope expects non-zero seq %d for %s", w.ID, wantSeq, capSpec)
				}
			}
		}
		unsup, verr := verifyWitnessReadsAndProves(w, bySchema)
		if verr != nil {
			return nil, checkedUnref, unsupported + unsup, verr
		}
		checkedUnref++
	}
	return byID, checkedUnref, unsupported, nil
}

func witnessOverlapsOp(w rt.PlanWitness, schema, key string) bool {
	target := schema + "." + key
	if w.Scope != "" {
		_, caps, serr := rt.ParseTagScope(w.Scope)
		if serr == nil {
			for capSpec := range caps {
				if rt.KeyPatternsOverlap(capSpec, target) {
					return true
				}
			}
		}
	}
	for rk := range w.Reads {
		if rt.KeyPatternsOverlap(rk, target) {
			return true
		}
	}
	return false
}

func verifyOpWitnessesAtStep(opIdx int, op planOp, byID map[string]rt.PlanWitness, bySchema map[string]*targetFile, mutSeqs map[string]uint64, checkedIDs map[string]bool, hasFlowScope bool, activeFlowWitness map[string]bool) (verifiedTags map[string]bool, unsupported int, err error) {
	verifiedTags = make(map[string]bool, len(op.WitnessRefs))
	for _, wid := range op.WitnessRefs {
		w := byID[wid]
		// A witness already verified at the entry of the current contiguous non-empty flow block
		// remains valid for subsequent emits in that same flow block that do not re-mutate any
		// key covered by the witness itself (matching flow-prologue AssertFresh semantics).
		if hasFlowScope && activeFlowWitness[wid] && !witnessOverlapsOp(w, op.Schema, op.Key) {
			checkedIDs[w.ID] = true
			verifiedTags[w.Tag] = true
			continue
		}
		if w.Scope != "" {
			dgen, caps, serr := rt.ParseTagScope(w.Scope)
			if serr != nil || dgen != 0 {
				return nil, 0, fmt.Errorf("plan[%d]: witness %q has invalid scope %q", opIdx, w.ID, w.Scope)
			}
			capKeys := make([]string, 0, len(caps))
			for ck := range caps {
				capKeys = append(capKeys, ck)
			}
			sort.Strings(capKeys)
			for _, capSpec := range capKeys {
				wantSeq := caps[capSpec]
				curSeq := maxSeqForCapMap(mutSeqs, capSpec)
				if curSeq != wantSeq {
					return nil, 0, fmt.Errorf("plan[%d]: witness %q is stale for %s (scope seq=%d, current seq=%d)", opIdx, w.ID, capSpec, wantSeq, curSeq)
				}
			}
		} else {
			readKeys := make([]string, 0, len(w.Reads))
			for rk := range w.Reads {
				readKeys = append(readKeys, rk)
			}
			sort.Strings(readKeys)
			for _, rk := range readKeys {
				if maxSeqForCapMap(mutSeqs, rk) > 0 {
					return nil, 0, fmt.Errorf("plan[%d]: witness %q is stale: preceding plan op modified %s", opIdx, w.ID, rk)
				}
			}
		}
		unsup, verr := verifyWitnessReadsAndProves(w, bySchema)
		if verr != nil {
			return nil, unsup, fmt.Errorf("plan[%d]: %w", opIdx, verr)
		}
		if hasFlowScope {
			activeFlowWitness[w.ID] = true
		}
		checkedIDs[w.ID] = true
		verifiedTags[w.Tag] = true
	}
	return verifiedTags, 0, nil
}

func mermaidLabel(s string) string {
	s = strings.ReplaceAll(s, "\r\n", " ")
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, "\r", " ")
	s = strings.ReplaceAll(s, "\"", "&quot;")
	return s
}

func renderWitnessMermaid(doc *planDocument) []byte {
	var b strings.Builder
	b.WriteString("flowchart LR\n")
	fileNodeBySchema := make(map[string]string, len(doc.Files))
	fileNodeByPath := make(map[string]string, len(doc.Files))
	for i, f := range doc.Files {
		id := fmt.Sprintf("f%d", i)
		fileNodeBySchema[f.Schema] = id
		fileNodeByPath[f.File] = id
		shortSHA := f.SHA256
		if len(shortSHA) > 8 {
			shortSHA = shortSHA[:8]
		}
		fmt.Fprintf(&b, "  %s[\"%s (%s @%s)\"]\n", id, mermaidLabel(f.Schema), mermaidLabel(f.File), shortSHA)
	}
	witnessNode := make(map[string]string, len(doc.Witnesses))
	readNodeIdx := 0
	for i, w := range doc.Witnesses {
		wid := fmt.Sprintf("w%d", i)
		witnessNode[w.ID] = wid
		label := w.ID + ": " + w.Tag
		if w.Proves != "" {
			label += " [" + w.Proves + "]"
		}
		if w.Consumed {
			label += " (consumed)"
		}
		fmt.Fprintf(&b, "  %s[\"%s\"]\n", wid, mermaidLabel(label))
		linkedFromFile := make(map[string]bool)
		readKeys := make([]string, 0, len(w.Reads))
		for rk := range w.Reads {
			readKeys = append(readKeys, rk)
		}
		sort.Strings(readKeys)
		for _, rk := range readKeys {
			rid := fmt.Sprintf("r%d", readNodeIdx)
			readNodeIdx++
			fmt.Fprintf(&b, "  %s[\"%s = %s\"]\n", rid, mermaidLabel(rk), mermaidLabel(w.Reads[rk]))
			if schemaName, _, ok := strings.Cut(rk, "."); ok {
				if fid, fok := fileNodeBySchema[schemaName]; fok {
					fmt.Fprintf(&b, "  %s --> %s\n", fid, rid)
					linkedFromFile[fid] = true
				}
			}
			fmt.Fprintf(&b, "  %s --> %s\n", rid, wid)
		}
		shaKeys := make([]string, 0, len(w.FileSHA256))
		for sk := range w.FileSHA256 {
			shaKeys = append(shaKeys, sk)
		}
		sort.Strings(shaKeys)
		for _, sk := range shaKeys {
			fid := fileNodeByPath[sk]
			if fid == "" {
				fid = fileNodeBySchema[sk]
			}
			if fid != "" && !linkedFromFile[fid] {
				fmt.Fprintf(&b, "  %s --> %s\n", fid, wid)
				linkedFromFile[fid] = true
			}
		}
	}
	for i, op := range doc.Plan {
		oid := fmt.Sprintf("o%d", i)
		label := fmt.Sprintf("op[%d]: %s %s.%s", i, op.Op, op.Schema, op.Key)
		fmt.Fprintf(&b, "  %s[\"%s\"]\n", oid, mermaidLabel(label))
		if len(op.WitnessRefs) > 0 {
			for _, ref := range op.WitnessRefs {
				if wid, ok := witnessNode[ref]; ok {
					fmt.Fprintf(&b, "  %s --> %s\n", wid, oid)
				}
			}
		} else if fid, ok := fileNodeBySchema[op.Schema]; ok {
			fmt.Fprintf(&b, "  %s --> %s\n", fid, oid)
		}
	}
	return []byte(b.String())
}
