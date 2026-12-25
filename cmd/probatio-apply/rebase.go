package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"

	"probatio-ire/runtime/rt"
)

type loadedPlan struct {
	path      string
	canonPath string
	info      os.FileInfo
	doc       *planDocument
}

func loadAndDecodePlanFile(planPath string) (*loadedPlan, error) {
	raw, err := os.ReadFile(planPath)
	if err != nil {
		return nil, fmt.Errorf("read plan %s: %w", planPath, err)
	}
	canon, err := canonicalPath(planPath)
	if err != nil {
		return nil, fmt.Errorf("resolve plan path %s: %w", planPath, err)
	}
	info, err := os.Stat(canon)
	if err != nil {
		return nil, fmt.Errorf("stat plan %s: %w", planPath, err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("parse strict plan JSON %s: %w", planPath, err)
	}
	doc, err := decodePlan(root)
	if err != nil {
		return nil, fmt.Errorf("invalid plan %s: %w", planPath, err)
	}
	return &loadedPlan{
		path:      planPath,
		canonPath: canon,
		info:      info,
		doc:       doc,
	}, nil
}

func parseTargetFormatDoc(format string, raw []byte, fileLabel string) (*rt.JsonNode, rt.VerbatimDoc, error) {
	if format == "json" {
		tree, err := rt.ParseStrictJSON(raw)
		if err != nil {
			return nil, nil, fmt.Errorf("parse strict target JSON %s: %w", fileLabel, err)
		}
		if tree.Kind != rt.JSONObject {
			return nil, nil, fmt.Errorf("target JSON %s: root must be an object", fileLabel)
		}
		return tree, nil, nil
	}
	vdoc, err := rt.ParseDocumentWithFormat(format, raw)
	if err != nil {
		return nil, nil, fmt.Errorf("parse target %s file %s: %w", format, fileLabel, err)
	}
	return nil, vdoc, nil
}

func encodeTargetFileBytes(tf *targetFile) []byte {
	if tf.format == "json" {
		return tf.tree.FormatPretty()
	}
	return tf.doc.Bytes()
}

func extractPlanWriteRefs(doc *planDocument) []rt.KeyRef {
	out := make([]rt.KeyRef, 0, len(doc.Plan))
	for _, op := range doc.Plan {
		out = append(out, rt.KeyRef{
			Schema: op.Schema,
			File:   op.File,
			Key:    op.Key,
			Source: "write",
		})
	}
	return out
}

func extractPlanReadRefs(doc *planDocument, fileBySchema map[string]string) ([]rt.KeyRef, error) {
	var out []rt.KeyRef
	schemaByFile := make(map[string]string, len(fileBySchema))
	for s, f := range fileBySchema {
		schemaByFile[normRelPath(f)] = s
	}
	for _, r := range doc.Reads {
		out = append(out, rt.KeyRef{
			Schema: r.Schema,
			File:   r.File,
			Key:    r.Key,
			Source: "read",
		})
	}
	for _, op := range doc.Plan {
		if op.HasOld {
			out = append(out, rt.KeyRef{
				Schema: op.Schema,
				File:   op.File,
				Key:    op.Key,
				Source: "op_old",
			})
		}
	}
	for _, w := range doc.Witnesses {
		for rk := range w.Reads {
			sname, key, ok := strings.Cut(rk, ".")
			if !ok || sname == "" || key == "" {
				return nil, fmt.Errorf("witness %q has invalid read reference %q", w.ID, rk)
			}
			out = append(out, rt.KeyRef{
				Schema: sname,
				File:   fileBySchema[sname],
				Key:    key,
				Source: "witness_read",
			})
		}
		if w.Scope != "" {
			dgen, caps, serr := rt.ParseTagScope(w.Scope)
			if serr != nil {
				return nil, fmt.Errorf("witness %q has malformed scope: %w", w.ID, serr)
			}
			if dgen != 0 {
				return nil, fmt.Errorf("witness %q has non-zero discard generation %d in scope", w.ID, dgen)
			}
			for capSpec := range caps {
				sname, key, hasDot := strings.Cut(capSpec, ".")
				if !hasDot || key == "" {
					key = "*"
				}
				out = append(out, rt.KeyRef{
					Schema: sname,
					File:   fileBySchema[sname],
					Key:    key,
					Source: "witness_scope",
				})
			}
		}
		// Opaque file-level witness: pins file_sha256 without explicit key-level reads or scope.
		// Fail closed by treating the entire referenced file as a wildcard read dependency.
		if len(w.FileSHA256) > 0 && w.Scope == "" && len(w.Reads) == 0 {
			for ref := range w.FileSHA256 {
				sname := ""
				file := ""
				if f, ok := fileBySchema[ref]; ok {
					sname = ref
					file = f
				} else {
					file = normRelPath(ref)
					sname = schemaByFile[file]
				}
				out = append(out, rt.KeyRef{
					Schema: sname,
					File:   file,
					Key:    "*",
					Source: "witness_file",
				})
			}
		}
	}
	return out, nil
}

func validatePlanProofMetaAgainstPolicy(planLabel string, doc *planDocument, pol *policyDoc) error {
	if pol == nil {
		return nil
	}
	if pol.RequireProofVerifier != "" {
		if doc.ProofMeta == nil {
			return fmt.Errorf("%s: policy requires proof_meta verifier %q, but plan omits proof_meta", planLabel, pol.RequireProofVerifier)
		}
		if doc.ProofMeta.Verifier != pol.RequireProofVerifier {
			return fmt.Errorf("%s: policy proof verifier mismatch: plan=%q policy=%q", planLabel, doc.ProofMeta.Verifier, pol.RequireProofVerifier)
		}
	}
	if pol.RequireProofLockSHA256 != "" {
		if doc.ProofMeta == nil {
			return fmt.Errorf("%s: policy requires proof_lock_sha256 (%s), but plan omits proof_meta", planLabel, pol.RequireProofLockSHA256)
		}
		if doc.ProofMeta.ProofLockSHA256 != pol.RequireProofLockSHA256 {
			return fmt.Errorf("%s: policy proof_lock_sha256 mismatch: plan=%s policy=%s", planLabel, doc.ProofMeta.ProofLockSHA256, pol.RequireProofLockSHA256)
		}
	}
	if (pol.RequireProofVerifier != "" || pol.RequireProofLockSHA256 != "") && doc.ProofMeta != nil && doc.ProofMeta.Verifier == rt.LeanBVSolverName && !doc.ProofMeta.KernelChecked {
		return fmt.Errorf("%s: policy requires kernel_checked=true for %s proof_meta", planLabel, rt.LeanBVSolverName)
	}
	return nil
}

func validatePlanMetadataAgainstPolicy(planLabel string, doc *planDocument, pol *policyDoc, allowEmptySchemaOps bool) (map[string]planFile, error) {
	if pol != nil && pol.ManifestSHA256 != "" {
		if doc.ManifestSHA256 == "" {
			return nil, fmt.Errorf("%s: policy requires manifest_sha256 (%s), but plan omits it", planLabel, pol.ManifestSHA256)
		}
		if doc.ManifestSHA256 != pol.ManifestSHA256 {
			return nil, fmt.Errorf("%s: policy manifest_sha256 mismatch: plan=%s policy=%s", planLabel, doc.ManifestSHA256, pol.ManifestSHA256)
		}
	}
	if err := validatePlanProofMetaAgainstPolicy(planLabel, doc, pol); err != nil {
		return nil, err
	}
	filesBySchema := make(map[string]planFile, len(doc.Files))
	for _, pf := range doc.Files {
		if _, dup := filesBySchema[pf.Schema]; dup {
			return nil, fmt.Errorf("%s: duplicate file entry for schema %q", planLabel, pf.Schema)
		}
		if !isSHA256Hex(pf.SHA256) {
			return nil, fmt.Errorf("%s: schema %q has invalid sha256 digest %q", planLabel, pf.Schema, pf.SHA256)
		}
		rule, hasRule := doc.Schemas[pf.Schema]
		if !hasRule {
			return nil, fmt.Errorf("%s: schema %q listed in files is missing from schemas section", planLabel, pf.Schema)
		}
		if err := validateCanonicalPlanPath(pf.File); err != nil {
			return nil, fmt.Errorf("%s: schema %q: %w", planLabel, pf.Schema, err)
		}
		if err := validateCanonicalPlanPath(rule.File); err != nil {
			return nil, fmt.Errorf("%s: schema %q rule: %w", planLabel, pf.Schema, err)
		}
		if rule.File != pf.File {
			return nil, fmt.Errorf("%s: schema %q file path mismatch: files=%q schemas=%q", planLabel, pf.Schema, pf.File, rule.File)
		}
		if pol != nil {
			if !pol.AllowedFiles[pf.File] {
				return nil, fmt.Errorf("%s: policy denied file %q for schema %q", planLabel, pf.File, pf.Schema)
			}
			if !pol.HasSchemas {
				return nil, fmt.Errorf("%s: policy missing required pinned \"schemas\" section", planLabel)
			}
			pinned, ok := pol.Schemas[pf.Schema]
			if !ok {
				return nil, fmt.Errorf("%s: policy denied unpinned schema %q", planLabel, pf.Schema)
			}
			if reason := diffSchemaRule(rule, pinned); reason != "" {
				return nil, fmt.Errorf("%s: policy schema mismatch for %q: %s", planLabel, pf.Schema, reason)
			}
		}
		filesBySchema[pf.Schema] = pf
	}
	for i, op := range doc.Plan {
		pf, ok := filesBySchema[op.Schema]
		if !ok {
			if allowEmptySchemaOps {
				continue
			}
			return nil, fmt.Errorf("%s: plan[%d]: schema %q missing from files/schemas snapshots", planLabel, i, op.Schema)
		}
		rule := doc.Schemas[op.Schema]
		if err := validateCanonicalPlanPath(op.File); err != nil {
			return nil, fmt.Errorf("%s: plan[%d]: %w", planLabel, i, err)
		}
		if op.File != pf.File {
			return nil, fmt.Errorf("%s: plan[%d]: file path mismatch for schema %q (%q vs %q)", planLabel, i, op.Schema, op.File, pf.File)
		}
		if _, err := rt.ValidateDotPath(op.Key); err != nil {
			return nil, fmt.Errorf("%s: plan[%d]: invalid key %q: %w", planLabel, i, op.Key, err)
		}
		if len(op.Allow) == 0 {
			return nil, fmt.Errorf("%s: plan[%d]: missing non-empty allowlist for key %q", planLabel, i, op.Key)
		}
		for _, a := range op.Allow {
			if a != "" {
				if _, err := rt.ValidateDotPath(a); err != nil {
					return nil, fmt.Errorf("%s: plan[%d]: invalid allowlist entry %q: %w", planLabel, i, a, err)
				}
			}
		}
		if !rt.KeyAllowed(op.Allow, op.Key) {
			return nil, fmt.Errorf("%s: plan[%d]: key %q is outside allowlist [%s]", planLabel, i, op.Key, strings.Join(op.Allow, ", "))
		}
		if !schemaRuleHasKey(rule, op.Key) {
			return nil, fmt.Errorf("%s: plan[%d]: key %q is not declared in schema %q", planLabel, i, op.Key, op.Schema)
		}
		if pol != nil && pol.HasWrites {
			allowed := pol.AllowedWrites[op.Schema]
			if !rt.KeyAllowed(allowed, op.Key) {
				return nil, fmt.Errorf("%s: plan[%d]: policy denied write to %s.%s", planLabel, i, op.Schema, op.Key)
			}
			for _, a := range op.Allow {
				if !rt.KeyAllowed(allowed, a) {
					return nil, fmt.Errorf("%s: plan[%d]: policy denied allowlist entry %q for schema %q", planLabel, i, a, op.Schema)
				}
			}
		}
		if pol != nil && pol.HasFlowWrites {
			if op.Flow == "" {
				return nil, fmt.Errorf("%s: plan[%d]: policy requires non-empty flow name for write to %s.%s", planLabel, i, op.Schema, op.Key)
			}
			if !flowWriteAllowed(pol.FlowWrites[op.Flow], op.Schema, op.Key) {
				return nil, fmt.Errorf("%s: plan[%d]: policy denied flow %q write to %s.%s", planLabel, i, op.Flow, op.Schema, op.Key)
			}
			for _, a := range op.Allow {
				if !flowWriteAllowed(pol.FlowWrites[op.Flow], op.Schema, a) {
					return nil, fmt.Errorf("%s: plan[%d]: policy denied flow %q allowlist entry %q for schema %q", planLabel, i, op.Flow, a, op.Schema)
				}
			}
		}
	}
	return filesBySchema, nil
}

func verifyPlanReadsAgainstLive(planLabel string, doc *planDocument, bySchema map[string]*targetFile) error {
	for i, r := range doc.Reads {
		tf, ok := bySchema[r.Schema]
		if !ok {
			return fmt.Errorf("%s: reads[%d]: references unknown schema %q", planLabel, i, r.Schema)
		}
		if normRelPath(r.File) != normRelPath(tf.spec.File) {
			return fmt.Errorf("%s: reads[%d]: file path mismatch for schema %q (%q vs %q)", planLabel, i, r.Schema, r.File, tf.spec.File)
		}
		node, exists := tf.GetPath(r.Key)
		if r.Missing {
			if exists {
				return fmt.Errorf("%s: read-set conflict on %s.%s: expected key to be absent, but live value is %s", planLabel, r.Schema, r.Key, string(node.Bytes()))
			}
			continue
		}
		if !exists {
			return fmt.Errorf("%s: read-set conflict on %s.%s: expected %s, but key is missing in live snapshot", planLabel, r.Schema, r.Key, r.Value)
		}
		liveBytes := node.Bytes()
		if rt.CanonicalJSONKey(liveBytes) != rt.CanonicalJSONKey([]byte(r.Value)) {
			return fmt.Errorf("%s: read-set conflict on %s.%s: plan read %s, live snapshot has %s", planLabel, r.Schema, r.Key, r.Value, string(liveBytes))
		}
	}
	return nil
}

func verifyPlanWitnessesStaticWithBaseSHAs(doc *planDocument, bySchema map[string]*targetFile, expectedFileSHAs map[string]string, expectedSchemaSHAs map[string]string) (byID map[string]rt.PlanWitness, checkedUnref int, unsupported int, err error) {
	byID = make(map[string]rt.PlanWitness, len(doc.Witnesses))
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
			baseSHA, ok := expectedFileSHAs[normRelPath(ref)]
			if !ok {
				baseSHA, ok = expectedSchemaSHAs[ref]
			}
			if !ok {
				return nil, 0, 0, fmt.Errorf("witness %q references unknown file/schema %q in file_sha256", w.ID, ref)
			}
			if baseSHA != wantSHA {
				return nil, 0, 0, fmt.Errorf("witness %q file_sha256 mismatch for %q (witness=%s, expected_base=%s)", w.ID, ref, wantSHA, baseSHA)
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

func executePlanOpsInMemory(planLabel string, doc *planDocument, pol *policyDoc, bySchema map[string]*targetFile, enforcePolicyTags bool) (inverseForward []rt.PlanOp, wChecked int, wUnsup int, err error) {
	expectedFileSHAs := make(map[string]string, len(doc.Files))
	expectedSchemaSHAs := make(map[string]string, len(doc.Files))
	for _, pf := range doc.Files {
		expectedFileSHAs[normRelPath(pf.File)] = pf.SHA256
		expectedSchemaSHAs[pf.Schema] = pf.SHA256
	}
	witnessByID, wCheckedUnref, wUnsupStatic, werr := verifyPlanWitnessesStaticWithBaseSHAs(doc, bySchema, expectedFileSHAs, expectedSchemaSHAs)
	if werr != nil {
		return nil, wCheckedUnref, wUnsupStatic, fmt.Errorf("%s: witness verification failed: %w", planLabel, werr)
	}
	wUnsup = wUnsupStatic

	mutSeqs := make(map[string]uint64)
	var writeSeq uint64
	checkedWitnessIDs := make(map[string]bool)
	referencedVerifiedTags := make(map[string]bool)
	seenPlanFlows := make(map[string]bool)
	flowConsumedSatisfied := make(map[string]map[string]bool)
	var curFlow string
	activeFlowWitness := make(map[string]bool)

	for i, op := range doc.Plan {
		if op.Flow == "" || op.Flow != curFlow {
			curFlow = op.Flow
			clear(activeFlowWitness)
		}
		seenPlanFlows[op.Flow] = true
		opVerifiedTags, stepUnsup, stepErr := verifyOpWitnessesAtStep(i, op, witnessByID, bySchema, mutSeqs, checkedWitnessIDs, curFlow != "", activeFlowWitness)
		if stepUnsup > 0 {
			wUnsup += stepUnsup
		}
		if stepErr != nil {
			return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: witness verification failed: %w", planLabel, stepErr)
		}
		for tag := range opVerifiedTags {
			referencedVerifiedTags[tag] = true
		}
		if pol != nil && enforcePolicyTags {
			for _, reqTag := range pol.FlowRequiredTags[op.Flow] {
				if !opVerifiedTags[reqTag] {
					return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: policy requires verified witness for tag %q on flow %q", planLabel, i, reqTag, op.Flow)
				}
			}
			for _, wid := range op.WitnessRefs {
				w := witnessByID[wid]
				if w.Consumed {
					if flowConsumedSatisfied[op.Flow] == nil {
						flowConsumedSatisfied[op.Flow] = make(map[string]bool)
					}
					flowConsumedSatisfied[op.Flow][w.Tag] = true
				}
			}
		}

		tf := bySchema[op.Schema]
		prevNode, existed := tf.GetPath(op.Key)
		var prevRaw string
		if existed {
			prevRaw = string(prevNode.Bytes())
		}
		if op.HasOld {
			if !existed {
				return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: specifies \"old\" (%s) for key %q, which does not exist", planLabel, i, op.OldJSON, op.Key)
			}
			if rt.CanonicalJSONKey([]byte(op.OldJSON)) != rt.CanonicalJSONKey([]byte(prevRaw)) {
				return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: \"old\" value mismatch for key %q (plan=%s, actual=%s)", planLabel, i, op.Key, op.OldJSON, prevRaw)
			}
		}
		switch op.Op {
		case "set":
			valNode, perr := rt.ParseStrictJSON([]byte(op.NewJSON))
			if perr != nil {
				return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: invalid strict JSON in \"new\": %w", planLabel, i, perr)
			}
			if tf.format == "json" {
				if serr := tf.tree.SetPath(op.Key, valNode); serr != nil {
					return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: set %s: %w", planLabel, i, op.Key, serr)
				}
			} else {
				if serr := tf.doc.SetPath(op.Key, valNode.Bytes()); serr != nil {
					return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: set %s: %w", planLabel, i, op.Key, serr)
				}
			}
			if existed {
				inverseForward = append(inverseForward, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "set",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					OldJSON: string(valNode.Bytes()),
					NewJSON: prevRaw,
					Origin:  "rollback:" + op.Origin,
				})
			} else {
				inverseForward = append(inverseForward, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "delete",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					OldJSON: string(valNode.Bytes()),
					Origin:  "rollback:" + op.Origin,
				})
			}
		case "delete":
			if tf.format == "json" {
				if _, derr := tf.tree.DeletePath(op.Key); derr != nil {
					return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: delete %s: %w", planLabel, i, op.Key, derr)
				}
			} else {
				if existed && !tf.doc.DeletePath(op.Key) {
					return nil, wCheckedUnref + len(checkedWitnessIDs), wUnsup, fmt.Errorf("%s: plan[%d]: delete %s failed", planLabel, i, op.Key)
				}
			}
			if existed {
				inverseForward = append(inverseForward, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "set",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					NewJSON: prevRaw,
					Origin:  "rollback:" + op.Origin,
				})
			}
		}
		tf.touched = true
		writeSeq++
		mutSeqs[op.Schema+"\x00"+op.Key] = writeSeq
		if len(activeFlowWitness) > 0 {
			opRefSet := make(map[string]bool, len(op.WitnessRefs))
			for _, wid := range op.WitnessRefs {
				opRefSet[wid] = true
			}
			for wid := range activeFlowWitness {
				if !opRefSet[wid] && witnessOverlapsOp(witnessByID[wid], op.Schema, op.Key) {
					delete(activeFlowWitness, wid)
				}
			}
		}
	}
	wChecked = wCheckedUnref + len(checkedWitnessIDs)

	if pol != nil && enforcePolicyTags && len(doc.Plan) > 0 {
		for flowName := range seenPlanFlows {
			for _, consTag := range pol.FlowConsumedTags[flowName] {
				if !flowConsumedSatisfied[flowName][consTag] {
					return nil, wChecked, wUnsup, fmt.Errorf("%s: policy requires verified consumed witness for tag %q on flow %q", planLabel, consTag, flowName)
				}
			}
		}
		for _, reqTag := range pol.RequiredTags {
			if !referencedVerifiedTags[reqTag] {
				return nil, wChecked, wUnsup, fmt.Errorf("%s: policy requires verified witness for global tag %q", planLabel, reqTag)
			}
		}
	}
	return inverseForward, wChecked, wUnsup, nil
}

func evaluatePolicyInvariants(label string, invs []rt.InvariantRule, oldEnv, newEnv map[string][]byte) (int, error) {
	checked := 0
	for _, inv := range invs {
		pass, sup, ierr := rt.EvalTwoStateInvariant(inv.Expr, oldEnv, newEnv)
		if ierr != nil {
			return checked, fmt.Errorf("%s: invariant %q (%s) evaluation error: %w", label, inv.Name, inv.Expr, ierr)
		}
		if !sup {
			return checked, fmt.Errorf("%s: invariant %q (%s) uses unsupported syntax", label, inv.Name, inv.Expr)
		}
		if !pass {
			return checked, fmt.Errorf("%s: invariant %q (%s) violated", label, inv.Name, inv.Expr)
		}
		checked++
	}
	return checked, nil
}

// applyRawOpsInMemory applies a list of rt.PlanOp onto bySchema (used to reconstruct S0 from S1).
func applyRawOpsInMemory(label string, ops []rt.PlanOp, bySchema map[string]*targetFile) error {
	for i, op := range ops {
		tf, ok := bySchema[op.Schema]
		if !ok {
			return fmt.Errorf("%s: op[%d] references unknown schema %q", label, i, op.Schema)
		}
		prevNode, existed := tf.GetPath(op.Key)
		var prevRaw string
		if existed {
			prevRaw = string(prevNode.Bytes())
		}
		if op.OldJSON != "" {
			if !existed {
				return fmt.Errorf("%s: op[%d] expects key %s.%s=%s on disk, but key is absent", label, i, op.Schema, op.Key, op.OldJSON)
			}
			if rt.CanonicalJSONKey([]byte(op.OldJSON)) != rt.CanonicalJSONKey([]byte(prevRaw)) {
				return fmt.Errorf("%s: op[%d] expects key %s.%s=%s on disk, got %s", label, i, op.Schema, op.Key, op.OldJSON, prevRaw)
			}
		}
		switch op.Op {
		case "set":
			valNode, err := rt.ParseStrictJSON([]byte(op.NewJSON))
			if err != nil {
				return fmt.Errorf("%s: op[%d] invalid JSON value: %w", label, i, err)
			}
			if tf.format == "json" {
				if err := tf.tree.SetPath(op.Key, valNode); err != nil {
					return fmt.Errorf("%s: op[%d] set %s.%s: %w", label, i, op.Schema, op.Key, err)
				}
			} else {
				if err := tf.doc.SetPath(op.Key, valNode.Bytes()); err != nil {
					return fmt.Errorf("%s: op[%d] set %s.%s: %w", label, i, op.Schema, op.Key, err)
				}
			}
		case "delete":
			if tf.format == "json" {
				if _, err := tf.tree.DeletePath(op.Key); err != nil {
					return fmt.Errorf("%s: op[%d] delete %s.%s: %w", label, i, op.Schema, op.Key, err)
				}
			} else {
				if existed && !tf.doc.DeletePath(op.Key) {
					return fmt.Errorf("%s: op[%d] delete %s.%s failed", label, i, op.Schema, op.Key)
				}
			}
		default:
			return fmt.Errorf("%s: op[%d] unsupported op %q", label, i, op.Op)
		}
	}
	return nil
}

func toRuntimePlanOps(ops []planOp) []rt.PlanOp {
	out := make([]rt.PlanOp, len(ops))
	for i, op := range ops {
		out[i] = rt.PlanOp{
			Flow:        op.Flow,
			Schema:      op.Schema,
			File:        op.File,
			Op:          op.Op,
			Key:         op.Key,
			Dynamic:     op.Dynamic,
			Allow:       append([]string(nil), op.Allow...),
			OldJSON:     op.OldJSON,
			NewJSON:     op.NewJSON,
			Origin:      op.Origin,
			WitnessRefs: append([]string(nil), op.WitnessRefs...),
		}
	}
	return out
}

func inferInverseOpsFromForwardPlan(prior *planDocument) ([]rt.PlanOp, error) {
	inv := make([]rt.PlanOp, 0, len(prior.Plan))
	for i := len(prior.Plan) - 1; i >= 0; i-- {
		op := prior.Plan[i]
		switch op.Op {
		case "set":
			if op.HasOld {
				inv = append(inv, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "set",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					OldJSON: op.NewJSON,
					NewJSON: op.OldJSON,
					Origin:  "rollback:" + op.Origin,
				})
			} else {
				inv = append(inv, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "delete",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					OldJSON: op.NewJSON,
					Origin:  "rollback:" + op.Origin,
				})
			}
		case "delete":
			if !op.HasOld {
				return nil, fmt.Errorf("prior forward plan op[%d] deletes %s.%s without \"old\" pre-image; pass the --rollback-out file to --rebase-after instead", i, op.Schema, op.Key)
			}
			inv = append(inv, rt.PlanOp{
				Flow:    op.Flow,
				Schema:  op.Schema,
				File:    op.File,
				Op:      "set",
				Key:     op.Key,
				Dynamic: op.Dynamic,
				Allow:   append([]string(nil), op.Allow...),
				NewJSON: op.OldJSON,
				Origin:  "rollback:" + op.Origin,
			})
		default:
			return nil, fmt.Errorf("prior forward plan op[%d] unsupported op %q", i, op.Op)
		}
	}
	return inv, nil
}

func verifyForwardPriorAppliedOnDisk(prior *planDocument, bySchema map[string]*targetFile) error {
	// Track the final expected state of each written key in prior.Plan.
	type finalState struct {
		op      string
		newJSON string
	}
	finals := make(map[string]finalState)
	order := make([]string, 0, len(prior.Plan))
	for _, op := range prior.Plan {
		k := op.Schema + "\x00" + op.Key
		if _, seen := finals[k]; !seen {
			order = append(order, k)
		}
		finals[k] = finalState{op: op.Op, newJSON: op.NewJSON}
	}
	for _, k := range order {
		sname, keyPath, _ := strings.Cut(k, "\x00")
		tf := bySchema[sname]
		fs := finals[k]
		node, exists := tf.GetPath(keyPath)
		if fs.op == "delete" {
			if exists {
				return fmt.Errorf("prior plan deleted %s.%s, but key still exists on disk (%s)", sname, keyPath, string(node.Bytes()))
			}
			continue
		}
		if !exists {
			return fmt.Errorf("prior plan set %s.%s=%s, but key is absent on disk", sname, keyPath, fs.newJSON)
		}
		if rt.CanonicalJSONKey(node.Bytes()) != rt.CanonicalJSONKey([]byte(fs.newJSON)) {
			return fmt.Errorf("prior plan set %s.%s=%s, but disk has %s", sname, keyPath, fs.newJSON, string(node.Bytes()))
		}
	}
	return nil
}

func applyRebasePlansWithOptions(planPaths []string, opts applyOptions) (applyResult, error) {
	baseDir := opts.BaseDir
	if baseDir == "" {
		baseDir = "."
	}
	checkOnly := opts.CheckOnly
	res := applyResult{CheckOnly: checkOnly, Files: []string{}}

	if checkOnly && opts.RollbackOut != "" {
		return res, fmt.Errorf("--rollback-out cannot be combined with --check-only")
	}
	if opts.Rollback {
		return res, fmt.Errorf("--rollback cannot be combined with --rebase or --rebase-after")
	}
	if opts.Rebase && opts.RebaseAfter != "" {
		return res, fmt.Errorf("--rebase and --rebase-after cannot be combined")
	}
	if opts.WitnessMermaidOut != "" {
		return res, fmt.Errorf("--witness-mermaid-out is not supported with --rebase or --rebase-after")
	}
	if opts.ReplaySHA256 != "" && !isSHA256Hex(opts.ReplaySHA256) {
		return res, fmt.Errorf("--replay-sha256 must be 64 lowercase hex chars")
	}
	if opts.ReplaySHA256 != "" && opts.ReplayBin == "" {
		return res, fmt.Errorf("--replay-sha256 requires --replay-bin")
	}
	if opts.PolicyPath == "" && !opts.AllowNoPolicy {
		return res, fmt.Errorf("missing required --policy <policy.json> (pass --allow-no-policy to explicitly opt out in local development)")
	}
	if opts.BaselinePolicyPath != "" && opts.PolicyPath == "" {
		return res, fmt.Errorf("--baseline-policy requires --policy")
	}

	isPostApplyMode := opts.RebaseAfter != ""
	if isPostApplyMode {
		if len(planPaths) != 1 {
			return res, fmt.Errorf("--rebase-after requires exactly 1 subsequent plan file, got %d", len(planPaths))
		}
	} else {
		if len(planPaths) < 2 {
			return res, fmt.Errorf("--rebase requires at least 2 plan files, got %d", len(planPaths))
		}
	}

	var pol *policyDoc
	var canonPolicyPath string
	var policyInfo os.FileInfo
	if opts.PolicyPath != "" {
		p, err := loadPolicy(opts.PolicyPath)
		if err != nil {
			return res, err
		}
		if opts.BaselinePolicyPath != "" {
			basePol, err := loadPolicy(opts.BaselinePolicyPath)
			if err != nil {
				return res, fmt.Errorf("load baseline policy: %w", err)
			}
			if violations := checkPolicyMonotonicLock(basePol, p); len(violations) > 0 {
				return res, fmt.Errorf("baseline policy monotonic lock violated: %s", strings.Join(violations, "; "))
			}
		}
		canonPolicyPath, err = canonicalPath(opts.PolicyPath)
		if err != nil {
			return res, fmt.Errorf("resolve policy path %s: %w", opts.PolicyPath, err)
		}
		policyInfo, err = os.Stat(canonPolicyPath)
		if err != nil {
			return res, fmt.Errorf("stat policy %s: %w", opts.PolicyPath, err)
		}
		pol = p
	}

	lockIn, pubIn, err := loadProofLockInputs(opts, pol)
	if err != nil {
		return res, err
	}

	wantReplaySHA := opts.ReplaySHA256
	if pol != nil && pol.BinarySHA256 != "" {
		if opts.ReplayBin == "" {
			return res, fmt.Errorf("policy pins binary_sha256 (%s); --replay-bin is required", pol.BinarySHA256)
		}
		if wantReplaySHA != "" && wantReplaySHA != pol.BinarySHA256 {
			return res, fmt.Errorf("--replay-sha256 (%s) does not match policy.binary_sha256 (%s)", wantReplaySHA, pol.BinarySHA256)
		}
		wantReplaySHA = pol.BinarySHA256
	}
	if opts.ReplayBin != "" && pol != nil && pol.HasDeterministic && !pol.Deterministic {
		return res, fmt.Errorf("policy marks program as non-deterministic (impure extern); refusing --replay-bin")
	}

	// Load prior plan (if --rebase-after) and all plans to apply.
	var priorLoaded *loadedPlan
	if isPostApplyMode {
		lp, err := loadAndDecodePlanFile(opts.RebaseAfter)
		if err != nil {
			return res, fmt.Errorf("load --rebase-after %s: %w", opts.RebaseAfter, err)
		}
		priorLoaded = lp
	}
	plans := make([]*loadedPlan, 0, len(planPaths))
	for _, pp := range planPaths {
		lp, err := loadAndDecodePlanFile(pp)
		if err != nil {
			return res, err
		}
		plans = append(plans, lp)
	}

	// Subsequent plans MUST explicitly carry the Plan v2 "reads" field (fail closed on legacy plans).
	subStartIdx := 1
	if isPostApplyMode {
		subStartIdx = 0
	}
	for i := subStartIdx; i < len(plans); i++ {
		if !plans[i].doc.HasReads {
			return res, fmt.Errorf("plan %s cannot be rebased: missing required Plan v2 \"reads\" field (fail-closed to prevent undetected read-set interference)", plans[i].path)
		}
	}

	// Validate each plan's metadata & policy permissions before opening any target file.
	mergedSpecs := make(map[string]planFile) // schema -> S0 ancestor spec
	mergedRules := make(map[string]schemaRule)
	registerBaseSchema := func(label string, pf planFile, rule schemaRule) error {
		if prev, exists := mergedSpecs[pf.Schema]; exists {
			if prev.File != pf.File {
				return fmt.Errorf("%s: schema %q file mismatch across plans (%q vs %q)", label, pf.Schema, pf.File, prev.File)
			}
			if prev.SHA256 != pf.SHA256 {
				return fmt.Errorf("%s: schema %q base sha256 mismatch across plans (expected common ancestor %s, got %s)", label, pf.Schema, prev.SHA256, pf.SHA256)
			}
			if reason := diffSchemaRule(rule, mergedRules[pf.Schema]); reason != "" {
				return fmt.Errorf("%s: schema %q rule mismatch across plans: %s", label, pf.Schema, reason)
			}
			return nil
		}
		mergedSpecs[pf.Schema] = pf
		mergedRules[pf.Schema] = rule
		return nil
	}

	var priorFilesBySchema map[string]planFile
	var priorBaseBySchema map[string]planFile
	if isPostApplyMode {
		var err error
		priorFilesBySchema, err = validatePlanMetadataAgainstPolicy("prior "+priorLoaded.path, priorLoaded.doc, pol, false)
		if err != nil {
			return res, err
		}
		if err := verifyPlanProofBinding("prior "+priorLoaded.path, priorLoaded.doc, pol, lockIn, pubIn); err != nil {
			return res, err
		}
		if priorLoaded.doc.HasBaseFiles {
			priorBaseBySchema = make(map[string]planFile, len(priorLoaded.doc.BaseFiles))
			for _, bf := range priorLoaded.doc.BaseFiles {
				if !isSHA256Hex(bf.SHA256) {
					return res, fmt.Errorf("prior %s: base_files schema %q has invalid sha256 %q", priorLoaded.path, bf.Schema, bf.SHA256)
				}
				if err := validateCanonicalPlanPath(bf.File); err != nil {
					return res, fmt.Errorf("prior %s: base_files schema %q: %w", priorLoaded.path, bf.Schema, err)
				}
				if pf, ok := priorFilesBySchema[bf.Schema]; !ok {
					return res, fmt.Errorf("prior %s: base_files schema %q missing from files section", priorLoaded.path, bf.Schema)
				} else if pf.File != bf.File {
					return res, fmt.Errorf("prior %s: base_files schema %q file mismatch (%q vs %q)", priorLoaded.path, bf.Schema, bf.File, pf.File)
				}
				priorBaseBySchema[bf.Schema] = bf
				if err := registerBaseSchema("prior "+priorLoaded.path, bf, priorLoaded.doc.Schemas[bf.Schema]); err != nil {
					return res, err
				}
			}
			if len(priorBaseBySchema) != len(priorFilesBySchema) {
				return res, fmt.Errorf("prior %s: base_files must cover every schema in files (%d vs %d)", priorLoaded.path, len(priorBaseBySchema), len(priorFilesBySchema))
			}
		} else {
			for sname, pf := range priorFilesBySchema {
				if err := registerBaseSchema("prior "+priorLoaded.path, pf, priorLoaded.doc.Schemas[sname]); err != nil {
					return res, err
				}
			}
		}
	}

	for idx, lp := range plans {
		label := fmt.Sprintf("plan[%d](%s)", idx, lp.path)
		filesMap, err := validatePlanMetadataAgainstPolicy(label, lp.doc, pol, false)
		if err != nil {
			return res, err
		}
		if err := verifyPlanProofBinding(label, lp.doc, pol, lockIn, pubIn); err != nil {
			return res, err
		}
		for sname, pf := range filesMap {
			if err := registerBaseSchema(label, pf, lp.doc.Schemas[sname]); err != nil {
				return res, err
			}
		}
	}

	// Resolve base directory and anchor every target file via os.Root without symlinks.
	absBase, err := filepath.Abs(baseDir)
	if err != nil {
		return res, fmt.Errorf("resolve base dir %s: %w", baseDir, err)
	}
	canonBase, err := canonicalPath(absBase)
	if err != nil {
		return res, fmt.Errorf("canonicalize base dir %s: %w", baseDir, err)
	}
	baseRoot, err := openNoSymlinkDirRoot(canonBase, baseDir)
	if err != nil {
		return res, fmt.Errorf("open base dir %s: %w", baseDir, err)
	}
	defer baseRoot.Close()
	var openRoots []*os.Root
	defer func() {
		for _, r := range openRoots {
			_ = r.Close()
		}
	}()

	schemaNames := make([]string, 0, len(mergedSpecs))
	for name := range mergedSpecs {
		schemaNames = append(schemaNames, name)
	}
	sort.Strings(schemaNames)

	bySchema := make(map[string]*targetFile, len(schemaNames))
	seenCanon := make(map[string]string, len(schemaNames))
	seenInfos := make([]*targetFile, 0, len(schemaNames))
	allCanons := make([]string, 0, len(schemaNames))

	for _, name := range schemaNames {
		pf := mergedSpecs[name]
		rule := mergedRules[name]
		cleanFile := filepath.FromSlash(pf.File)
		full := cleanFile
		if !filepath.IsAbs(full) {
			relCheck := filepath.ToSlash(cleanFile)
			if relCheck == ".." || strings.HasPrefix(relCheck, "../") {
				return res, fmt.Errorf("schema %q path %q escapes base directory", pf.Schema, pf.File)
			}
			full = filepath.Join(canonBase, cleanFile)
		}
		parentRoot, baseName, err := openNoSymlinkTargetInRoot(baseRoot, canonBase, full, pf.File)
		if err != nil {
			return res, fmt.Errorf("schema %q: %w", pf.Schema, err)
		}
		openRoots = append(openRoots, parentRoot)
		canon, err := canonicalPath(full)
		if err != nil {
			return res, fmt.Errorf("resolve %s: %w", full, err)
		}
		relCanon, relErr := filepath.Rel(canonBase, canon)
		if relErr != nil || relCanon == ".." || strings.HasPrefix(relCanon, ".."+string(filepath.Separator)) || filepath.IsAbs(relCanon) {
			return res, fmt.Errorf("schema %q path %q escapes base directory %s", pf.Schema, pf.File, baseDir)
		}
		linfo, lerr := parentRoot.Lstat(baseName)
		if lerr != nil {
			return res, fmt.Errorf("schema %q: stat %s: %w", pf.Schema, pf.File, lerr)
		}
		canonKey := canonMapKey(canon)
		if prev, dup := seenCanon[canonKey]; dup {
			return res, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev, pf.Schema, canon)
		}
		for _, prev := range seenInfos {
			if prev.info != nil && os.SameFile(prev.info, linfo) {
				return res, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev.spec.Schema, pf.Schema, canon)
			}
		}
		seenCanon[canonKey] = pf.Schema
		tf := &targetFile{
			spec:       pf,
			rule:       rule,
			format:     rt.DetectFormat(pf.File),
			fullPath:   full,
			canonPath:  canon,
			parentRoot: parentRoot,
			baseName:   baseName,
			info:       linfo,
		}
		seenInfos = append(seenInfos, tf)
		bySchema[name] = tf
		allCanons = append(allCanons, canon)
	}

	// Prepare optional rollback output destination before locking/mutating.
	var rollbackTarget *preparedOutput
	if opts.RollbackOut != "" {
		po, err := prepareOutputTarget(opts.RollbackOut)
		if err != nil {
			return res, fmt.Errorf("prepare rollback output %s: %w", opts.RollbackOut, err)
		}
		defer po.root.Close()
		rollbackTarget = po
	}

	buildCollisionEntries := func(refreshOutputs bool) ([]pathCollisionEntry, error) {
		entries := make([]pathCollisionEntry, 0, len(schemaNames)+len(plans)+4)
		if priorLoaded != nil {
			entries = append(entries, pathCollisionEntry{label: "prior plan", canonPath: priorLoaded.canonPath, info: priorLoaded.info})
		}
		for idx, lp := range plans {
			entries = append(entries, pathCollisionEntry{label: fmt.Sprintf("plan[%d]", idx), canonPath: lp.canonPath, info: lp.info})
		}
		if canonPolicyPath != "" {
			entries = append(entries, pathCollisionEntry{label: "policy", canonPath: canonPolicyPath, info: policyInfo})
		}
		if lockIn != nil {
			entries = append(entries, pathCollisionEntry{label: "proof lock", canonPath: lockIn.canonPath, info: lockIn.info})
		}
		if pubIn != nil {
			entries = append(entries, pathCollisionEntry{label: "proof lock public key", canonPath: pubIn.canonPath, info: pubIn.info})
		}
		for _, name := range schemaNames {
			tf := bySchema[name]
			info := tf.info
			if info == nil && tf.parentRoot != nil {
				if fi, serr := tf.parentRoot.Lstat(tf.baseName); serr == nil {
					info = fi
				}
			}
			entries = append(entries, pathCollisionEntry{label: "schema " + name, schemaName: name, isSchema: true, canonPath: tf.canonPath, info: info})
		}
		if rollbackTarget != nil {
			if refreshOutputs {
				fi, serr := rejectLeafSymlink(rollbackTarget.root, rollbackTarget.baseName, rollbackTarget.display, false)
				if serr != nil {
					return nil, fmt.Errorf("prepare rollback output %s: %w", opts.RollbackOut, serr)
				}
				rollbackTarget.info = fi
			}
			entries = append(entries, pathCollisionEntry{label: "rollback output", canonPath: rollbackTarget.canonPath, info: rollbackTarget.info})
		}
		return entries, nil
	}
	preEntries, err := buildCollisionEntries(false)
	if err != nil {
		return res, err
	}
	if err := checkOutputAndInputCollisionsForOS(preEntries, runtime.GOOS); err != nil {
		return res, err
	}

	// Acquire cross-process advisory file locks over the union of all target files.
	if len(allCanons) > 0 {
		var flocks *rt.FileLockSet
		var lerr error
		if checkOnly {
			flocks, lerr = rt.AcquireFileLocksReadOnly(allCanons, rt.DefaultLockTimeout)
		} else {
			var fbDir string
			fbDir, lerr = prepareUserFallbackLockDir(os.TempDir())
			if lerr == nil {
				flocks, lerr = rt.AcquireFileLocksWithFallbackDir(allCanons, fbDir, rt.DefaultLockTimeout)
			}
		}
		if lerr != nil {
			return res, fmt.Errorf("acquire advisory file locks: %w", lerr)
		}
		defer flocks.Release()
	}

	// Pre-validate policy invariants and ensure all referenced schemas exist.
	invSchemas := make(map[string]bool)
	invOldRefs := make(map[string]bool)
	invNewRefs := make(map[string]bool)
	if pol != nil && len(pol.Invariants) > 0 {
		for _, inv := range pol.Invariants {
			oldKs, newKs, ierr := rt.ExtractTwoStateRefs(inv.Expr)
			if ierr != nil {
				return res, fmt.Errorf("policy invariant %q invalid: %w", inv.Name, ierr)
			}
			for _, sname := range inv.Schemas {
				invSchemas[sname] = true
			}
			for _, rk := range oldKs {
				invOldRefs[rk] = true
				if sname, _, ok := strings.Cut(rk, "."); ok && sname != "" {
					invSchemas[sname] = true
				}
			}
			for _, rk := range newKs {
				invNewRefs[rk] = true
				if sname, _, ok := strings.Cut(rk, "."); ok && sname != "" {
					invSchemas[sname] = true
				}
			}
		}
		for sname := range invSchemas {
			if _, ok := bySchema[sname]; !ok {
				return res, fmt.Errorf("policy invariants reference schema %q missing from plan files snapshot", sname)
			}
		}
	}

	// Load current disk bytes under lock and strictly parse every target file.
	loadedFiles := make([]*targetFile, 0, len(schemaNames))
	diskSHAs := make(map[string]string, len(schemaNames))
	for _, name := range schemaNames {
		tf := bySchema[name]
		diskRaw, info, rerr := readFileNoSymlink(tf.parentRoot, tf.baseName, tf.fullPath)
		if rerr != nil {
			return res, rerr
		}
		for _, prev := range loadedFiles {
			if prev.info != nil && os.SameFile(prev.info, info) {
				return res, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev.spec.Schema, tf.spec.Schema, tf.canonPath)
			}
		}
		tf.info = info
		tf.origRaw = diskRaw
		tf.perm = info.Mode().Perm()
		loadedFiles = append(loadedFiles, tf)
		sum := sha256.Sum256(diskRaw)
		diskSHAs[name] = hex.EncodeToString(sum[:])

		tree, vdoc, perr := parseTargetFormatDoc(tf.format, diskRaw, tf.spec.File)
		if perr != nil {
			return res, perr
		}
		tf.tree = tree
		tf.doc = vdoc
	}

	// Re-check path collisions under advisory locks before any mutation.
	lockedEntries, err := buildCollisionEntries(true)
	if err != nil {
		return res, err
	}
	if err := checkOutputAndInputCollisionsForOS(lockedEntries, runtime.GOOS); err != nil {
		return res, err
	}

	// Establish ancestor S0 snapshot (baseBySchema), stagedS0Raw (for --replay-bin),
	// prior write-set W1, and prior rollback ops (S1 -> S0).
	baseBySchema := make(map[string]*targetFile, len(schemaNames))
	stagedS0Files := make(map[string][]byte, len(schemaNames))
	var priorWrites []rt.KeyRef
	var priorRollbackOps []rt.PlanOp
	var hasExactS0Bytes bool

	if !isPostApplyMode {
		// Mode A (--rebase): disk MUST match S0 ancestor SHA-256 on every file.
		for _, name := range schemaNames {
			tf := bySchema[name]
			if diskSHAs[name] != tf.spec.SHA256 {
				return res, fmt.Errorf("conflict on %s: expected base sha256 %s, got %s", tf.spec.File, tf.spec.SHA256, diskSHAs[name])
			}
			bt, bd, perr := parseTargetFormatDoc(tf.format, tf.origRaw, tf.spec.File)
			if perr != nil {
				return res, perr
			}
			baseBySchema[name] = &targetFile{spec: tf.spec, rule: tf.rule, format: tf.format, tree: bt, doc: bd}
			stagedS0Files[tf.spec.File] = tf.origRaw
		}
		hasExactS0Bytes = true
	} else {
		// Mode B (--rebase-after): disk is at S1 after prior plan was applied.
		priorWrites = extractPlanWriteRefs(priorLoaded.doc)
		priorTouchedSchemas := make(map[string]bool)
		for _, op := range priorLoaded.doc.Plan {
			priorTouchedSchemas[op.Schema] = true
		}

		// Clone current disk S1 into baseBySchema so we can reconstruct S0 in memory.
		for _, name := range schemaNames {
			tf := bySchema[name]
			bt, bd, perr := parseTargetFormatDoc(tf.format, tf.origRaw, tf.spec.File)
			if perr != nil {
				return res, perr
			}
			baseBySchema[name] = &targetFile{spec: tf.spec, rule: tf.rule, format: tf.format, tree: bt, doc: bd}
		}

		if priorLoaded.doc.HasBaseFiles {
			// Rollback plan passed to --rebase-after:
			// 1. Every file in rollback1.files must match current disk SHA-256 (H1) byte-for-byte.
			// 2. Any extra schema only in plan2 must still match its base SHA-256 (H0) on disk.
			for _, name := range schemaNames {
				tf := bySchema[name]
				if pf, inPrior := priorFilesBySchema[name]; inPrior {
					if diskSHAs[name] != pf.SHA256 {
						return res, fmt.Errorf("external modification conflict on %s: expected post-prior sha256 %s from %s, got %s", tf.spec.File, pf.SHA256, opts.RebaseAfter, diskSHAs[name])
					}
				} else if diskSHAs[name] != tf.spec.SHA256 {
					return res, fmt.Errorf("conflict on %s: expected base sha256 %s, got %s", tf.spec.File, tf.spec.SHA256, diskSHAs[name])
				}
			}
			priorRollbackOps = toRuntimePlanOps(priorLoaded.doc.Plan)
			if err := applyRawOpsInMemory("reconstruct S0 from "+opts.RebaseAfter, priorRollbackOps, baseBySchema); err != nil {
				return res, fmt.Errorf("failed to reconstruct S0 ancestor from %s: %w", opts.RebaseAfter, err)
			}
			allS0Match := true
			for _, name := range schemaNames {
				btf := baseBySchema[name]
				var rawS0 []byte
				if priorTouchedSchemas[name] {
					rawS0 = encodeTargetFileBytes(btf)
				} else {
					rawS0 = bySchema[name].origRaw
				}
				sum := sha256.Sum256(rawS0)
				if hex.EncodeToString(sum[:]) == btf.spec.SHA256 {
					stagedS0Files[btf.spec.File] = rawS0
				} else {
					allS0Match = false
				}
			}
			hasExactS0Bytes = allS0Match
		} else {
			// Forward plan1.json passed directly to --rebase-after:
			// Verify untouched files match H0, verify prior plan's ops exist on disk,
			// invert prior plan onto a memory copy of S1, and strictly require reconstructed S0 SHA-256 == H0.
			for _, name := range schemaNames {
				tf := bySchema[name]
				if !priorTouchedSchemas[name] && diskSHAs[name] != tf.spec.SHA256 {
					return res, fmt.Errorf("conflict on untouched file %s: expected base sha256 %s, got %s", tf.spec.File, tf.spec.SHA256, diskSHAs[name])
				}
			}
			if err := verifyForwardPriorAppliedOnDisk(priorLoaded.doc, bySchema); err != nil {
				return res, fmt.Errorf("prior plan %s does not match live disk state: %w", opts.RebaseAfter, err)
			}
			inferredInv, err := inferInverseOpsFromForwardPlan(priorLoaded.doc)
			if err != nil {
				return res, err
			}
			if err := applyRawOpsInMemory("reconstruct S0 from forward prior "+opts.RebaseAfter, inferredInv, baseBySchema); err != nil {
				return res, fmt.Errorf("failed to invert prior plan %s on live disk: %w", opts.RebaseAfter, err)
			}
			for _, name := range schemaNames {
				btf := baseBySchema[name]
				var rawS0 []byte
				if priorTouchedSchemas[name] {
					rawS0 = encodeTargetFileBytes(btf)
				} else {
					rawS0 = bySchema[name].origRaw
				}
				sum := sha256.Sum256(rawS0)
				gotSHA := hex.EncodeToString(sum[:])
				if gotSHA != btf.spec.SHA256 {
					return res, fmt.Errorf("external modification or format mismatch on %s: inverting prior plan %s yielded sha256 %s, expected common ancestor %s (use --rollback-out file with --rebase-after or batch --rebase to prove unmanaged bytes)", btf.spec.File, opts.RebaseAfter, gotSHA, btf.spec.SHA256)
				}
				stagedS0Files[btf.spec.File] = rawS0
			}
			priorRollbackOps = inferredInv
			hasExactS0Bytes = true
		}
	}

	// Optional deterministic replay verification for each plan against the S0 snapshot.
	if opts.ReplayBin != "" {
		if !hasExactS0Bytes {
			return res, fmt.Errorf("replay verification with --rebase-after requires exact byte-level S0 reconstruction (reconstructed bytes differed from ancestor sha256; use batch --rebase for --replay-bin)")
		}
		if err := verifyReplayPlansParallel(opts.ReplayBin, canonBase, wantReplaySHA, plans, stagedS0Files); err != nil {
			return res, err
		}
		res.Replayed = true
	}

	// Capture S0 invariant environment once for composite (S0 -> Sk) two-state checks.
	baseInvEnv := make(map[string][]byte, len(invOldRefs))
	if len(invOldRefs) > 0 {
		if err := captureInvariantEnv(invOldRefs, baseBySchema, baseInvEnv); err != nil {
			return res, fmt.Errorf("capture ancestor S0 invariant snapshot: %w", err)
		}
	}

	fileBySchema := make(map[string]string, len(schemaNames))
	for _, name := range schemaNames {
		fileBySchema[name] = bySchema[name].spec.File
	}

	// Execute plans sequentially on live in-memory bidirectional lenses.
	disjointIdx := rt.NewPlanDisjointIndex(priorWrites)
	var allInverseForward []rt.PlanOp
	totalOps := 0
	for idx, lp := range plans {
		label := fmt.Sprintf("plan[%d](%s)", idx, lp.path)
		isSubsequent := isPostApplyMode || idx > 0

		if isSubsequent {
			// Gate 1: Strict key-granularity disjointness between accumulated priorWrites and (Rk union Wk).
			subReads, rerr := extractPlanReadRefs(lp.doc, fileBySchema)
			if rerr != nil {
				return res, fmt.Errorf("%s: %w", label, rerr)
			}
			subWrites := extractPlanWriteRefs(lp.doc)
			if conflicts := disjointIdx.Check(subReads, subWrites); len(conflicts) > 0 {
				msgs := make([]string, len(conflicts))
				for ci, c := range conflicts {
					msgs[ci] = c.String()
				}
				return res, fmt.Errorf("rebase conflict on %s: %s", label, strings.Join(msgs, "; "))
			}
			// Gate 2a: Verify every recorded external read still matches the latest live snapshot.
			if rerr := verifyPlanReadsAgainstLive(label, lp.doc, bySchema); rerr != nil {
				return res, rerr
			}
		}

		// Capture step pre-apply invariant environment before applying this plan.
		stepPreInvEnv := make(map[string][]byte, len(invOldRefs))
		if len(invOldRefs) > 0 {
			if err := captureInvariantEnv(invOldRefs, bySchema, stepPreInvEnv); err != nil {
				return res, fmt.Errorf("%s: capture step pre-apply invariant snapshot: %w", label, err)
			}
		}

		// Gate 2b: Apply ops onto live bidirectional lenses with step-by-step witness re-verification.
		invForward, wChecked, wUnsup, err := executePlanOpsInMemory(label, lp.doc, pol, bySchema, true)
		res.WitnessesChecked += wChecked
		res.WitnessesUnsupported += wUnsup
		if err != nil {
			return res, err
		}
		allInverseForward = append(allInverseForward, invForward...)
		totalOps += len(lp.doc.Plan)

		// Gate 2c: Validate all touched schemas against their pinned schema rules.
		for _, name := range schemaNames {
			tf := bySchema[name]
			if !tf.touched {
				continue
			}
			if err := validateSchema(tf, tf.rule); err != nil {
				return res, fmt.Errorf("%s: schema validation failed on %s: %w", label, tf.spec.File, err)
			}
		}

		// Gate 3: Dual two-state invariant verification:
		//   (1) Single-step transition: S_{k-1} -> S_k
		//   (2) Composite transition:   S_0 -> S_k (for every rebased step)
		if pol != nil && len(pol.Invariants) > 0 {
			postInvEnv := make(map[string][]byte, len(invNewRefs))
			if len(invNewRefs) > 0 {
				if err := captureInvariantEnv(invNewRefs, bySchema, postInvEnv); err != nil {
					return res, fmt.Errorf("%s: capture post-apply invariant snapshot: %w", label, err)
				}
			}
			nStep, err := evaluatePolicyInvariants(label+" (step)", pol.Invariants, stepPreInvEnv, postInvEnv)
			res.InvariantsChecked += nStep
			if err != nil {
				return res, err
			}
			if isSubsequent {
				nComp, err := evaluatePolicyInvariants(label+" (composite S0->Sn)", pol.Invariants, baseInvEnv, postInvEnv)
				res.InvariantsChecked += nComp
				if err != nil {
					return res, err
				}
			}
		}

		stepWrites := extractPlanWriteRefs(lp.doc)
		priorWrites = append(priorWrites, stepWrites...)
		disjointIdx.AddPriorWrites(stepWrites)
	}

	// Encode all touched files via their bidirectional lenses before writing a single byte.
	encoded := make(map[string][]byte, len(schemaNames))
	var touchedNames []string
	for _, name := range schemaNames {
		tf := bySchema[name]
		if !tf.touched {
			continue
		}
		encoded[name] = encodeTargetFileBytes(tf)
		touchedNames = append(touchedNames, name)
		res.Files = append(res.Files, filepath.Clean(tf.spec.File))
	}

	res.Applied = totalOps
	res.PlansApplied = len(plans)
	res.Rebased = true

	if checkOnly {
		res.OK = true
		return res, nil
	}

	// Re-verify disk SHA-256 digests after replay before writing in case an external writer
	// bypassed advisory file locks while the replay child executed.
	if opts.ReplayBin != "" {
		for _, name := range schemaNames {
			tf := bySchema[name]
			curRaw, _, err := readFileNoSymlink(tf.parentRoot, tf.baseName, tf.fullPath)
			if err != nil {
				res.OK = false
				res.Applied = 0
				return res, err
			}
			sum := sha256.Sum256(curRaw)
			actual := hex.EncodeToString(sum[:])
			if actual != diskSHAs[name] {
				res.OK = false
				res.Applied = 0
				return res, fmt.Errorf("conflict on %s after replay: expected sha256 %s, got %s", tf.spec.File, diskSHAs[name], actual)
			}
		}
	}

	// Per-file atomic replace with best-effort reverse-order rollback on failure.
	var committed []*targetFile
	for _, name := range touchedNames {
		tf := bySchema[name]
		if err := writeAtomicInRoot(tf.parentRoot, filepath.Dir(tf.canonPath), tf.baseName, tf.fullPath, encoded[name], tf.perm); err != nil {
			res.OK = false
			res.Applied = 0
			var rbErrs []string
			for i := len(committed) - 1; i >= 0; i-- {
				prev := committed[i]
				if rerr := writeAtomicInRoot(prev.parentRoot, filepath.Dir(prev.canonPath), prev.baseName, prev.fullPath, prev.origRaw, prev.perm); rerr != nil {
					rbErrs = append(rbErrs, fmt.Sprintf("%s: %v", prev.spec.File, rerr))
				}
			}
			if len(rbErrs) > 0 {
				return res, fmt.Errorf("atomic write %s: %w (rollback failures: %s)", tf.spec.File, err, strings.Join(rbErrs, "; "))
			}
			return res, fmt.Errorf("atomic write %s: %w (rolled back %d file(s))", tf.spec.File, err, len(committed))
		}
		committed = append(committed, tf)
	}

	// Emit unified rollback plan (Sn -> S0) when --rollback-out is requested.
	if rollbackTarget != nil {
		postFiles := make([]rt.PlanFileSpec, 0, len(schemaNames))
		baseFiles := make([]rt.PlanFileSpec, 0, len(schemaNames))
		postSchemas := make(map[string]rt.SchemaRule, len(schemaNames))
		for _, name := range schemaNames {
			tf := bySchema[name]
			postSHA := diskSHAs[name]
			if rawBytes, ok := encoded[name]; ok {
				sum := sha256.Sum256(rawBytes)
				postSHA = hex.EncodeToString(sum[:])
			}
			postFiles = append(postFiles, rt.PlanFileSpec{
				Schema: tf.spec.Schema,
				File:   tf.spec.File,
				SHA256: postSHA,
			})
			baseFiles = append(baseFiles, rt.PlanFileSpec{
				Schema: tf.spec.Schema,
				File:   tf.spec.File,
				SHA256: tf.spec.SHA256,
			})
			postSchemas[name] = toRuntimeSchemaRule(tf.rule)
		}
		revOps := make([]rt.PlanOp, 0, len(allInverseForward)+len(priorRollbackOps))
		for i := len(allInverseForward) - 1; i >= 0; i-- {
			revOps = append(revOps, allInverseForward[i])
		}
		revOps = append(revOps, priorRollbackOps...)

		rbManifestSHA := commonManifestSHA(priorLoaded, plans)
		rbProofMeta := commonProofMeta(priorLoaded, plans)
		if err := writeRollbackPlanWithBaseAndProofInRoot(rollbackTarget, rbManifestSHA, postFiles, baseFiles, postSchemas, revOps, rbProofMeta); err != nil {
			res.OK = false
			return res, fmt.Errorf("applied target files, but failed writing unified rollback plan %s: %w", opts.RollbackOut, err)
		}
		res.RollbackFile = opts.RollbackOut
	}
	populateProofResultFields(&res, commonProofMeta(priorLoaded, plans), pubIn)

	res.OK = true
	return res, nil
}

func commonProofMeta(prior *loadedPlan, plans []*loadedPlan) *rt.PlanProofMeta {
	var want *rt.PlanProofMeta
	same := func(a, b *rt.PlanProofMeta) bool {
		return a.Verifier == b.Verifier &&
			a.Logic == b.Logic &&
			a.ProofLockSHA256 == b.ProofLockSHA256 &&
			a.LeanToolchain == b.LeanToolchain &&
			a.VerifiedVCs == b.VerifiedVCs &&
			a.KernelChecked == b.KernelChecked &&
			a.Signed == b.Signed &&
			a.KeyID == b.KeyID &&
			sortedStringsEqual(a.Axioms, b.Axioms)
	}
	check := func(pm *rt.PlanProofMeta) bool {
		if pm == nil {
			return false
		}
		if want == nil {
			cp := *pm
			if len(pm.Axioms) > 0 {
				cp.Axioms = append([]string(nil), pm.Axioms...)
			}
			want = &cp
			return true
		}
		return same(want, pm)
	}
	if prior != nil && !check(prior.doc.ProofMeta) {
		return nil
	}
	for _, lp := range plans {
		if !check(lp.doc.ProofMeta) {
			return nil
		}
	}
	return want
}

func commonManifestSHA(prior *loadedPlan, plans []*loadedPlan) string {
	var want string
	check := func(s string) bool {
		if s == "" {
			return true
		}
		if want == "" {
			want = s
			return true
		}
		return want == s
	}
	if prior != nil && !check(prior.doc.ManifestSHA256) {
		return ""
	}
	for _, lp := range plans {
		if !check(lp.doc.ManifestSHA256) {
			return ""
		}
	}
	return want
}
