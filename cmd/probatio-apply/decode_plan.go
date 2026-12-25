package main

import (
	"fmt"
	"math"
	"probatio-ire/runtime/rt"
)

func decodePlan(root *rt.JsonNode) (*planDocument, error) {
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("root must be an object")
	}
	doc := &planDocument{Schemas: map[string]schemaRule{}}
	var hasDry, hasCount, hasFiles, hasSchemas, hasPlan bool
	for _, f := range root.Fields {
		var err error
		switch f.Key {
		case "dry_run":
			doc.DryRun, err = expectBool(f.Node, "dry_run")
			hasDry = true
		case "count":
			v, e := expectInt(f.Node, "count")
			err = e
			doc.Count = int(v)
			hasCount = true
		case "manifest_sha256":
			s, e := expectString(f.Node, "manifest_sha256")
			if e == nil && !isSHA256Hex(s) {
				e = fmt.Errorf("manifest_sha256 must be 64 lowercase hex chars")
			}
			err = e
			doc.ManifestSHA256 = s
		case "args":
			doc.Args, err = decodeStrings(f.Node, "args")
			doc.HasArgs = true
		case "files":
			doc.Files, err = decodePlanFilesWithContext(f.Node, "files")
			hasFiles = true
		case "base_files":
			doc.BaseFiles, err = decodePlanFilesWithContext(f.Node, "base_files")
			doc.HasBaseFiles = true
		case "schemas":
			doc.Schemas, err = decodeSchemaRules(f.Node)
			hasSchemas = true
		case "reads":
			doc.Reads, err = decodePlanReads(f.Node)
			doc.HasReads = true
		case "plan":
			doc.Plan, err = decodePlanOps(f.Node)
			hasPlan = true
		case "witnesses":
			doc.Witnesses, err = decodePlanWitnesses(f.Node)
		case "proof_meta":
			doc.ProofMeta, err = decodePlanProofMeta(f.Node)
		default:
			return nil, fmt.Errorf("unknown top-level plan field %q", f.Key)
		}
		if err != nil {
			return nil, err
		}
	}
	if !hasDry || !doc.DryRun {
		return nil, fmt.Errorf("plan field \"dry_run\" must be true")
	}
	if !hasCount || !hasFiles || !hasSchemas || !hasPlan {
		return nil, fmt.Errorf("plan missing required field (need dry_run, count, files, schemas, plan)")
	}
	if doc.Count != len(doc.Plan) {
		return nil, fmt.Errorf("plan count mismatch: count=%d len(plan)=%d", doc.Count, len(doc.Plan))
	}
	return doc, nil
}

func decodePlanFiles(n *rt.JsonNode) ([]planFile, error) {
	return decodePlanFilesWithContext(n, "files")
}

func decodePlanFilesWithContext(n *rt.JsonNode, fieldName string) ([]planFile, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", fieldName)
	}
	out := make([]planFile, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("%s[%d]", fieldName, i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var pf planFile
		var hs, hf, hsha bool
		for _, f := range el.Fields {
			var err error
			switch f.Key {
			case "schema":
				pf.Schema, err = expectString(f.Node, ctx+".schema")
				hs = true
			case "file":
				pf.File, err = expectString(f.Node, ctx+".file")
				hf = true
			case "sha256":
				pf.SHA256, err = expectString(f.Node, ctx+".sha256")
				hsha = true
			default:
				return nil, fmt.Errorf("unknown field %s.%s", ctx, f.Key)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hs || !hf || !hsha || pf.Schema == "" || pf.File == "" {
			return nil, fmt.Errorf("%s requires non-empty schema, file, and sha256", ctx)
		}
		out = append(out, pf)
	}
	return out, nil
}

func decodePlanReads(n *rt.JsonNode) ([]rt.PlanRead, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("reads must be an array")
	}
	seen := make(map[string]bool, len(n.Elems))
	out := make([]rt.PlanRead, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("reads[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var pr rt.PlanRead
		var hs, hf, hk, hv bool
		for _, f := range el.Fields {
			var err error
			k := ctx + "." + f.Key
			switch f.Key {
			case "schema":
				pr.Schema, err = expectString(f.Node, k)
				hs = true
			case "file":
				pr.File, err = expectString(f.Node, k)
				hf = true
			case "key":
				pr.Key, err = expectString(f.Node, k)
				hk = true
			case "value":
				pr.Value, err = expectString(f.Node, k)
				hv = true
			case "missing":
				pr.Missing, err = expectBool(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hs || !hf || !hk || pr.Schema == "" || pr.File == "" || pr.Key == "" {
			return nil, fmt.Errorf("%s requires non-empty schema, file, and key", ctx)
		}
		if err := validateCanonicalPlanPath(pr.File); err != nil {
			return nil, fmt.Errorf("%s: %w", ctx, err)
		}
		if _, err := rt.ValidateDotPath(pr.Key); err != nil {
			return nil, fmt.Errorf("%s: invalid key %q: %w", ctx, pr.Key, err)
		}
		if pr.Missing {
			if hv && pr.Value != "" {
				return nil, fmt.Errorf("%s: missing read must not specify value", ctx)
			}
		} else {
			if !hv || pr.Value == "" {
				return nil, fmt.Errorf("%s: non-missing read requires non-empty JSON value", ctx)
			}
			if _, err := rt.ParseStrictJSON([]byte(pr.Value)); err != nil {
				return nil, fmt.Errorf("%s: invalid strict JSON value %q: %w", ctx, pr.Value, err)
			}
		}
		sig := pr.Schema + "\x00" + pr.Key
		if seen[sig] {
			return nil, fmt.Errorf("%s: duplicate read entry for %s.%s", ctx, pr.Schema, pr.Key)
		}
		seen[sig] = true
		out = append(out, pr)
	}
	return out, nil
}

func decodeSchemaRules(n *rt.JsonNode) (map[string]schemaRule, error) {
	if n.Kind != rt.JSONObject {
		return nil, fmt.Errorf("schemas must be an object")
	}
	out := make(map[string]schemaRule, len(n.Fields))
	for _, sf := range n.Fields {
		ctx := "schemas." + sf.Key
		if sf.Node.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var sr schemaRule
		var hasFile, hasFields bool
		for _, f := range sf.Node.Fields {
			var err error
			switch f.Key {
			case "file":
				sr.File, err = expectString(f.Node, ctx+".file")
				hasFile = true
			case "fields":
				sr.Fields, err = decodeFieldRules(f.Node, ctx+".fields")
				hasFields = true
			default:
				return nil, fmt.Errorf("unknown field %s.%s", ctx, f.Key)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasFile || !hasFields {
			return nil, fmt.Errorf("%s requires file and fields", ctx)
		}
		out[sf.Key] = sr
	}
	return out, nil
}

func decodeFieldRules(n *rt.JsonNode, ctx string) ([]fieldRule, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]fieldRule, 0, len(n.Elems))
	for i, el := range n.Elems {
		fc := fmt.Sprintf("%s[%d]", ctx, i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", fc)
		}
		var fr fieldRule
		var hasPath, hasBase bool
		for _, f := range el.Fields {
			var err error
			k := fc + "." + f.Key
			switch f.Key {
			case "path":
				fr.Path, err = expectString(f.Node, k)
				hasPath = true
			case "base":
				fr.Base, err = expectString(f.Node, k)
				hasBase = true
			case "optional":
				fr.Optional, err = expectBool(f.Node, k)
			case "is_union":
				fr.IsUnion, err = expectBool(f.Node, k)
			case "string_literals":
				fr.StringLiterals, err = decodeStrings(f.Node, k)
			case "int_literals":
				fr.IntLiterals, err = decodeInts(f.Node, k)
			case "float_literals":
				fr.FloatLiterals, err = decodeFloats(f.Node, k)
			case "bool_literals":
				fr.BoolLiterals, err = decodeBools(f.Node, k)
			case "constraints":
				fr.Constraints, err = decodeConstraints(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasPath || !hasBase {
			return nil, fmt.Errorf("%s requires path and base", fc)
		}
		out = append(out, fr)
	}
	return out, nil
}

func decodeConstraints(n *rt.JsonNode, ctx string) ([]constraintRule, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]constraintRule, 0, len(n.Elems))
	for i, el := range n.Elems {
		cc := fmt.Sprintf("%s[%d]", ctx, i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", cc)
		}
		var cr constraintRule
		var hasKind bool
		for _, f := range el.Fields {
			k := cc + "." + f.Key
			var err error
			switch f.Key {
			case "kind":
				cr.Kind, err = expectString(f.Node, k)
				hasKind = true
			case "min_int":
				v, e := expectInt(f.Node, k)
				err = e
				cr.MinInt = &v
			case "max_int":
				v, e := expectInt(f.Node, k)
				err = e
				cr.MaxInt = &v
			case "min_flt":
				v, e := expectFloat(f.Node, k)
				err = e
				cr.MinFlt = &v
			case "max_flt":
				v, e := expectFloat(f.Node, k)
				err = e
				cr.MaxFlt = &v
			case "is_float":
				cr.IsFloat, err = expectBool(f.Node, k)
			case "arg":
				cr.Arg, err = expectString(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasKind {
			return nil, fmt.Errorf("%s requires kind", cc)
		}
		out = append(out, cr)
	}
	return out, nil
}

func decodePlanOps(n *rt.JsonNode) ([]planOp, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("plan must be an array")
	}
	out := make([]planOp, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("plan[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var op planOp
		var hs, hf, hop, hk bool
		for _, f := range el.Fields {
			k := ctx + "." + f.Key
			var err error
			switch f.Key {
			case "flow":
				op.Flow, err = expectString(f.Node, k)
			case "schema":
				op.Schema, err = expectString(f.Node, k)
				hs = true
			case "file":
				op.File, err = expectString(f.Node, k)
				hf = true
			case "op":
				op.Op, err = expectString(f.Node, k)
				hop = true
			case "key":
				op.Key, err = expectString(f.Node, k)
				hk = true
			case "dynamic":
				op.Dynamic, err = expectBool(f.Node, k)
			case "allow":
				op.Allow, err = decodeStrings(f.Node, k)
			case "old":
				op.OldJSON, err = expectString(f.Node, k)
				op.HasOld = true
			case "new":
				op.NewJSON, err = expectString(f.Node, k)
				op.HasNew = true
			case "origin":
				op.Origin, err = expectString(f.Node, k)
			case "witness_refs":
				op.WitnessRefs, err = decodeStrings(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hs || !hf || !hop || !hk {
			return nil, fmt.Errorf("%s requires schema, file, op, and key", ctx)
		}
		switch op.Op {
		case "set":
			if !op.HasNew || op.NewJSON == "" {
				return nil, fmt.Errorf("%s: set operation requires non-empty \"new\" JSON payload", ctx)
			}
		case "delete":
			if op.HasNew {
				return nil, fmt.Errorf("%s: delete operation must not carry \"new\"", ctx)
			}
		default:
			return nil, fmt.Errorf("%s: unsupported op %q (expected set or delete)", ctx, op.Op)
		}
		out = append(out, op)
	}
	return out, nil
}

func decodePlanWitnesses(n *rt.JsonNode) ([]rt.PlanWitness, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("witnesses must be an array")
	}
	seenIDs := make(map[string]bool, len(n.Elems))
	out := make([]rt.PlanWitness, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("witnesses[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var w rt.PlanWitness
		var hasID, hasTag, hasFlow bool
		for _, f := range el.Fields {
			k := ctx + "." + f.Key
			var err error
			switch f.Key {
			case "id":
				w.ID, err = expectString(f.Node, k)
				hasID = true
			case "tag":
				w.Tag, err = expectString(f.Node, k)
				hasTag = true
			case "bound_key":
				w.BoundKey, err = expectString(f.Node, k)
			case "flow":
				w.Flow, err = expectString(f.Node, k)
				hasFlow = true
			case "file_sha256":
				w.FileSHA256, err = decodeStringMap(f.Node, k)
				if err == nil {
					for fk, sha := range w.FileSHA256 {
						if !isSHA256Hex(sha) {
							err = fmt.Errorf("%s.%s must be 64 lowercase hex chars", k, fk)
							break
						}
					}
				}
			case "reads":
				w.Reads, err = decodeStringMap(f.Node, k)
			case "proves":
				w.Proves, err = expectString(f.Node, k)
			case "consumed":
				w.Consumed, err = expectBool(f.Node, k)
			case "scope":
				w.Scope, err = expectString(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasID || !hasTag || !hasFlow || w.ID == "" || w.Tag == "" || w.Flow == "" {
			return nil, fmt.Errorf("%s requires non-empty id, tag, and flow", ctx)
		}
		if seenIDs[w.ID] {
			return nil, fmt.Errorf("duplicate witness id %q", w.ID)
		}
		seenIDs[w.ID] = true
		out = append(out, w)
	}
	return out, nil
}

func decodePlanProofMeta(n *rt.JsonNode) (*rt.PlanProofMeta, error) {
	if n.Kind != rt.JSONObject {
		return nil, fmt.Errorf("proof_meta must be an object")
	}
	pm := &rt.PlanProofMeta{}
	var hasVerifier, hasLogic, hasSHA, hasVCs, hasKernel bool
	for _, f := range n.Fields {
		var err error
		switch f.Key {
		case "verifier":
			pm.Verifier, err = expectString(f.Node, "proof_meta.verifier")
			if err == nil && pm.Verifier == "" {
				err = fmt.Errorf("proof_meta.verifier must be non-empty")
			}
			hasVerifier = true
		case "logic":
			pm.Logic, err = expectString(f.Node, "proof_meta.logic")
			if err == nil && pm.Logic == "" {
				err = fmt.Errorf("proof_meta.logic must be non-empty")
			}
			hasLogic = true
		case "proof_lock_sha256":
			pm.ProofLockSHA256, err = expectString(f.Node, "proof_meta.proof_lock_sha256")
			if err == nil && !isSHA256Hex(pm.ProofLockSHA256) {
				err = fmt.Errorf("proof_meta.proof_lock_sha256 must be 64 lowercase hex chars")
			}
			hasSHA = true
		case "lean_toolchain":
			pm.LeanToolchain, err = expectString(f.Node, "proof_meta.lean_toolchain")
			if err == nil && pm.LeanToolchain == "" {
				err = fmt.Errorf("proof_meta.lean_toolchain must be non-empty when present")
			}
		case "axioms":
			pm.Axioms, err = decodeStrings(f.Node, "proof_meta.axioms")
			if err == nil {
				for _, ax := range pm.Axioms {
					if aerr := rt.ValidateProofAxiomCategory(ax, true); aerr != nil {
						err = fmt.Errorf("proof_meta.axioms: %w", aerr)
						break
					}
				}
			}
		case "verified_vcs":
			v, e := expectInt(f.Node, "proof_meta.verified_vcs")
			if e == nil && (v < 0 || v > int64(math.MaxInt)) {
				e = fmt.Errorf("proof_meta.verified_vcs must be between 0 and %d", math.MaxInt)
			}
			err = e
			pm.VerifiedVCs = int(v)
			hasVCs = true
		case "kernel_checked":
			pm.KernelChecked, err = expectBool(f.Node, "proof_meta.kernel_checked")
			hasKernel = true
		case "signed":
			pm.Signed, err = expectBool(f.Node, "proof_meta.signed")
		case "key_id":
			pm.KeyID, err = expectString(f.Node, "proof_meta.key_id")
			if err == nil && pm.KeyID == "" {
				err = fmt.Errorf("proof_meta.key_id must be non-empty when present")
			}
		default:
			return nil, fmt.Errorf("unknown proof_meta field %q", f.Key)
		}
		if err != nil {
			return nil, err
		}
	}
	if !hasVerifier || !hasLogic || !hasSHA || !hasVCs || !hasKernel {
		return nil, fmt.Errorf("proof_meta missing required field (need verifier, logic, proof_lock_sha256, verified_vcs, kernel_checked)")
	}
	if pm.Verifier == rt.LeanBVSolverName {
		if pm.LeanToolchain == "" {
			return nil, fmt.Errorf("proof_meta.lean_toolchain is required when verifier is %s", rt.LeanBVSolverName)
		}
		if pm.Logic != "QF_BV" {
			return nil, fmt.Errorf("proof_meta.logic must be QF_BV when verifier is %s (got %q)", rt.LeanBVSolverName, pm.Logic)
		}
	}
	return pm, nil
}

func decodeStringMap(n *rt.JsonNode, ctx string) (map[string]string, error) {
	return rt.DecodeStringMap(n, ctx)
}

func decodeStrings(n *rt.JsonNode, ctx string) ([]string, error) {
	return rt.DecodeStrings(n, ctx)
}

func decodeInts(n *rt.JsonNode, ctx string) ([]int64, error) {
	return rt.DecodeInts(n, ctx)
}

func decodeFloats(n *rt.JsonNode, ctx string) ([]float64, error) {
	return rt.DecodeFloats(n, ctx)
}

func decodeBools(n *rt.JsonNode, ctx string) ([]bool, error) {
	return rt.DecodeBools(n, ctx)
}

func expectString(n *rt.JsonNode, ctx string) (string, error) {
	return rt.DecodeString(n, ctx)
}

func expectBool(n *rt.JsonNode, ctx string) (bool, error) {
	return rt.DecodeBool(n, ctx)
}

func expectInt(n *rt.JsonNode, ctx string) (int64, error) {
	return rt.DecodeInt(n, ctx)
}

func expectFloat(n *rt.JsonNode, ctx string) (float64, error) {
	return rt.DecodeFloat(n, ctx)
}

func isSHA256Hex(s string) bool {
	return rt.IsLowerSHA256Hex(s)
}
