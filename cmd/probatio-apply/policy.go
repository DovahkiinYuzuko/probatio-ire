package main

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"path"
	"probatio-ire/runtime/rt"
	"sort"
	"strings"
)

func loadPolicy(path string) (*policyDoc, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read policy %s: %w", path, err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("parse strict policy JSON %s: %w", path, err)
	}
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("policy %s: root must be an object", path)
	}
	pol := &policyDoc{
		AllowedFiles:     map[string]bool{},
		AllowedWrites:    map[string][]string{},
		FlowWrites:       map[string][]string{},
		FlowRequiredTags: map[string][]string{},
		FlowConsumedTags: map[string][]string{},
		Schemas:          map[string]schemaRule{},
	}
	hasPolicyVersion := false
	hasFiles := false
	for _, f := range root.Fields {
		switch f.Key {
		case "policy_version":
			v, err := expectInt(f.Node, "policy.policy_version")
			if err != nil || v != 2 {
				return nil, fmt.Errorf("policy.policy_version must be 2")
			}
			pol.PolicyVersion = int(v)
			hasPolicyVersion = true
		case "allowed_files":
			ss, err := decodeStrings(f.Node, "policy.allowed_files")
			if err != nil {
				return nil, err
			}
			for _, s := range ss {
				pol.AllowedFiles[normRelPath(s)] = true
			}
			hasFiles = true
		case "manifest_sha256":
			s, err := expectString(f.Node, "policy.manifest_sha256")
			if err != nil {
				return nil, err
			}
			if s != "" && !isSHA256Hex(s) {
				return nil, fmt.Errorf("policy.manifest_sha256 must be 64 lowercase hex chars")
			}
			pol.ManifestSHA256 = s
		case "binary_sha256":
			s, err := expectString(f.Node, "policy.binary_sha256")
			if err != nil {
				return nil, err
			}
			if s != "" && !isSHA256Hex(s) {
				return nil, fmt.Errorf("policy.binary_sha256 must be 64 lowercase hex chars")
			}
			pol.BinarySHA256 = s
		case "deterministic":
			b, err := expectBool(f.Node, "policy.deterministic")
			if err != nil {
				return nil, err
			}
			pol.Deterministic = b
			pol.HasDeterministic = true
		case "allowed_extern_packages":
			pkgs, err := decodeStrings(f.Node, "policy.allowed_extern_packages")
			if err != nil {
				return nil, err
			}
			pol.AllowedExternPackages = pkgs
		case "flow_writes":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.flow_writes must be an object")
			}
			pol.HasFlowWrites = true
			for _, wf := range f.Node.Fields {
				keys, err := decodeStrings(wf.Node, "policy.flow_writes."+wf.Key)
				if err != nil {
					return nil, err
				}
				for _, entry := range keys {
					if entry == "" {
						return nil, fmt.Errorf("policy.flow_writes.%s contains empty entry", wf.Key)
					}
					if idx := strings.IndexByte(entry, '.'); idx >= 0 {
						if idx == 0 {
							return nil, fmt.Errorf("policy.flow_writes.%s entry %q missing schema name", wf.Key, entry)
						}
						if _, derr := rt.ValidateDotPath(entry[idx+1:]); derr != nil {
							return nil, fmt.Errorf("policy.flow_writes.%s entry %q invalid: %w", wf.Key, entry, derr)
						}
					}
				}
				pol.FlowWrites[wf.Key] = keys
			}
		case "schemas":
			srs, err := decodeSchemaRules(f.Node)
			if err != nil {
				return nil, fmt.Errorf("policy.%w", err)
			}
			pol.HasSchemas = true
			pol.Schemas = srs
		case "allowed_writes":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.allowed_writes must be an object")
			}
			pol.HasWrites = true
			for _, wf := range f.Node.Fields {
				keys, err := decodeStrings(wf.Node, "policy.allowed_writes."+wf.Key)
				if err != nil {
					return nil, err
				}
				pol.AllowedWrites[wf.Key] = keys
			}
		case "required_tags":
			tags, err := decodeStrings(f.Node, "policy.required_tags")
			if err != nil {
				return nil, err
			}
			for _, tg := range tags {
				if strings.TrimSpace(tg) == "" {
					return nil, fmt.Errorf("policy.required_tags contains empty tag name")
				}
			}
			pol.RequiredTags = tags
		case "flow_required_tags":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.flow_required_tags must be an object")
			}
			for _, wf := range f.Node.Fields {
				tags, err := decodeStrings(wf.Node, "policy.flow_required_tags."+wf.Key)
				if err != nil {
					return nil, err
				}
				for _, tg := range tags {
					if strings.TrimSpace(tg) == "" {
						return nil, fmt.Errorf("policy.flow_required_tags.%s contains empty tag name", wf.Key)
					}
				}
				pol.FlowRequiredTags[wf.Key] = tags
			}
		case "flow_consumed_tags":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.flow_consumed_tags must be an object")
			}
			for _, wf := range f.Node.Fields {
				tags, err := decodeStrings(wf.Node, "policy.flow_consumed_tags."+wf.Key)
				if err != nil {
					return nil, err
				}
				for _, tg := range tags {
					if strings.TrimSpace(tg) == "" {
						return nil, fmt.Errorf("policy.flow_consumed_tags.%s contains empty tag name", wf.Key)
					}
				}
				pol.FlowConsumedTags[wf.Key] = tags
			}
		case "invariants":
			invs, err := decodePolicyInvariants(f.Node)
			if err != nil {
				return nil, err
			}
			pol.Invariants = invs
		case "require_proof_verifier":
			s, err := expectString(f.Node, "policy.require_proof_verifier")
			if err != nil {
				return nil, err
			}
			switch s {
			case "", "z3", "cvc5", "bitwuzla", "yices-smt2", "boolector", rt.LeanBVSolverName:
			default:
				return nil, fmt.Errorf("policy.require_proof_verifier %q is not a recognized canonical verifier", s)
			}
			pol.RequireProofVerifier = s
		case "require_proof_lock_sha256":
			s, err := expectString(f.Node, "policy.require_proof_lock_sha256")
			if err != nil {
				return nil, err
			}
			if s != "" && !isSHA256Hex(s) {
				return nil, fmt.Errorf("policy.require_proof_lock_sha256 must be 64 lowercase hex chars")
			}
			pol.RequireProofLockSHA256 = s
		case "require_proof_lock_signed":
			b, err := expectBool(f.Node, "policy.require_proof_lock_signed")
			if err != nil {
				return nil, err
			}
			pol.HasRequireProofSigned = true
			pol.RequireProofLockSigned = b
		case "require_proof_lock_key_id":
			s, err := expectString(f.Node, "policy.require_proof_lock_key_id")
			if err != nil {
				return nil, err
			}
			if s != "" && !rt.IsLowerKeyIDHex(s) {
				return nil, fmt.Errorf("policy.require_proof_lock_key_id must be 32 lowercase hex chars")
			}
			pol.RequireProofLockKeyID = s
		default:
			return nil, fmt.Errorf("policy: unknown field %q", f.Key)
		}
	}
	if !hasPolicyVersion {
		return nil, fmt.Errorf("policy %s: missing required field \"policy_version\" (expected 2)", path)
	}
	if !hasFiles {
		return nil, fmt.Errorf("policy %s: missing required field \"allowed_files\"", path)
	}
	return pol, nil
}

func checkPolicyMonotonicLock(base, cur *policyDoc) []string {
	var out []string
	if base.Deterministic && !cur.Deterministic {
		out = append(out, "deterministic relaxed from true to false")
	}
	if base.RequireProofVerifier != "" && cur.RequireProofVerifier != base.RequireProofVerifier {
		out = append(out, fmt.Sprintf("require_proof_verifier changed from %q to %q", base.RequireProofVerifier, cur.RequireProofVerifier))
	}
	if base.RequireProofLockSHA256 != "" && cur.RequireProofLockSHA256 != base.RequireProofLockSHA256 {
		out = append(out, fmt.Sprintf("require_proof_lock_sha256 changed from %q to %q", base.RequireProofLockSHA256, cur.RequireProofLockSHA256))
	}
	if base.RequireProofLockSigned && !cur.RequireProofLockSigned {
		out = append(out, "require_proof_lock_signed relaxed from true to false")
	}
	if base.RequireProofLockKeyID != "" && cur.RequireProofLockKeyID != base.RequireProofLockKeyID {
		out = append(out, fmt.Sprintf("require_proof_lock_key_id changed from %q to %q", base.RequireProofLockKeyID, cur.RequireProofLockKeyID))
	}
	for f := range cur.AllowedFiles {
		if !base.AllowedFiles[f] {
			out = append(out, fmt.Sprintf("allowed_files expanded with %q", f))
		}
	}
	basePkgs := make(map[string]bool, len(base.AllowedExternPackages))
	for _, p := range base.AllowedExternPackages {
		basePkgs[p] = true
	}
	for _, p := range cur.AllowedExternPackages {
		if !basePkgs[p] {
			out = append(out, fmt.Sprintf("allowed_extern_packages expanded with %q", p))
		}
	}
	capCovered := func(baseCaps []string, target string) bool {
		for _, bc := range baseCaps {
			if bc == "" || bc == target || strings.HasPrefix(target, bc+".") {
				return true
			}
		}
		return false
	}
	for sc, keys := range cur.AllowedWrites {
		baseKeys, had := base.AllowedWrites[sc]
		if !had && len(keys) > 0 {
			out = append(out, fmt.Sprintf("allowed_writes expanded with new schema %q", sc))
			continue
		}
		for _, k := range keys {
			if !capCovered(baseKeys, k) {
				out = append(out, fmt.Sprintf("allowed_writes expanded on %s with %q", sc, k))
			}
		}
	}
	for fn, writes := range cur.FlowWrites {
		baseWrites, had := base.FlowWrites[fn]
		if !had && len(writes) > 0 {
			out = append(out, fmt.Sprintf("flow_writes expanded with new writing flow %q", fn))
			continue
		}
		for _, w := range writes {
			if !capCovered(baseWrites, w) {
				out = append(out, fmt.Sprintf("flow_writes expanded on %s with %q", fn, w))
			}
		}
	}
	curReq := make(map[string]bool, len(cur.RequiredTags))
	for _, t := range cur.RequiredTags {
		curReq[t] = true
	}
	for _, t := range base.RequiredTags {
		if !curReq[t] {
			out = append(out, fmt.Sprintf("required_tags removed %q", t))
		}
	}
	for fn, bTags := range base.FlowRequiredTags {
		cSet := make(map[string]bool, len(cur.FlowRequiredTags[fn]))
		for _, t := range cur.FlowRequiredTags[fn] {
			cSet[t] = true
		}
		for _, t := range bTags {
			if !cSet[t] {
				out = append(out, fmt.Sprintf("flow_required_tags removed %q from %s", t, fn))
			}
		}
	}
	for fn, bTags := range base.FlowConsumedTags {
		cSet := make(map[string]bool, len(cur.FlowConsumedTags[fn]))
		for _, t := range cur.FlowConsumedTags[fn] {
			cSet[t] = true
		}
		for _, t := range bTags {
			if !cSet[t] {
				out = append(out, fmt.Sprintf("flow_consumed_tags removed %q from %s", t, fn))
			}
		}
	}
	curInvs := make(map[string]rt.InvariantRule, len(cur.Invariants))
	for _, inv := range cur.Invariants {
		curInvs[inv.Name] = inv
	}
	for _, bi := range base.Invariants {
		ci, ok := curInvs[bi.Name]
		if !ok {
			out = append(out, fmt.Sprintf("invariants removed %q", bi.Name))
			continue
		}
		if ci.Expr != bi.Expr || !sortedStringsEqual(ci.Schemas, bi.Schemas) {
			out = append(out, fmt.Sprintf("invariants changed %q", bi.Name))
		}
	}
	for scName, bs := range base.Schemas {
		cs, ok := cur.Schemas[scName]
		if !ok {
			out = append(out, fmt.Sprintf("schemas removed %q", scName))
			continue
		}
		if cs.File != bs.File {
			out = append(out, fmt.Sprintf("schemas.%s file changed from %q to %q", scName, bs.File, cs.File))
		}
		curFields := make(map[string]fieldRule, len(cs.Fields))
		for _, f := range cs.Fields {
			curFields[f.Path] = f
		}
		for _, bf := range bs.Fields {
			cf, exists := curFields[bf.Path]
			if !exists {
				out = append(out, fmt.Sprintf("schemas.%s.%s removed", scName, bf.Path))
				continue
			}
			if !bf.Optional && cf.Optional {
				out = append(out, fmt.Sprintf("schemas.%s.%s relaxed from required to optional", scName, bf.Path))
			}
			if bf.Base != cf.Base || bf.IsUnion != cf.IsUnion {
				out = append(out, fmt.Sprintf("schemas.%s.%s type changed from %s to %s", scName, bf.Path, bf.Base, cf.Base))
				continue
			}
			if bf.IsUnion {
				baseSet := make(map[string]bool)
				for _, v := range bf.StringLiterals {
					baseSet["s:"+v] = true
				}
				for _, v := range bf.IntLiterals {
					baseSet[fmt.Sprintf("i:%d", v)] = true
				}
				for _, v := range bf.FloatLiterals {
					baseSet[fmt.Sprintf("f:%g", v)] = true
				}
				for _, v := range bf.BoolLiterals {
					baseSet[fmt.Sprintf("b:%t", v)] = true
				}
				for _, v := range cf.StringLiterals {
					if !baseSet["s:"+v] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %q", scName, bf.Path, v))
					}
				}
				for _, v := range cf.IntLiterals {
					if !baseSet[fmt.Sprintf("i:%d", v)] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %d", scName, bf.Path, v))
					}
				}
				for _, v := range cf.FloatLiterals {
					if !baseSet[fmt.Sprintf("f:%g", v)] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %g", scName, bf.Path, v))
					}
				}
				for _, v := range cf.BoolLiterals {
					if !baseSet[fmt.Sprintf("b:%t", v)] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %t", scName, bf.Path, v))
					}
				}
				continue
			}
			out = append(out, diffPolicyConstraints(scName+"."+bf.Path, bf.Constraints, cf.Constraints)...)
		}
	}
	sort.Strings(out)
	return out
}

func diffPolicyConstraints(label string, baseC, curC []constraintRule) []string {
	var out []string
	baseByKind := map[string][]constraintRule{}
	curByKind := map[string][]constraintRule{}
	baseSet := map[string]bool{}
	curSet := map[string]bool{}
	for _, c := range baseC {
		baseByKind[c.Kind] = append(baseByKind[c.Kind], c)
		baseSet[canonConstraint(c)] = true
	}
	for _, c := range curC {
		curByKind[c.Kind] = append(curByKind[c.Kind], c)
		curSet[canonConstraint(c)] = true
	}
	handled := map[string]bool{}
	boundBig := func(pInt *int64, pFlt *float64, isFlt bool) (*big.Float, bool) {
		if isFlt || pFlt != nil {
			if pFlt != nil {
				if math.IsNaN(*pFlt) || math.IsInf(*pFlt, 0) {
					return nil, false
				}
				return new(big.Float).SetPrec(128).SetFloat64(*pFlt), true
			}
			return nil, false
		}
		if pInt != nil {
			return new(big.Float).SetPrec(128).SetInt64(*pInt), true
		}
		return nil, false
	}
	for _, kind := range []string{"range", "len", "min_len", "max_len"} {
		bs := baseByKind[kind]
		cs := curByKind[kind]
		if len(bs) == 1 && len(cs) == 1 && canonConstraint(bs[0]) != canonConstraint(cs[0]) {
			handled[kind] = true
			b, c := bs[0], cs[0]
			widened := false
			switch kind {
			case "range", "len":
				bLo, okBLo := boundBig(b.MinInt, b.MinFlt, b.IsFloat)
				bHi, okBHi := boundBig(b.MaxInt, b.MaxFlt, b.IsFloat)
				cLo, okCLo := boundBig(c.MinInt, c.MinFlt, c.IsFloat)
				cHi, okCHi := boundBig(c.MaxInt, c.MaxFlt, c.IsFloat)
				if !okBLo || !okBHi || !okCLo || !okCHi {
					widened = true
				} else {
					widened = cLo.Cmp(bLo) < 0 || cHi.Cmp(bHi) > 0
				}
			case "min_len":
				bLo, okBLo := boundBig(b.MinInt, b.MinFlt, b.IsFloat)
				cLo, okCLo := boundBig(c.MinInt, c.MinFlt, c.IsFloat)
				widened = !okBLo || !okCLo || cLo.Cmp(bLo) < 0
			case "max_len":
				bHi, okBHi := boundBig(b.MaxInt, b.MaxFlt, b.IsFloat)
				cHi, okCHi := boundBig(c.MaxInt, c.MaxFlt, c.IsFloat)
				widened = !okBHi || !okCHi || cHi.Cmp(bHi) > 0
			}
			if widened {
				out = append(out, fmt.Sprintf("schemas.%s constraint %s widened", label, kind))
			}
		}
	}
	for _, c := range baseC {
		if handled[c.Kind] {
			continue
		}
		cc := canonConstraint(c)
		if !curSet[cc] {
			out = append(out, fmt.Sprintf("schemas.%s constraint removed (%s)", label, c.Kind))
		}
	}
	return out
}

func decodePolicyInvariants(n *rt.JsonNode) ([]rt.InvariantRule, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("policy.invariants must be an array")
	}
	seen := make(map[string]bool, len(n.Elems))
	out := make([]rt.InvariantRule, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("policy.invariants[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var inv rt.InvariantRule
		var hasName, hasExpr bool
		for _, f := range el.Fields {
			k := ctx + "." + f.Key
			var err error
			switch f.Key {
			case "name":
				inv.Name, err = expectString(f.Node, k)
				hasName = true
			case "expr":
				inv.Expr, err = expectString(f.Node, k)
				hasExpr = true
			case "schemas":
				inv.Schemas, err = decodeStrings(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasName || !hasExpr || strings.TrimSpace(inv.Name) == "" || strings.TrimSpace(inv.Expr) == "" {
			return nil, fmt.Errorf("%s requires non-empty name and expr", ctx)
		}
		if seen[inv.Name] {
			return nil, fmt.Errorf("%s duplicate invariant name %q", ctx, inv.Name)
		}
		if _, _, err := rt.ExtractTwoStateRefs(inv.Expr); err != nil {
			return nil, fmt.Errorf("%s (%s): invalid invariant expression: %w", ctx, inv.Name, err)
		}
		seen[inv.Name] = true
		out = append(out, inv)
	}
	return out, nil
}

func schemaRuleHasKey(r schemaRule, key string) bool {
	for _, f := range r.Fields {
		if f.Path == key {
			return true
		}
	}
	return false
}

func validateCanonicalPlanPath(p string) error {
	if p == "" {
		return fmt.Errorf("has empty file path")
	}
	if strings.ContainsRune(p, 0) {
		return fmt.Errorf("path %q contains NUL byte", p)
	}
	if strings.ContainsRune(p, '\\') {
		return fmt.Errorf("path %q is not a canonical relative slash path", p)
	}
	if strings.HasPrefix(p, "/") || (len(p) >= 2 && p[1] == ':') {
		return fmt.Errorf("path %q escapes base directory (must be relative)", p)
	}
	for _, seg := range strings.Split(p, "/") {
		if seg == ".." {
			return fmt.Errorf("path %q escapes base directory (non-canonical '..' segment)", p)
		}
		if seg == "" || seg == "." {
			return fmt.Errorf("path %q is not a canonical relative path", p)
		}
	}
	return nil
}

func normRelPath(p string) string {
	return path.Clean(strings.ReplaceAll(p, "\\", "/"))
}

func flowWriteAllowed(entries []string, schema, key string) bool {
	for _, w := range entries {
		if w == schema {
			return true
		}
		if idx := strings.IndexByte(w, '.'); idx > 0 && idx+1 < len(w) {
			if _, err := rt.ValidateDotPath(w[idx+1:]); err != nil {
				continue
			}
			if w[:idx] == schema && rt.KeyAllowed([]string{w[idx+1:]}, key) {
				return true
			}
		}
	}
	return false
}

func canonConstraint(c constraintRule) string {
	var b strings.Builder
	fmt.Fprintf(&b, "k=%s;f=%v;a=%q;", c.Kind, c.IsFloat, c.Arg)
	if c.MinInt != nil {
		fmt.Fprintf(&b, "mini=%d;", *c.MinInt)
	}
	if c.MaxInt != nil {
		fmt.Fprintf(&b, "maxi=%d;", *c.MaxInt)
	}
	if c.MinFlt != nil {
		v := *c.MinFlt
		if v == 0 {
			v = 0
		}
		fmt.Fprintf(&b, "minf=%016x;", math.Float64bits(v))
	}
	if c.MaxFlt != nil {
		v := *c.MaxFlt
		if v == 0 {
			v = 0
		}
		fmt.Fprintf(&b, "maxf=%016x;", math.Float64bits(v))
	}
	return b.String()
}

func diffSchemaRule(got, want schemaRule) string {
	if normRelPath(got.File) != normRelPath(want.File) {
		return fmt.Sprintf("file %q != pinned %q", got.File, want.File)
	}
	if len(got.Fields) != len(want.Fields) {
		return fmt.Sprintf("field count %d != pinned %d", len(got.Fields), len(want.Fields))
	}
	gf := append([]fieldRule(nil), got.Fields...)
	wf := append([]fieldRule(nil), want.Fields...)
	sort.Slice(gf, func(i, j int) bool { return gf[i].Path < gf[j].Path })
	sort.Slice(wf, func(i, j int) bool { return wf[i].Path < wf[j].Path })
	for i := range gf {
		a, b := gf[i], wf[i]
		if a.Path != b.Path || a.Base != b.Base || a.Optional != b.Optional || a.IsUnion != b.IsUnion {
			return fmt.Sprintf("field %q signature differs from pinned policy", b.Path)
		}
		if !sortedStringsEqual(a.StringLiterals, b.StringLiterals) ||
			!sortedIntsEqual(a.IntLiterals, b.IntLiterals) ||
			!sortedFloatsEqual(a.FloatLiterals, b.FloatLiterals) ||
			!sortedBoolsEqual(a.BoolLiterals, b.BoolLiterals) {
			return fmt.Sprintf("field %q union literals differ from pinned policy", b.Path)
		}
		ac := make([]string, len(a.Constraints))
		for j, c := range a.Constraints {
			ac[j] = canonConstraint(c)
		}
		bc := make([]string, len(b.Constraints))
		for j, c := range b.Constraints {
			bc[j] = canonConstraint(c)
		}
		if !sortedStringsEqual(ac, bc) {
			return fmt.Sprintf("field %q constraints differ from pinned policy", b.Path)
		}
	}
	return ""
}

func sortedStringsEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	x := append([]string(nil), a...)
	y := append([]string(nil), b...)
	sort.Strings(x)
	sort.Strings(y)
	for i := range x {
		if x[i] != y[i] {
			return false
		}
	}
	return true
}

func sortedIntsEqual(a, b []int64) bool {
	if len(a) != len(b) {
		return false
	}
	x := append([]int64(nil), a...)
	y := append([]int64(nil), b...)
	sort.Slice(x, func(i, j int) bool { return x[i] < x[j] })
	sort.Slice(y, func(i, j int) bool { return y[i] < y[j] })
	for i := range x {
		if x[i] != y[i] {
			return false
		}
	}
	return true
}

func sortedFloatsEqual(a, b []float64) bool {
	if len(a) != len(b) {
		return false
	}
	bits := func(in []float64) []uint64 {
		out := make([]uint64, len(in))
		for i, v := range in {
			if v == 0 {
				v = 0
			}
			out[i] = math.Float64bits(v)
		}
		sort.Slice(out, func(i, j int) bool { return out[i] < out[j] })
		return out
	}
	x, y := bits(a), bits(b)
	for i := range x {
		if x[i] != y[i] {
			return false
		}
	}
	return true
}

func sortedBoolsEqual(a, b []bool) bool {
	if len(a) != len(b) {
		return false
	}
	var ta, tb int
	for _, v := range a {
		if v {
			ta++
		}
	}
	for _, v := range b {
		if v {
			tb++
		}
	}
	return ta == tb
}
