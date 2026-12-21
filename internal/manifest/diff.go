package manifest

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Diff compares an older Manifest against a newer one and sorts changes with
// HIGH-risk capability/contract expansions first.
func Diff(old, cur *Manifest) []DiffEntry {
	var out []DiffEntry

	oldTypes := map[string]TypeEntry{}
	for _, t := range old.Types {
		oldTypes[t.Name] = t
	}
	curTypes := map[string]TypeEntry{}
	for _, t := range cur.Types {
		curTypes[t.Name] = t
	}
	for name, ct := range curTypes {
		ot, exists := oldTypes[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "type_added", Symbol: name, Detail: "added type = " + ct.Rule})
			continue
		}
		if ot.Base != ct.Base || ot.IsUnion != ct.IsUnion {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "type_changed", Symbol: name, Detail: fmt.Sprintf("changed from %s to %s", ot.Rule, ct.Rule)})
			continue
		}
		if ct.IsUnion {
			oldSet := toSet(ot.Literals)
			curSet := toSet(ct.Literals)
			for _, lit := range ct.Literals {
				if !oldSet[lit] {
					out = append(out, DiffEntry{Risk: "HIGH", Kind: "union_widened", Symbol: name, Detail: "added union member " + lit})
				}
			}
			for _, lit := range ot.Literals {
				if !curSet[lit] {
					out = append(out, DiffEntry{Risk: "LOW", Kind: "union_narrowed", Symbol: name, Detail: "removed union member " + lit})
				}
			}
		} else {
			out = append(out, diffConstraints(name, ot.Constraints, ct.Constraints)...)
		}
	}
	for name := range oldTypes {
		if _, exists := curTypes[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "type_removed", Symbol: name, Detail: "removed type"})
		}
	}

	oldStructs := map[string]StructEntry{}
	for _, st := range old.Structs {
		oldStructs[st.Name] = st
	}
	curStructs := map[string]StructEntry{}
	for _, st := range cur.Structs {
		curStructs[st.Name] = st
	}
	for name, cs := range curStructs {
		osEntry, exists := oldStructs[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "struct_added", Symbol: name, Detail: "added struct"})
			continue
		}
		oldFields := map[string]FieldEntry{}
		for _, f := range osEntry.Fields {
			oldFields[f.Name] = f
		}
		curFields := map[string]FieldEntry{}
		for _, f := range cs.Fields {
			curFields[f.Name] = f
		}
		for fname, cf := range curFields {
			of, ok := oldFields[fname]
			if !ok {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "struct_field_added", Symbol: name + "." + fname, Detail: "added struct field of type " + cf.Type})
				continue
			}
			if !of.Optional && cf.Optional {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_relaxed", Symbol: name + "." + fname, Detail: "required struct field became optional"})
			} else if of.Optional && !cf.Optional {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_tightened", Symbol: name + "." + fname, Detail: "optional struct field became required"})
			}
			if stripOptionalType(of.Type) != stripOptionalType(cf.Type) {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_changed", Symbol: name + "." + fname, Detail: fmt.Sprintf("type changed from %s to %s", of.Type, cf.Type)})
			}
		}
		for fname := range oldFields {
			if _, ok := curFields[fname]; !ok {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_removed", Symbol: name + "." + fname, Detail: "removed struct field"})
			}
		}
	}
	for name := range oldStructs {
		if _, exists := curStructs[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "struct_removed", Symbol: name, Detail: "removed struct"})
		}
	}

	oldSchemas := map[string]SchemaEntry{}
	for _, s := range old.Schemas {
		oldSchemas[s.Name] = s
	}
	curSchemas := map[string]SchemaEntry{}
	for _, s := range cur.Schemas {
		curSchemas[s.Name] = s
	}
	for name, cs := range curSchemas {
		osEntry, exists := oldSchemas[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_added", Symbol: name, Detail: "added schema backed by " + cs.File})
			continue
		}
		if osEntry.File != cs.File {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "schema_file_changed", Symbol: name, Detail: fmt.Sprintf("file changed from %s to %s", osEntry.File, cs.File)})
		}
		oldFields := map[string]FieldEntry{}
		for _, f := range osEntry.Fields {
			oldFields[f.Name] = f
		}
		curFields := map[string]FieldEntry{}
		for _, f := range cs.Fields {
			curFields[f.Name] = f
		}
		for fname, cf := range curFields {
			of, ok := oldFields[fname]
			if !ok {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_field_added", Symbol: name + "." + fname, Detail: "added field of type " + cf.Type})
				continue
			}
			if !of.Optional && cf.Optional {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "schema_field_relaxed", Symbol: name + "." + fname, Detail: "required field became optional"})
			} else if of.Optional && !cf.Optional {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "schema_field_tightened", Symbol: name + "." + fname, Detail: "optional field became required"})
			}
			if stripOptionalType(of.Type) != stripOptionalType(cf.Type) {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "schema_field_changed", Symbol: name + "." + fname, Detail: fmt.Sprintf("type changed from %s to %s", of.Type, cf.Type)})
			}
		}
		for fname := range oldFields {
			if _, ok := curFields[fname]; !ok {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_field_removed", Symbol: name + "." + fname, Detail: "removed schema field"})
			}
		}
	}
	for name := range oldSchemas {
		if _, exists := curSchemas[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_removed", Symbol: name, Detail: "removed schema"})
		}
	}

	oldTags := map[string]string{}
	for _, tg := range old.Tags {
		oldTags[tagBaseName(tg)] = tg
	}
	curTags := map[string]string{}
	for _, tg := range cur.Tags {
		curTags[tagBaseName(tg)] = tg
	}
	for base, ctg := range curTags {
		otg, exists := oldTags[base]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "tag_added", Symbol: base, Detail: "added proof tag " + ctg})
		} else if otg != ctg {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "tag_changed", Symbol: base, Detail: fmt.Sprintf("tag declaration changed from %s to %s", otg, ctg)})
		}
	}
	for base, otg := range oldTags {
		if _, exists := curTags[base]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "tag_removed", Symbol: base, Detail: "removed proof tag " + otg})
		}
	}
	provesKeys := map[string]bool{}
	for k := range old.TagProves {
		provesKeys[k] = true
	}
	for k := range cur.TagProves {
		provesKeys[k] = true
	}
	var provesList []string
	for k := range provesKeys {
		provesList = append(provesList, k)
	}
	sort.Strings(provesList)
	for _, base := range provesList {
		op, hadOld := old.TagProves[base]
		np, hasNew := cur.TagProves[base]
		switch {
		case hadOld && !hasNew:
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "tag_proves_removed", Symbol: base, Detail: fmt.Sprintf("removed proves predicate (%s) from tag %s", op, base)})
		case !hadOld && hasNew:
			out = append(out, DiffEntry{Risk: "LOW", Kind: "tag_proves_added", Symbol: base, Detail: fmt.Sprintf("added proves predicate (%s) to tag %s", np, base)})
		case op != np:
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "tag_proves_changed", Symbol: base, Detail: fmt.Sprintf("tag %s proves predicate changed from (%s) to (%s)", base, op, np)})
		}
	}

	oldInvs := map[string]InvariantEntry{}
	for _, inv := range old.Invariants {
		oldInvs[inv.Name] = inv
	}
	curInvs := map[string]InvariantEntry{}
	for _, inv := range cur.Invariants {
		curInvs[inv.Name] = inv
	}
	for name, ci := range curInvs {
		oi, exists := oldInvs[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "invariant_added", Symbol: name, Detail: "added invariant (" + ci.Expr + ")"})
		} else if oi.Expr != ci.Expr {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "invariant_changed", Symbol: name, Detail: fmt.Sprintf("invariant changed from (%s) to (%s)", oi.Expr, ci.Expr)})
		}
	}
	for name, oi := range oldInvs {
		if _, exists := curInvs[name]; !exists {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "invariant_removed", Symbol: name, Detail: "removed invariant (" + oi.Expr + ")"})
		}
	}

	oldEx := map[string]ExternEntry{}
	for _, e := range old.Externs {
		oldEx[e.Name] = e
	}
	curEx := map[string]ExternEntry{}
	for _, e := range cur.Externs {
		curEx[e.Name] = e
	}
	for name, ce := range curEx {
		oe, exists := oldEx[name]
		if !exists {
			risk := "HIGH"
			kind := "extern_effect_added"
			if ce.Pure {
				risk = "MEDIUM"
				kind = "extern_pure_added"
			}
			out = append(out, DiffEntry{Risk: risk, Kind: kind, Symbol: name, Detail: fmt.Sprintf("bound to %s.%s", ce.GoPkg, ce.GoSymbol)})
			continue
		}
		if oe.Pure && !ce.Pure {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_purity_weakened", Symbol: name, Detail: "changed from extern pure fn to effectful extern fn"})
		} else if !oe.Pure && ce.Pure {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "extern_purity_tightened", Symbol: name, Detail: "changed to extern pure fn"})
		}
		if oe.GoPkg != ce.GoPkg || oe.GoSymbol != ce.GoSymbol {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_target_changed", Symbol: name, Detail: fmt.Sprintf("target changed from %s.%s to %s.%s", oe.GoPkg, oe.GoSymbol, ce.GoPkg, ce.GoSymbol)})
		}
		if !stringSliceEqual(oe.Params, ce.Params) {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_params_changed", Symbol: name, Detail: fmt.Sprintf("params changed from (%s) to (%s)", strings.Join(oe.Params, ", "), strings.Join(ce.Params, ", "))})
		}
		if !stringSliceEqual(oe.ParamGoTypes, ce.ParamGoTypes) {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_param_go_types_changed", Symbol: name, Detail: fmt.Sprintf("param go types changed from (%s) to (%s)", strings.Join(oe.ParamGoTypes, ", "), strings.Join(ce.ParamGoTypes, ", "))})
		}
		if oe.Return != ce.Return {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_return_changed", Symbol: name, Detail: fmt.Sprintf("return type changed from %s to %s", oe.Return, ce.Return)})
		}
		if oe.ReturnGoType != ce.ReturnGoType {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_return_go_type_changed", Symbol: name, Detail: fmt.Sprintf("return go type changed from %q to %q", oe.ReturnGoType, ce.ReturnGoType)})
		}
		if oe.Lift != ce.Lift {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_lift_changed", Symbol: name, Detail: fmt.Sprintf("lift mode changed from %q to %q", oe.Lift, ce.Lift)})
		}
	}
	for name := range oldEx {
		if _, exists := curEx[name]; !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "extern_removed", Symbol: name, Detail: "removed extern binding"})
		}
	}

	oldOp := map[string]OpaqueTypeEntry{}
	for _, o := range old.OpaqueTypes {
		oldOp[o.Name] = o
	}
	curOp := map[string]OpaqueTypeEntry{}
	for _, o := range cur.OpaqueTypes {
		curOp[o.Name] = o
	}
	for name, co := range curOp {
		oo, exists := oldOp[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "opaque_type_added", Symbol: name, Detail: fmt.Sprintf("added opaque type %s.%s", co.GoPkg, co.GoType)})
			continue
		}
		if oo.GoPkg != co.GoPkg || oo.GoType != co.GoType || oo.IsPointer != co.IsPointer {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "opaque_type_changed", Symbol: name, Detail: fmt.Sprintf("opaque type changed from %s.%s (ptr=%v) to %s.%s (ptr=%v)", oo.GoPkg, oo.GoType, oo.IsPointer, co.GoPkg, co.GoType, co.IsPointer)})
		}
	}
	for name, oo := range oldOp {
		if _, exists := curOp[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "opaque_type_removed", Symbol: name, Detail: fmt.Sprintf("removed opaque type %s.%s", oo.GoPkg, oo.GoType)})
		}
	}

	oldFn := map[string]FuncEntry{}
	for _, f := range old.Funcs {
		oldFn[f.Name] = f
	}
	curFn := map[string]FuncEntry{}
	for _, f := range cur.Funcs {
		curFn[f.Name] = f
	}
	for name, cf := range curFn {
		of, exists := oldFn[name]
		if !exists {
			if cf.Kind == "fn" {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "fn_added", Symbol: name, Detail: "added pure function"})
			} else {
				risk := "MEDIUM"
				if len(cf.Writes) > 0 || len(cf.Produces) > 0 {
					risk = "HIGH"
				}
				out = append(out, DiffEntry{Risk: risk, Kind: "flow_added", Symbol: name, Detail: fmt.Sprintf("added flow (reads=%v writes=%v produces=%v)", cf.Reads, cf.Writes, cf.Produces)})
			}
			continue
		}
		if of.Kind == "fn" && cf.Kind == "flow" {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "fn_to_flow", Symbol: name, Detail: "pure fn became effectful flow"})
		} else if of.Kind == "flow" && cf.Kind == "fn" {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "flow_to_fn", Symbol: name, Detail: "flow became pure fn"})
		}
		oldPT := paramTypes(of.Params)
		curPT := paramTypes(cf.Params)
		if !stringSliceEqual(oldPT, curPT) {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "func_params_changed", Symbol: name, Detail: fmt.Sprintf("params changed from (%s) to (%s)", strings.Join(of.Params, ", "), strings.Join(cf.Params, ", "))})
		} else if !stringSliceEqual(of.Params, cf.Params) {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "func_param_renamed", Symbol: name, Detail: fmt.Sprintf("param names changed from (%s) to (%s)", strings.Join(of.Params, ", "), strings.Join(cf.Params, ", "))})
		}
		if of.Return != cf.Return {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "func_return_changed", Symbol: name, Detail: fmt.Sprintf("return type changed from %s to %s", of.Return, cf.Return)})
		}
		for _, w := range cf.Writes {
			if !capCovered(of.Writes, w) {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "write_added", Symbol: name, Detail: "gained write capability " + w})
			}
		}
		for _, w := range of.Writes {
			if !capCovered(cf.Writes, w) {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "write_removed", Symbol: name, Detail: "dropped write capability " + w})
			}
		}
		for _, r := range cf.Reads {
			if !capCovered(of.Reads, r) {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "read_added", Symbol: name, Detail: "gained read capability " + r})
			}
		}
		for _, r := range of.Reads {
			if !capCovered(cf.Reads, r) {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "read_removed", Symbol: name, Detail: "dropped read capability " + r})
			}
		}
		oldReq := toSet(of.Requires)
		curReq := toSet(cf.Requires)
		for _, t := range of.Requires {
			if !curReq[t] {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "requires_removed", Symbol: name, Detail: "removed required proof tag " + t})
			}
		}
		for _, t := range cf.Requires {
			if !oldReq[t] {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "requires_added", Symbol: name, Detail: "added required proof tag " + t})
			}
		}
		oldCons := toSet(of.Consumes)
		curCons := toSet(cf.Consumes)
		for _, t := range of.Consumes {
			if !curCons[t] {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "consumes_removed", Symbol: name, Detail: "removed consumed affine proof tag " + t})
			}
		}
		for _, t := range cf.Consumes {
			if !oldCons[t] {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "consumes_added", Symbol: name, Detail: "added consumed affine proof tag " + t})
			}
		}
		oldProd := toSet(of.Produces)
		curProd := toSet(cf.Produces)
		for _, t := range cf.Produces {
			if !oldProd[t] {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "produces_added", Symbol: name, Detail: "now produces proof tag " + t})
			}
		}
		for _, t := range of.Produces {
			if !curProd[t] {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "produces_removed", Symbol: name, Detail: "no longer produces proof tag " + t})
			}
		}
	}
	for name := range oldFn {
		if _, exists := curFn[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "func_removed", Symbol: name, Detail: "removed function/flow"})
		}
	}

	sort.SliceStable(out, func(i, j int) bool {
		ri, rj := riskRank(out[i].Risk), riskRank(out[j].Risk)
		if ri != rj {
			return ri < rj
		}
		if out[i].Symbol != out[j].Symbol {
			return out[i].Symbol < out[j].Symbol
		}
		if out[i].Kind != out[j].Kind {
			return out[i].Kind < out[j].Kind
		}
		return out[i].Detail < out[j].Detail
	})
	if out == nil {
		out = []DiffEntry{}
	}
	return out
}

func constraintBoundBig(e ConstraintEntry) (*big.Float, *big.Float) {
	if e.IsFloat || e.MinFlt != nil || e.MaxFlt != nil {
		return new(big.Float).SetPrec(128).SetFloat64(derefFloat(e.MinFlt)),
			new(big.Float).SetPrec(128).SetFloat64(derefFloat(e.MaxFlt))
	}
	return new(big.Float).SetPrec(128).SetInt64(derefInt(e.MinInt)),
		new(big.Float).SetPrec(128).SetInt64(derefInt(e.MaxInt))
}

func diffConstraints(typeName string, oldC, curC []ConstraintEntry) []DiffEntry {
	var out []DiffEntry
	oldMap := map[string]ConstraintEntry{}
	curMap := map[string]ConstraintEntry{}
	oldByKind := map[string][]ConstraintEntry{}
	curByKind := map[string][]ConstraintEntry{}
	for _, c := range oldC {
		oldMap[c.Text] = c
		oldByKind[c.Kind] = append(oldByKind[c.Kind], c)
	}
	for _, c := range curC {
		curMap[c.Text] = c
		curByKind[c.Kind] = append(curByKind[c.Kind], c)
	}

	handled := map[string]bool{}
	for _, kind := range []string{"range", "len"} {
		os := oldByKind[kind]
		cs := curByKind[kind]
		if len(os) == 1 && len(cs) == 1 && os[0].Text != cs[0].Text {
			handled[kind] = true
			o, c := os[0], cs[0]
			widened := false
			if o.IsFloat || c.IsFloat || o.MinFlt != nil || o.MaxFlt != nil || c.MinFlt != nil || c.MaxFlt != nil {
				oLo, oHi := constraintBoundBig(o)
				cLo, cHi := constraintBoundBig(c)
				widened = cLo.Cmp(oLo) < 0 || cHi.Cmp(oHi) > 0
			} else {
				widened = derefInt(c.MinInt) < derefInt(o.MinInt) || derefInt(c.MaxInt) > derefInt(o.MaxInt)
			}
			if widened {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "constraint_widened", Symbol: typeName, Detail: fmt.Sprintf("%s widened from %s to %s", kind, o.Text, c.Text)})
			} else {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "constraint_narrowed", Symbol: typeName, Detail: fmt.Sprintf("%s narrowed from %s to %s", kind, o.Text, c.Text)})
			}
		}
	}

	for _, kind := range []string{"min_len", "max_len"} {
		os := oldByKind[kind]
		cs := curByKind[kind]
		if len(os) == 1 && len(cs) == 1 && os[0].Text != cs[0].Text {
			handled[kind] = true
			o, c := os[0], cs[0]
			var widened bool
			if kind == "min_len" {
				widened = derefInt(c.MinInt) < derefInt(o.MinInt)
			} else {
				widened = derefInt(c.MaxInt) > derefInt(o.MaxInt)
			}
			if widened {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "constraint_widened", Symbol: typeName, Detail: fmt.Sprintf("%s widened from %s to %s", kind, o.Text, c.Text)})
			} else {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "constraint_narrowed", Symbol: typeName, Detail: fmt.Sprintf("%s narrowed from %s to %s", kind, o.Text, c.Text)})
			}
		}
	}

	for text, c := range oldMap {
		if handled[c.Kind] {
			continue
		}
		if _, ok := curMap[text]; !ok {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "constraint_removed", Symbol: typeName, Detail: "removed constraint " + text})
		}
	}
	for text, c := range curMap {
		if handled[c.Kind] {
			continue
		}
		if _, ok := oldMap[text]; !ok {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "constraint_added", Symbol: typeName, Detail: "added constraint " + text})
		}
	}
	return out
}

// HighCount returns the number of HIGH-risk entries in a manifest diff.
func HighCount(entries []DiffEntry) int {
	n := 0
	for _, e := range entries {
		if e.Risk == "HIGH" {
			n++
		}
	}
	return n
}

// HasExpansion returns true if any diff entry is HIGH risk.
func HasExpansion(entries []DiffEntry) bool {
	return HighCount(entries) > 0
}

// MonotonicLockResult summarizes a monotonic non-relaxation contract check against a baseline manifest.
type MonotonicLockResult struct {
	Allowed    bool        `json:"allowed"`
	Violations []DiffEntry `json:"violations"`
	Changes    []DiffEntry `json:"changes"`
}

// IsMonotonicViolation reports whether e represents a privilege expansion or contract
// relaxation that must be blocked by the monotonic non-relaxation lock (all HIGH entries
// plus privilege/attack-surface expanding MEDIUM entries).
func IsMonotonicViolation(e DiffEntry) bool {
	if e.Risk == "HIGH" {
		return true
	}
	if e.Risk == "MEDIUM" {
		switch e.Kind {
		case "read_added", "schema_added", "extern_pure_added", "fn_to_flow", "flow_added", "opaque_type_added", "schema_field_added":
			return true
		}
	}
	return false
}

// CheckMonotonicLock compares old (baseline) against cur and reports every relaxation
// or privilege expansion that violates monotonic non-relaxation.
func CheckMonotonicLock(old, cur *Manifest) MonotonicLockResult {
	changes := Diff(old, cur)
	violations := []DiffEntry{}
	for _, e := range changes {
		if IsMonotonicViolation(e) {
			violations = append(violations, e)
		}
	}
	return MonotonicLockResult{
		Allowed:    len(violations) == 0,
		Violations: violations,
		Changes:    changes,
	}
}

func stripOptionalType(t string) string {
	if strings.HasSuffix(t, "?") {
		return strings.TrimSuffix(t, "?")
	}
	if strings.HasPrefix(t, "Option<") && strings.HasSuffix(t, ">") {
		return t[len("Option<") : len(t)-1]
	}
	return t
}

func tagBaseName(s string) string {
	if idx := strings.IndexByte(s, '('); idx >= 0 {
		return s[:idx]
	}
	return s
}

func paramTypes(params []string) []string {
	out := make([]string, len(params))
	for i, p := range params {
		if idx := strings.Index(p, ":"); idx >= 0 {
			out[i] = strings.TrimSpace(p[idx+1:])
		} else {
			out[i] = strings.TrimSpace(p)
		}
	}
	return out
}

func stringSliceEqual(a, b []string) bool {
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

func riskRank(r string) int {
	switch r {
	case "HIGH":
		return 0
	case "MEDIUM":
		return 1
	default:
		return 2
	}
}
