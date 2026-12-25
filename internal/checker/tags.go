package checker

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

// TagBaseName strips any optional "(arg)" binding suffix from a tag reference.
func TagBaseName(ref string) string {
	if idx := strings.IndexByte(ref, '('); idx >= 0 {
		return strings.TrimSpace(ref[:idx])
	}
	return strings.TrimSpace(ref)
}

// TagArgNames extracts all ordered bound parameter names from a parameterized tag reference.
func TagArgNames(ref string) []string {
	open := strings.IndexByte(ref, '(')
	closeIdx := strings.LastIndexByte(ref, ')')
	if open <= 0 || closeIdx <= open+1 {
		return nil
	}
	raw := ref[open+1 : closeIdx]
	parts := strings.Split(raw, ",")
	out := make([]string, 0, len(parts))
	for _, part := range parts {
		part = strings.TrimSpace(part)
		if part != "" {
			out = append(out, part)
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// TagArgName extracts the sole bound parameter name from a 1-argument tag reference.
func TagArgName(ref string) (string, bool) {
	args := TagArgNames(ref)
	if len(args) == 1 {
		return args[0], true
	}
	return "", false
}

// TagHasParam reports whether ref carries one or more value-binding arguments.
func TagHasParam(ref string) bool {
	return len(TagArgNames(ref)) > 0
}

func makeTagFactKey(base string, valKeys []string) string {
	if len(valKeys) == 0 {
		return base
	}
	var b strings.Builder
	b.WriteString(base)
	b.WriteByte('@')
	for i, vk := range valKeys {
		if i > 0 {
			b.WriteByte(',')
		}
		fmt.Fprintf(&b, "%d:%s", len(vk), vk)
	}
	return b.String()
}

// DeferredTagSlot identifies a per-binding deferred witness slot for a Result-returning producer call.
type DeferredTagSlot struct {
	SymID   int
	VarName string
	Base    string
}

// WriteInvalidation classifies tag witness invalidation caused by a schema write or write-capable call.
type WriteInvalidation struct {
	LiveFull  []string
	LivePrune map[string][]string
	Deferred  []DeferredTagSlot
}

// Empty reports whether w carries no live or deferred invalidations.
func (w *WriteInvalidation) Empty() bool {
	return w == nil || (len(w.LiveFull) == 0 && len(w.LivePrune) == 0 && len(w.Deferred) == 0)
}

// LiveBases returns the sorted union of fully cleared and selectively pruned live tag bases.
func (w *WriteInvalidation) LiveBases() []string {
	if w == nil {
		return nil
	}
	seen := make(map[string]bool, len(w.LiveFull)+len(w.LivePrune))
	for _, b := range w.LiveFull {
		seen[b] = true
	}
	for b, deps := range w.LivePrune {
		if len(deps) > 0 {
			seen[b] = true
		}
	}
	if len(seen) == 0 {
		return nil
	}
	out := make([]string, 0, len(seen))
	for b := range seen {
		out = append(out, b)
	}
	sort.Strings(out)
	return out
}

// CanonicalReadDeps deduplicates, sorts, and comma-joins a producer's read capabilities.
func CanonicalReadDeps(reads []string) string {
	if len(reads) == 0 {
		return ""
	}
	return strings.Join(unionStrings(nil, reads), ",")
}

func appendDeferredSlot(dst []DeferredTagSlot, slot DeferredTagSlot) []DeferredTagSlot {
	for _, ex := range dst {
		if ex.SymID == slot.SymID && ex.Base == slot.Base {
			return dst
		}
	}
	return append(dst, slot)
}

func mergeDeferredSlots(dst, src []DeferredTagSlot) []DeferredTagSlot {
	for _, slot := range src {
		dst = appendDeferredSlot(dst, slot)
	}
	sort.Slice(dst, func(i, j int) bool {
		if dst[i].SymID != dst[j].SymID {
			return dst[i].SymID < dst[j].SymID
		}
		if dst[i].Base != dst[j].Base {
			return dst[i].Base < dst[j].Base
		}
		return dst[i].VarName < dst[j].VarName
	})
	return dst
}

func mergeWriteInvalidation(dst, src *WriteInvalidation) *WriteInvalidation {
	if src.Empty() {
		return dst
	}
	if dst == nil {
		dst = &WriteInvalidation{}
	}
	dst.LiveFull = unionStrings(dst.LiveFull, src.LiveFull)
	fullSet := make(map[string]bool, len(dst.LiveFull))
	for _, b := range dst.LiveFull {
		fullSet[b] = true
		delete(dst.LivePrune, b)
	}
	for b, deps := range src.LivePrune {
		if fullSet[b] || len(deps) == 0 {
			continue
		}
		if dst.LivePrune == nil {
			dst.LivePrune = make(map[string][]string)
		}
		dst.LivePrune[b] = unionStrings(dst.LivePrune[b], deps)
	}
	if len(dst.LivePrune) == 0 {
		dst.LivePrune = nil
	}
	dst.Deferred = mergeDeferredSlots(dst.Deferred, src.Deferred)
	return dst
}

type tagFact struct {
	factKey    string
	base       string
	readDeps   []string
	originDeps []string
	borrowed   bool // true when acquired solely via `requires` (read-only borrow; cannot satisfy `consumes`)
}

func (tf tagFact) clone() tagFact {
	cp := tf
	if tf.readDeps != nil {
		cp.readDeps = append([]string(nil), tf.readDeps...)
	}
	if tf.originDeps != nil {
		cp.originDeps = append([]string(nil), tf.originDeps...)
	}
	return cp
}

func intersectTagFacts(lists [][]tagFact) []tagFact {
	if len(lists) == 0 || len(lists[0]) == 0 {
		return nil
	}
	if len(lists) == 1 {
		out := make([]tagFact, len(lists[0]))
		for i, item := range lists[0] {
			out[i] = item.clone()
		}
		return out
	}
	type mergeAcc struct {
		seenAt     int
		readDeps   []string
		originDeps []string
		borrowed   bool
	}
	byKey := make(map[string]*mergeAcc, len(lists[0]))
	for _, item := range lists[0] {
		if _, dup := byKey[item.factKey]; !dup {
			byKey[item.factKey] = &mergeAcc{seenAt: 0}
		}
	}
	for i := 1; i < len(lists); i++ {
		prev := i - 1
		matched := 0
		for _, cand := range lists[i] {
			if acc, ok := byKey[cand.factKey]; ok && acc.seenAt == prev {
				acc.seenAt = i
				if len(cand.readDeps) > 0 {
					acc.readDeps = append(acc.readDeps, cand.readDeps...)
				}
				if len(cand.originDeps) > 0 {
					acc.originDeps = append(acc.originDeps, cand.originDeps...)
				}
				if cand.borrowed {
					acc.borrowed = true
				}
				matched++
			}
		}
		if matched == 0 {
			return nil
		}
	}
	want := len(lists) - 1
	var out []tagFact
	for _, item := range lists[0] {
		acc := byKey[item.factKey]
		if acc == nil || acc.seenAt != want {
			continue
		}
		merged := item.clone()
		if len(acc.readDeps) > 0 {
			merged.readDeps = unionStrings(merged.readDeps, acc.readDeps)
		}
		if len(acc.originDeps) > 0 {
			merged.originDeps = unionStrings(merged.originDeps, acc.originDeps)
		}
		merged.borrowed = merged.borrowed || acc.borrowed
		out = append(out, merged)
	}
	return out
}

func (ec *envChecker) buildTagScopeGraph() {
	for _, entry := range ec.cp.TagOrder {
		base := TagBaseName(entry)
		td := ec.cp.TagDecls[base]
		if td == nil || len(td.ScopedUnder) == 0 {
			continue
		}
		var validParents []string
		for _, raw := range td.ScopedUnder {
			pbase := TagBaseName(raw)
			if !ec.cp.Tags[pbase] {
				ec.err(td.Pos, "E_UNKNOWN_TAG", "tag", diag.CatCodeFix, base,
					fmt.Sprintf("Declare `tag %s` at top level", pbase),
					"unknown parent tag %q in `scoped under` clause of tag %q", raw, base)
				continue
			}
			validParents = append(validParents, pbase)
		}
		if len(validParents) > 0 {
			ec.cp.TagParents[base] = unionStrings(nil, validParents)
		}
	}
	if len(ec.cp.TagParents) == 0 {
		return
	}

	// 3-color DFS cycle detection (0=unvisited, 1=visiting, 2=done)
	color := make(map[string]int, len(ec.cp.Tags))
	var stack []string
	var reportedCycle = make(map[string]bool)
	var visit func(string)
	visit = func(cur string) {
		color[cur] = 1
		stack = append(stack, cur)
		for _, p := range ec.cp.TagParents[cur] {
			switch color[p] {
			case 0:
				visit(p)
			case 1:
				start := 0
				for i := len(stack) - 1; i >= 0; i-- {
					if stack[i] == p {
						start = i
						break
					}
				}
				cycle := append([]string(nil), stack[start:]...)
				cycle = append(cycle, p)
				key := strings.Join(cycle, " -> ")
				if !reportedCycle[key] {
					reportedCycle[key] = true
					td := ec.cp.TagDecls[cur]
					pos := ast.Pos{}
					if td != nil {
						pos = td.Pos
					}
					ec.err(pos, "E_TAG_SCOPE_CYCLE", "tag", diag.CatCodeFix, cur,
						"Remove one `scoped under` edge to make the tag scope hierarchy acyclic (DAG)",
						"cyclic `scoped under` dependency detected: %s", key)
				}
			}
		}
		stack = stack[:len(stack)-1]
		color[cur] = 2
	}
	bases := make([]string, 0, len(ec.cp.TagParents))
	for b := range ec.cp.TagParents {
		bases = append(bases, b)
	}
	sort.Strings(bases)
	for _, b := range bases {
		if color[b] == 0 {
			visit(b)
		}
	}

	// Build transitive descendants map (parent -> sorted unique descendants).
	children := make(map[string][]string)
	for child, parents := range ec.cp.TagParents {
		for _, p := range parents {
			children[p] = unionStrings(children[p], []string{child})
		}
	}
	parentKeys := make([]string, 0, len(children))
	for p := range children {
		parentKeys = append(parentKeys, p)
	}
	sort.Strings(parentKeys)
	for _, root := range parentKeys {
		seen := make(map[string]bool)
		queue := append([]string(nil), children[root]...)
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			if cur == root || seen[cur] {
				continue
			}
			seen[cur] = true
			for _, nxt := range children[cur] {
				if nxt != root && !seen[nxt] {
					queue = append(queue, nxt)
				}
			}
		}
		if len(seen) > 0 {
			descs := make([]string, 0, len(seen))
			for d := range seen {
				descs = append(descs, d)
			}
			sort.Strings(descs)
			ec.cp.TagDescendants[root] = descs
		}
	}
}

func (ec *envChecker) checkTagScopeProduceContracts() {
	if len(ec.cp.TagParents) == 0 {
		return
	}
	for _, fname := range ec.cp.FuncOrder {
		fi := ec.cp.Funcs[fname]
		if fi == nil || !fi.Decl.IsFlow || len(fi.Produces) == 0 {
			continue
		}
		prodBases := make(map[string]bool, len(fi.Produces))
		for _, p := range fi.Produces {
			prodBases[TagBaseName(p)] = true
		}
		reqBases := make(map[string]bool, len(fi.Requires))
		for _, r := range fi.Requires {
			reqBases[TagBaseName(r)] = true
		}
		for _, p := range fi.Produces {
			cbase := TagBaseName(p)
			parents := ec.cp.TagParents[cbase]
			if len(parents) == 0 {
				continue
			}
			for _, parent := range parents {
				if prodBases[parent] {
					continue
				}
				if !reqBases[parent] {
					ec.err(fi.Decl.Pos, "E_TAG_SCOPE_PARENT_MISSING", "tag", diag.CatContractChange, fi.Decl.Name,
						fmt.Sprintf("Add `requires %s` (or `produces %s`) to flow %q", parent, parent, fi.Decl.Name),
						"flow %q produces scoped tag %q without keeping direct parent tag %q live via `requires` or `produces`",
						fi.Decl.Name, cbase, parent)
					continue
				}
				parentReads := ec.cp.AllProducerReads(parent)
				if len(parentReads) == 0 || len(fi.Writes) == 0 {
					continue
				}
				for _, w := range fi.Writes {
					ws, wk := splitCap(w)
					if capsOverlap(ws, []string{wk}, parentReads) {
						ec.err(fi.Decl.Pos, "E_TAG_SCOPE_PARENT_MISSING", "tag", diag.CatContractChange, fi.Decl.Name,
							fmt.Sprintf("Re-issue %s via `produces %s` or remove overlapping `write %s` from flow %q", parent, parent, w, fi.Decl.Name),
							"flow %q produces scoped tag %q, but `write %s` can invalidate direct parent tag %q without re-producing it",
							fi.Decl.Name, cbase, w, parent)
						break
					}
				}
			}
		}
	}
}

func (ec *envChecker) checkTagProvesContracts() {
	for _, entry := range ec.cp.TagOrder {
		base := TagBaseName(entry)
		td := ec.cp.TagDecls[base]
		if td == nil || td.Proves == nil {
			continue
		}
		paramTypes := make(map[string]*types.Type, len(td.Params))
		pts := ec.cp.TagParamTypes[base]
		for i, tp := range td.Params {
			var t *types.Type
			if i < len(pts) && pts[i] != nil {
				t = pts[i]
			} else if tp.Type != nil {
				t = ec.resolveTypeRef(tp.Type, fmt.Sprintf("__tag_%s_%s", base, tp.Name))
			}
			paramTypes[tp.Name] = t
		}
		readSet := make(map[string]bool)
		rt := ec.checkTagProvesExpr(td, td.Proves, paramTypes, readSet)
		if rt != nil && rt.Kind != types.KInvalid && rt.PrimitiveKind() != types.KBool {
			ec.err(td.Proves.GetPos(), "E_TAG_PROOF_TYPE", "tag", diag.CatCodeFix, td.Name,
				"Ensure the `proves (...)` expression evaluates to bool",
				"tag %q `proves` expression has type %s, expected bool", td.Name, rt.String())
		}
		var reads []string
		for r := range readSet {
			reads = append(reads, r)
		}
		sort.Strings(reads)
		ec.cp.TagProves[base] = td.Proves
		ec.cp.TagProvesText[base] = ast.FormatExpr(td.Proves)
		ec.cp.TagProvesReads[base] = reads
	}
	for _, fname := range ec.cp.FuncOrder {
		fi := ec.cp.Funcs[fname]
		if fi == nil || !fi.Decl.IsFlow {
			continue
		}
		for _, prod := range fi.Produces {
			base := TagBaseName(prod)
			for _, reqCap := range ec.cp.TagProvesReads[base] {
				sn, kp, _ := strings.Cut(reqCap, ".")
				if !capCovers(fi.Reads, sn, kp) {
					ec.err(fi.Decl.Pos, "E_TAG_PROOF_UNREAD", "capability", diag.CatContractChange, fi.Decl.Name,
						fmt.Sprintf("Add `read %s` to flow %q", reqCap, fi.Decl.Name),
						"flow %q produces tag %q whose `proves` predicate reads %s without declaring `read %s`",
						fi.Decl.Name, base, reqCap, reqCap)
				}
			}
		}
	}
}

func (ec *envChecker) checkTagProvesExpr(td *ast.TagDecl, e ast.Expr, paramTypes map[string]*types.Type, readSet map[string]bool) *types.Type {
	if e == nil {
		return types.TInvalid
	}
	switch x := e.(type) {
	case *ast.LitExpr:
		switch x.Lit.Kind {
		case ast.LitBool:
			return types.TBool
		case ast.LitInt:
			if x.Lit.Raw != "" {
				bi, ok := new(big.Int).SetString(x.Lit.Raw, 10)
				if !ok || !bi.IsInt64() {
					ec.err(x.Lit.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, td.Name,
						fmt.Sprintf("Keep integer constants within %d..%d", math.MinInt64, math.MaxInt64),
						"integer literal %s overflows int64 in tag %q `proves` clause", x.Lit.Raw, td.Name)
					return types.TInvalid
				}
			}
			return types.TInt
		case ast.LitFloat:
			return types.TFloat
		case ast.LitString:
			return types.TString
		default:
			ec.err(x.GetPos(), "E_TAG_PROOF_EXPR", "tag", diag.CatCodeFix, td.Name, "", "unsupported literal in tag %q `proves` clause", td.Name)
			return types.TInvalid
		}
	case *ast.IdentExpr:
		if pt, isParam := paramTypes[x.Name]; isParam {
			if pt == nil {
				ec.err(x.Pos, "E_TAG_PROOF_PARAM_TYPE", "tag", diag.CatCodeFix, td.Name,
					fmt.Sprintf("Annotate parameter %q with an explicit type in `tag %s(...)`", x.Name, td.Name),
					"untyped tag parameter %q cannot be used inside `proves (...)` of tag %q", x.Name, td.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = pt
			return pt
		}
		if ci, isConst := ec.cp.Consts[x.Name]; isConst {
			if ci.Type == nil {
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = ci.Type
			return ci.Type
		}
		ec.err(x.Pos, "E_UNDEF", "tag", diag.CatCodeFix, td.Name,
			"Reference only declared tag parameters, top-level constants, or Schema.key fields in `proves (...)`",
			"undefined identifier %q in tag %q `proves` expression", x.Name, td.Name)
		return types.TInvalid
	case *ast.FieldExpr:
		parts, ok := ast.FlattenFieldChain(x)
		if !ok || len(parts) < 2 {
			ec.err(x.Pos, "E_TAG_PROOF_EXPR", "tag", diag.CatCodeFix, td.Name, "", "invalid field access in tag %q `proves` clause", td.Name)
			return types.TInvalid
		}
		sc, isSchema := ec.cp.Schemas[parts[0]]
		if !isSchema {
			ec.err(x.Pos, "E_UNDEF", "tag", diag.CatCodeFix, td.Name, "", "unknown schema %q in tag %q `proves` clause", parts[0], td.Name)
			return types.TInvalid
		}
		keyPath := strings.Join(parts[1:], ".")
		fld, exists := sc.FieldMap[keyPath]
		if !exists {
			ec.err(x.Pos, "E_UNKNOWN_FIELD", "tag", diag.CatCodeFix, td.Name, "", "unknown schema field %s.%s in tag %q `proves` clause", sc.Name, keyPath, td.Name)
			return types.TInvalid
		}
		if fld.Optional {
			ec.err(x.Pos, "E_TAG_PROOF_EXPR", "tag", diag.CatCodeFix, td.Name, "", "optional schema field %s.%s is not supported directly in `proves (...)`", sc.Name, keyPath)
			return types.TInvalid
		}
		readSet[sc.Name+"."+keyPath] = true
		ec.cp.ExprTypes[x] = fld.Type
		return fld.Type
	case *ast.UnaryExpr:
		it := ec.checkTagProvesExpr(td, x.X, paramTypes, readSet)
		if it.Kind == types.KInvalid {
			return types.TInvalid
		}
		if x.Op == "!" && it.PrimitiveKind() == types.KBool {
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		}
		if x.Op == "-" && it.PrimitiveKind() == types.KInt {
			if lit, ok := x.X.(*ast.LitExpr); ok && lit.Lit.Kind == ast.LitInt && lit.Lit.Int == math.MinInt64 {
				ec.err(x.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, td.Name,
					fmt.Sprintf("Keep integer constants within %d..%d", math.MinInt64, math.MaxInt64),
					"negation of %d overflows int64 in tag %q `proves` clause", lit.Lit.Int, td.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TInt
			return types.TInt
		}
		ec.err(x.Pos, "E_TAG_PROOF_TYPE", "tag", diag.CatCodeFix, td.Name, "", "invalid unary operator %q on %s in tag %q `proves` clause", x.Op, it.String(), td.Name)
		return types.TInvalid
	case *ast.BinaryExpr:
		lt := ec.checkTagProvesExpr(td, x.X, paramTypes, readSet)
		rt := ec.checkTagProvesExpr(td, x.Y, paramTypes, readSet)
		if lt.Kind == types.KInvalid || rt.Kind == types.KInvalid {
			return types.TInvalid
		}
		lpk, rpk := lt.PrimitiveKind(), rt.PrimitiveKind()
		switch x.Op {
		case "&&", "||", "=>":
			if lpk != types.KBool || rpk != types.KBool {
				ec.err(x.Pos, "E_TAG_PROOF_TYPE", "tag", diag.CatCodeFix, td.Name, "", "operator %q requires bool operands in tag %q `proves` clause", x.Op, td.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		case "==", "!=":
			if !isComparableType(lt) || !isComparableType(rt) || (!types.Equal(lt, rt) && !isNamedBaseScalarCompat(lt, rt)) {
				ec.err(x.Pos, "E_TAG_PROOF_TYPE", "tag", diag.CatCodeFix, td.Name, "", "cannot compare %s and %s in tag %q `proves` clause", lt.String(), rt.String(), td.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		case "<", "<=", ">", ">=":
			if lpk != types.KInt || rpk != types.KInt {
				ec.err(x.Pos, "E_TAG_PROOF_TYPE", "tag", diag.CatCodeFix, td.Name, "", "ordering operator %q requires int operands in tag %q `proves` clause", x.Op, td.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		case "+", "-", "*", "/", "%":
			if lpk != types.KInt || rpk != types.KInt {
				ec.err(x.Pos, "E_TAG_PROOF_TYPE", "tag", diag.CatCodeFix, td.Name, "", "arithmetic operator %q requires int operands in tag %q `proves` clause", x.Op, td.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TInt
			return types.TInt
		}
		ec.err(x.Pos, "E_TAG_PROOF_EXPR", "tag", diag.CatCodeFix, td.Name, "", "unsupported operator %q in tag %q `proves` clause", x.Op, td.Name)
		return types.TInvalid
	default:
		ec.err(e.GetPos(), "E_TAG_PROOF_EXPR", "tag", diag.CatCodeFix, td.Name, "", "unsupported expression in tag %q `proves` clause", td.Name)
		return types.TInvalid
	}
}

func (ec *envChecker) checkInvariantDecls() {
	for _, name := range ec.cp.InvariantOrder {
		info := ec.cp.Invariants[name]
		if info == nil || info.Decl == nil || info.Decl.Expr == nil {
			continue
		}
		d := info.Decl
		oldSet := make(map[string]bool)
		newSet := make(map[string]bool)
		schemaSet := make(map[string]bool)
		t := ec.checkInvariantExpr(d, d.Expr, oldSet, newSet, schemaSet)
		if t != nil && t.Kind != types.KInvalid && t.PrimitiveKind() != types.KBool {
			ec.err(d.Expr.GetPos(), "E_INVARIANT_TYPE", "invariant", diag.CatCodeFix, d.Name,
				"Ensure the `invariant` expression evaluates to bool",
				"invariant %q expression has type %s, expected bool", d.Name, t.String())
		}
		exprText := ec.formatContractExpr(d.Expr)
		if t != nil && t.Kind != types.KInvalid {
			if _, _, err := rt.ExtractTwoStateRefs(exprText); err != nil {
				ec.err(d.Expr.GetPos(), "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name,
					"Use only old(Schema.key), new(Schema.key), literals, top-level constants, comparisons, arithmetic, &&, ||, !, and =>",
					"invariant %q cannot be evaluated at runtime: %v", d.Name, err)
			}
		}
		info.ExprText = exprText
		for s := range schemaSet {
			info.Schemas = append(info.Schemas, s)
		}
		for k := range oldSet {
			info.OldReads = append(info.OldReads, k)
		}
		for k := range newSet {
			info.NewReads = append(info.NewReads, k)
		}
		sort.Strings(info.Schemas)
		sort.Strings(info.OldReads)
		sort.Strings(info.NewReads)
	}
}

func (ec *envChecker) checkInvariantExpr(d *ast.InvariantDecl, e ast.Expr, oldSet, newSet, schemaSet map[string]bool) *types.Type {
	if e == nil {
		return types.TInvalid
	}
	switch x := e.(type) {
	case *ast.LitExpr:
		switch x.Lit.Kind {
		case ast.LitBool:
			return types.TBool
		case ast.LitInt:
			if x.Lit.Raw != "" {
				bi, ok := new(big.Int).SetString(x.Lit.Raw, 10)
				if !ok || !bi.IsInt64() {
					ec.err(x.Lit.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, d.Name,
						fmt.Sprintf("Keep integer constants within %d..%d", math.MinInt64, math.MaxInt64),
						"integer literal %s overflows int64 in invariant %q", x.Lit.Raw, d.Name)
					return types.TInvalid
				}
			}
			return types.TInt
		case ast.LitFloat:
			return types.TFloat
		case ast.LitString:
			return types.TString
		default:
			ec.err(x.GetPos(), "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name, "", "unsupported literal in invariant %q", d.Name)
			return types.TInvalid
		}
	case *ast.IdentExpr:
		if x.Name == "null" || x.Name == "None" {
			return &types.Type{Kind: types.KOption}
		}
		if ci, isConst := ec.cp.Consts[x.Name]; isConst {
			if ci.Type == nil {
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = ci.Type
			return ci.Type
		}
		ec.err(x.Pos, "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name,
			"Use old(Schema.key), new(Schema.key), null/None, or top-level constants inside `invariant`",
			"bare identifier %q is not permitted inside invariant %q", x.Name, d.Name)
		return types.TInvalid
	case *ast.FieldExpr:
		ec.err(x.Pos, "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name,
			"Wrap schema field references in old(Schema.key) or new(Schema.key)",
			"unqualified field reference %q in invariant %q must use old(...) or new(...)", ast.FormatExpr(x), d.Name)
		return types.TInvalid
	case *ast.CallExpr:
		fid, ok := x.Fun.(*ast.IdentExpr)
		if !ok || (fid.Name != "old" && fid.Name != "new") {
			ec.err(x.Pos, "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name,
				"Only old(Schema.key) and new(Schema.key) calls are allowed inside `invariant`",
				"unsupported call %q in invariant %q", ast.FormatExpr(x.Fun), d.Name)
			return types.TInvalid
		}
		if len(x.Args) != 1 {
			ec.err(x.Pos, "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name,
				fmt.Sprintf("Pass exactly one Schema.key argument to %s(...)", fid.Name),
				"%s(...) expects 1 argument in invariant %q, got %d", fid.Name, d.Name, len(x.Args))
			return types.TInvalid
		}
		parts, ok := ast.FlattenFieldChain(x.Args[0])
		if !ok || len(parts) < 2 {
			ec.err(x.Args[0].GetPos(), "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name,
				fmt.Sprintf("Pass a declared Schema.key field path to %s(...)", fid.Name),
				"argument to %s(...) in invariant %q must be Schema.key", fid.Name, d.Name)
			return types.TInvalid
		}
		sc, isSchema := ec.cp.Schemas[parts[0]]
		if !isSchema {
			ec.err(x.Args[0].GetPos(), "E_UNKNOWN_SCHEMA", "invariant", diag.CatCodeFix, d.Name, "",
				"unknown schema %q in invariant %q", parts[0], d.Name)
			return types.TInvalid
		}
		keyPath := strings.Join(parts[1:], ".")
		fld, exists := sc.FieldMap[keyPath]
		if !exists {
			ec.err(x.Args[0].GetPos(), "E_UNKNOWN_FIELD", "invariant", diag.CatCodeFix, d.Name, "",
				"unknown schema field %s.%s in invariant %q", sc.Name, keyPath, d.Name)
			return types.TInvalid
		}
		ref := sc.Name + "." + keyPath
		schemaSet[sc.Name] = true
		if fid.Name == "old" {
			oldSet[ref] = true
		} else {
			newSet[ref] = true
		}
		ec.cp.ExprTypes[x] = fld.Type
		return fld.Type
	case *ast.UnaryExpr:
		it := ec.checkInvariantExpr(d, x.X, oldSet, newSet, schemaSet)
		if it.Kind == types.KInvalid {
			return types.TInvalid
		}
		if x.Op == "!" && it.PrimitiveKind() == types.KBool {
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		}
		if x.Op == "-" && (it.PrimitiveKind() == types.KInt || it.PrimitiveKind() == types.KFloat) {
			if it.PrimitiveKind() == types.KInt {
				if lit, ok := x.X.(*ast.LitExpr); ok && lit.Lit.Kind == ast.LitInt && lit.Lit.Int == math.MinInt64 {
					ec.err(x.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, d.Name, "",
						"negation of %d overflows int64 in invariant %q", lit.Lit.Int, d.Name)
					return types.TInvalid
				}
				ec.cp.ExprTypes[x] = types.TInt
				return types.TInt
			}
			ec.cp.ExprTypes[x] = types.TFloat
			return types.TFloat
		}
		ec.err(x.Pos, "E_INVARIANT_TYPE", "invariant", diag.CatCodeFix, d.Name, "",
			"invalid unary operator %q on %s in invariant %q", x.Op, it.String(), d.Name)
		return types.TInvalid
	case *ast.BinaryExpr:
		lt := ec.checkInvariantExpr(d, x.X, oldSet, newSet, schemaSet)
		rtT := ec.checkInvariantExpr(d, x.Y, oldSet, newSet, schemaSet)
		if lt.Kind == types.KInvalid || rtT.Kind == types.KInvalid {
			return types.TInvalid
		}
		lpk, rpk := lt.PrimitiveKind(), rtT.PrimitiveKind()
		switch x.Op {
		case "&&", "||", "=>":
			if lpk != types.KBool || rpk != types.KBool {
				ec.err(x.Pos, "E_INVARIANT_TYPE", "invariant", diag.CatCodeFix, d.Name, "",
					"operator %q requires bool operands in invariant %q", x.Op, d.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		case "==", "!=":
			if (lt.Kind == types.KOption && rtT.Kind == types.KOption && (lt.Elem == nil || rtT.Elem == nil)) ||
				(lt.Kind == types.KOption && lt.Elem != nil && (types.Equal(lt.Elem, rtT) || isNamedBaseScalarCompat(lt.Elem, rtT))) ||
				(rtT.Kind == types.KOption && rtT.Elem != nil && (types.Equal(rtT.Elem, lt) || isNamedBaseScalarCompat(rtT.Elem, lt))) {
				ec.cp.ExprTypes[x] = types.TBool
				return types.TBool
			}
			if !isComparableType(lt) || !isComparableType(rtT) || (!types.Equal(lt, rtT) && !isNamedBaseScalarCompat(lt, rtT)) {
				ec.err(x.Pos, "E_INVARIANT_TYPE", "invariant", diag.CatCodeFix, d.Name, "",
					"cannot compare %s and %s in invariant %q", lt.String(), rtT.String(), d.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		case "<", "<=", ">", ">=":
			if (lpk != types.KInt && lpk != types.KFloat) || (rpk != types.KInt && rpk != types.KFloat) {
				ec.err(x.Pos, "E_INVARIANT_TYPE", "invariant", diag.CatCodeFix, d.Name, "",
					"ordering operator %q requires numeric operands in invariant %q", x.Op, d.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TBool
			return types.TBool
		case "+", "-", "*", "/":
			if (lpk != types.KInt && lpk != types.KFloat) || (rpk != types.KInt && rpk != types.KFloat) {
				ec.err(x.Pos, "E_INVARIANT_TYPE", "invariant", diag.CatCodeFix, d.Name, "",
					"arithmetic operator %q requires numeric operands in invariant %q", x.Op, d.Name)
				return types.TInvalid
			}
			if lpk == types.KFloat || rpk == types.KFloat {
				ec.cp.ExprTypes[x] = types.TFloat
				return types.TFloat
			}
			ec.cp.ExprTypes[x] = types.TInt
			return types.TInt
		case "%":
			if lpk != types.KInt || rpk != types.KInt {
				ec.err(x.Pos, "E_INVARIANT_TYPE", "invariant", diag.CatCodeFix, d.Name, "",
					"modulo operator requires int operands in invariant %q", d.Name)
				return types.TInvalid
			}
			ec.cp.ExprTypes[x] = types.TInt
			return types.TInt
		}
		ec.err(x.Pos, "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name, "",
			"unsupported operator %q in invariant %q", x.Op, d.Name)
		return types.TInvalid
	default:
		ec.err(e.GetPos(), "E_INVARIANT_EXPR", "invariant", diag.CatCodeFix, d.Name, "",
			"unsupported expression in invariant %q", d.Name)
		return types.TInvalid
	}
}

func (ec *envChecker) formatContractExpr(e ast.Expr) string {
	return ast.FormatExpr(ec.inlineContractConsts(e))
}

func (ec *envChecker) inlineContractConsts(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	switch x := e.(type) {
	case *ast.IdentExpr:
		if x.Name == "None" {
			return &ast.IdentExpr{Pos: x.Pos, Name: "null"}
		}
		if ci, ok := ec.cp.Consts[x.Name]; ok && ci.Value != nil {
			cv := ci.Value
			lit := ast.Literal{Pos: x.Pos, Kind: cv.Kind, Str: cv.Str, Int: cv.Int, Float: cv.Float, Bool: cv.Bool}
			switch cv.Kind {
			case ast.LitInt:
				lit.Raw = strconv.FormatInt(cv.Int, 10)
			case ast.LitFloat:
				lit.Raw = strconv.FormatFloat(cv.Float, 'g', -1, 64)
			case ast.LitString:
				lit.Raw = strconv.Quote(cv.Str)
			case ast.LitBool:
				lit.Raw = strconv.FormatBool(cv.Bool)
			}
			return &ast.LitExpr{Lit: lit}
		}
		return x
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Pos: x.Pos, Op: x.Op, X: ec.inlineContractConsts(x.X)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Pos: x.Pos, Op: x.Op, X: ec.inlineContractConsts(x.X), Y: ec.inlineContractConsts(x.Y)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(x.Args))
		for i, a := range x.Args {
			args[i] = ec.inlineContractConsts(a)
		}
		return &ast.CallExpr{Pos: x.Pos, Fun: x.Fun, Args: args}
	default:
		return e
	}
}

func capsOverlap(writeSchema string, writeKeys []string, readDeps []string) bool {
	if len(readDeps) == 0 || len(writeKeys) == 0 {
		return false
	}
	for _, rd := range readDeps {
		rs, rk := splitCap(rd)
		if rs != writeSchema {
			continue
		}
		rk = strings.TrimRight(rk, ".")
		if rk == "" {
			return true
		}
		for _, wk := range writeKeys {
			wk = strings.TrimRight(wk, ".")
			if wk == "" || wk == rk || strings.HasPrefix(wk, rk+".") || strings.HasPrefix(rk, wk+".") {
				return true
			}
		}
	}
	return false
}

func (ec *envChecker) addFuncDeferredTag(fnName string, slot DeferredTagSlot) {
	ec.cp.FuncDeferredTags[fnName] = mergeDeferredSlots(ec.cp.FuncDeferredTags[fnName], []DeferredTagSlot{slot})
}

func (ec *envChecker) addCallClearedDeferred(call *ast.CallExpr, slots []DeferredTagSlot) {
	ec.cp.CallClearedDeferred[call] = mergeDeferredSlots(ec.cp.CallClearedDeferred[call], slots)
}

func (ec *envChecker) recordEmitInvalidation(em *ast.EmitStmt, winv *WriteInvalidation) {
	if winv.Empty() {
		return
	}
	ec.cp.EmitWriteInvalidations[em] = mergeWriteInvalidation(ec.cp.EmitWriteInvalidations[em], winv)
	if live := winv.LiveBases(); len(live) > 0 {
		ec.cp.EmitInvalidatedTags[em] = unionStrings(ec.cp.EmitInvalidatedTags[em], live)
	}
}

func (ec *envChecker) recordCallInvalidation(call *ast.CallExpr, winv *WriteInvalidation) {
	if winv.Empty() {
		return
	}
	ec.cp.CallWriteInvalidations[call] = mergeWriteInvalidation(ec.cp.CallWriteInvalidations[call], winv)
	if live := winv.LiveBases(); len(live) > 0 {
		ec.cp.CallInvalidatedTags[call] = unionStrings(ec.cp.CallInvalidatedTags[call], live)
	}
}

func (ec *envChecker) funcHasNonOverlappingProducer(base, writeSchema string, writeKeys []string) bool {
	if ec.curFn == nil || ec.curFn.Decl == nil || ec.curFn.Decl.Body == nil {
		return false
	}
	found := false
	var walkBlock func(*ast.BlockStmt)
	var walkExpr func(ast.Expr)
	walkExpr = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch x := e.(type) {
		case *ast.CallExpr:
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if fi, ok := ec.cp.Funcs[id.Name]; ok && fi.Decl.IsFlow {
					for _, p := range fi.Produces {
						if TagBaseName(p) == base && !capsOverlap(writeSchema, writeKeys, fi.Reads) {
							found = true
							return
						}
					}
				}
			}
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
			}
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ast.WithExpr:
			walkExpr(x.Base)
			for _, u := range x.Updates {
				walkExpr(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkExpr(en.Key)
				walkExpr(en.Value)
			}
		case *ast.TryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.MatchExpr:
			walkExpr(x.Subject)
			for _, arm := range x.Arms {
				walkBlock(arm.Body)
				walkExpr(arm.Expr)
			}
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil || found {
			return
		}
		for _, st := range b.Stmts {
			switch x := st.(type) {
			case *ast.EmitStmt:
				walkExpr(x.KeyExp)
				walkExpr(x.Value)
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			case *ast.BlockStmt:
				walkBlock(x)
			case *ast.IfStmt:
				for _, br := range x.Branches {
					walkExpr(br.Cond)
					walkBlock(br.Body)
				}
				walkBlock(x.Else)
			case *ast.ForInStmt:
				walkExpr(x.Iter)
				walkBlock(x.Body)
			case *ast.WhileStmt:
				walkExpr(x.Cond)
				walkBlock(x.Body)
			}
		}
	}
	walkBlock(ec.curFn.Decl.Body)
	return found
}

func (ec *envChecker) invalidateTagsForWrite(sc *scope, writeSchema string, writeKeys []string, label string, inLoopProbe bool) *WriteInvalidation {
	if len(writeKeys) == 0 {
		return nil
	}
	var winv WriteInvalidation
	liveHit := make(map[string]bool)
	liveHitDeps := make(map[string][]string)
	survivingLive := make(map[string]bool)
	for fk, tf := range sc.tags {
		if capsOverlap(writeSchema, writeKeys, tf.readDeps) {
			delete(sc.tags, fk)
			sc.invalidated[tf.base] = label
			liveHit[tf.base] = true
			liveHitDeps[tf.base] = unionStrings(liveHitDeps[tf.base], tf.originDeps)
		} else {
			survivingLive[tf.base] = true
		}
	}
	hitBases := make([]string, 0, len(liveHit))
	for b := range liveHit {
		hitBases = append(hitBases, b)
	}
	sort.Strings(hitBases)
	for _, base := range hitBases {
		usePrune := ec.cp.TagParams[base] != "" && (survivingLive[base] || ((inLoopProbe || ec.inLoop > 0) && ec.funcHasNonOverlappingProducer(base, writeSchema, writeKeys)))
		if usePrune {
			var pruneDeps []string
			for _, dep := range liveHitDeps[base] {
				if dep != "" && capsOverlap(writeSchema, writeKeys, strings.Split(dep, ",")) {
					pruneDeps = append(pruneDeps, dep)
				}
			}
			if len(pruneDeps) > 0 {
				if winv.LivePrune == nil {
					winv.LivePrune = make(map[string][]string)
				}
				sort.Strings(pruneDeps)
				winv.LivePrune[base] = pruneDeps
				continue
			}
		}
		winv.LiveFull = append(winv.LiveFull, base)
	}
	for name, s := range sc.vars {
		if len(s.okTags) == 0 {
			continue
		}
		var kept []tagFact
		changed := false
		for _, tf := range s.okTags {
			if capsOverlap(writeSchema, writeKeys, tf.readDeps) {
				changed = true
				sc.invalidated[tf.base] = label
				if s.id > 0 {
					winv.Deferred = appendDeferredSlot(winv.Deferred, DeferredTagSlot{SymID: s.id, VarName: name, Base: tf.base})
				}
			} else {
				kept = append(kept, tf)
			}
		}
		if changed {
			s.okTags = kept
			sc.vars[name] = s
		}
	}
	if winv.Empty() {
		return nil
	}
	winv.Deferred = mergeDeferredSlots(nil, winv.Deferred)
	var hitParents []string
	hitParents = append(hitParents, winv.LiveFull...)
	for b, deps := range winv.LivePrune {
		if len(deps) > 0 {
			hitParents = append(hitParents, b)
		}
	}
	for _, slot := range winv.Deferred {
		hitParents = append(hitParents, slot.Base)
	}
	if len(hitParents) > 0 {
		casc := ec.cascadeInvalidateDependents(sc, unionStrings(nil, hitParents), func(parent string) string {
			return fmt.Sprintf("parent tag %q was invalidated by writing %s", parent, label)
		}, nil)
		return mergeWriteInvalidation(&winv, casc)
	}
	return &winv
}

// DescendantsOf returns the sorted transitive dependent tag bases scoped under base.
func (cp *CheckedProgram) DescendantsOf(base string) []string {
	if cp == nil || base == "" || len(cp.TagDescendants) == 0 {
		return nil
	}
	return cp.TagDescendants[base]
}

// DescendantsOfAll returns the sorted unique union of transitive dependent tag bases scoped under any tag in bases.
func (cp *CheckedProgram) DescendantsOfAll(bases []string) []string {
	if cp == nil || len(bases) == 0 || len(cp.TagDescendants) == 0 {
		return nil
	}
	var out []string
	for _, b := range bases {
		if descs := cp.TagDescendants[b]; len(descs) > 0 {
			out = unionStrings(out, descs)
		}
	}
	return out
}

func (ec *envChecker) cascadeInvalidateDependents(sc *scope, parentBases []string, reasonFor func(parent string) string, skipBases map[string]bool) *WriteInvalidation {
	if len(parentBases) == 0 || len(ec.cp.TagDescendants) == 0 {
		return nil
	}
	descToParent := make(map[string]string)
	for _, p := range parentBases {
		for _, d := range ec.cp.TagDescendants[p] {
			if skipBases[d] {
				continue
			}
			if _, exists := descToParent[d]; !exists {
				descToParent[d] = p
			}
		}
	}
	if len(descToParent) == 0 {
		return nil
	}
	var winv WriteInvalidation
	liveHit := make(map[string]bool)
	for fk, tf := range sc.tags {
		p, ok := descToParent[tf.base]
		if !ok {
			continue
		}
		delete(sc.tags, fk)
		if reasonFor != nil {
			sc.invalidated[tf.base] = reasonFor(p)
		}
		liveHit[tf.base] = true
	}
	for b := range liveHit {
		winv.LiveFull = append(winv.LiveFull, b)
	}
	sort.Strings(winv.LiveFull)
	for name, s := range sc.vars {
		if len(s.okTags) == 0 {
			continue
		}
		var kept []tagFact
		changed := false
		for _, tf := range s.okTags {
			if p, ok := descToParent[tf.base]; ok {
				changed = true
				if reasonFor != nil {
					sc.invalidated[tf.base] = reasonFor(p)
				}
				if s.id > 0 {
					winv.Deferred = appendDeferredSlot(winv.Deferred, DeferredTagSlot{SymID: s.id, VarName: name, Base: tf.base})
				}
			} else {
				kept = append(kept, tf)
			}
		}
		if changed {
			s.okTags = kept
			sc.vars[name] = s
		}
	}
	if winv.Empty() {
		return nil
	}
	winv.Deferred = mergeDeferredSlots(nil, winv.Deferred)
	return &winv
}

// AllProducerReads returns the sorted transitive union of read capabilities across all
// flows that produce base and their prerequisite tag producers.
func (cp *CheckedProgram) AllProducerReads(base string) []string {
	visited := make(map[string]bool)
	var collect func(b string) []string
	collect = func(b string) []string {
		if b == "" || visited[b] {
			return nil
		}
		visited[b] = true
		var reads []string
		for _, name := range cp.FuncOrder {
			fi := cp.Funcs[name]
			producesBase := false
			for _, p := range fi.Produces {
				if TagBaseName(p) == b {
					producesBase = true
					break
				}
			}
			if !producesBase {
				continue
			}
			reads = unionStrings(reads, fi.Reads)
			for _, req := range fi.Requires {
				reads = unionStrings(reads, collect(TagBaseName(req)))
			}
			for _, cons := range fi.Consumes {
				reads = unionStrings(reads, collect(TagBaseName(cons)))
			}
		}
		return reads
	}
	return collect(base)
}

func (ec *envChecker) allProducerReads(base string) []string {
	return ec.cp.AllProducerReads(base)
}

func hasAnyFactForBase(tags map[string]tagFact, base string) bool {
	for _, tf := range tags {
		if tf.base == base {
			return true
		}
	}
	return false
}

func (ec *envChecker) producersOf(tag string) []string {
	wantBase := TagBaseName(tag)
	var out []string
	for _, name := range ec.cp.FuncOrder {
		for _, p := range ec.cp.Funcs[name].Produces {
			if TagBaseName(p) == wantBase {
				out = append(out, name)
			}
		}
	}
	sort.Strings(out)
	return out
}

func clearPendingOkTags(sc *scope, varName, valKey string) {
	for k, v := range sc.vars {
		if k == varName || (valKey != "" && v.valKey == valKey) {
			if len(v.okTags) > 0 {
				v.okTags = nil
				sc.vars[k] = v
			}
		}
	}
}

func stripOverwrittenOkTags(sc *scope, facts []tagFact, skipSymID int) []DeferredTagSlot {
	if len(facts) == 0 {
		return nil
	}
	var stripped []DeferredTagSlot
	for name, v := range sc.vars {
		if (skipSymID > 0 && v.id == skipSymID) || len(v.okTags) == 0 {
			continue
		}
		var kept []tagFact
		changed := false
		for _, existing := range v.okTags {
			overwritten := false
			for _, nf := range facts {
				if existing.factKey == nf.factKey || (existing.base == nf.base && existing.factKey == existing.base && nf.factKey == nf.base) {
					overwritten = true
					break
				}
			}
			if overwritten {
				changed = true
				if v.id > 0 {
					stripped = appendDeferredSlot(stripped, DeferredTagSlot{SymID: v.id, VarName: name, Base: existing.base})
				}
			} else {
				kept = append(kept, existing)
			}
		}
		if changed {
			v.okTags = kept
			sc.vars[name] = v
		}
	}
	return mergeDeferredSlots(nil, stripped)
}

func matchSubjectIdent(subj ast.Expr, sc *scope) (string, string) {
	if id, ok := subj.(*ast.IdentExpr); ok {
		if s, exists := sc.vars[id.Name]; exists && len(s.okTags) > 0 {
			return id.Name, s.valKey
		}
	}
	return "", ""
}
