package puritycore

import (
	"go/ast"
	"go/token"
	"go/types"
	"sort"
)

func (fa *funcAnalyzer) exprParamOrigins(e ast.Expr) map[int]bool {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return fa.exprParamOrigins(x.X)
	case *ast.Ident:
		if v, ok := fa.lp.info.Uses[x].(*types.Var); ok {
			if idx, isP := fa.paramIndex[v]; isP {
				if m, ok := fa.varAliasParam[v]; ok {
					return copyIntSet(m)
				}
				return map[int]bool{idx: true}
			}
			if m, ok := fa.varAliasParam[v]; ok {
				return copyIntSet(m)
			}
		}
	case *ast.SliceExpr:
		return fa.exprParamOrigins(x.X)
	case *ast.IndexExpr:
		return fa.exprParamOrigins(x.X)
	case *ast.SelectorExpr:
		return fa.exprParamOrigins(x.X)
	case *ast.StarExpr:
		return fa.exprParamOrigins(x.X)
	case *ast.TypeAssertExpr:
		return fa.exprParamOrigins(x.X)
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return fa.exprParamOrigins(x.X)
		}
	case *ast.CompositeLit:
		var merged map[int]bool
		for _, elt := range x.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				merged = mergeIntSets(merged, fa.exprParamOrigins(kv.Key))
				merged = mergeIntSets(merged, fa.exprParamOrigins(kv.Value))
			} else {
				merged = mergeIntSets(merged, fa.exprParamOrigins(elt))
			}
		}
		return merged
	case *ast.CallExpr:
		// String-to-[]byte conversion and make allocate fresh storage; Go 1.26 new(expr) preserves expr's origin.
		if tv, ok := fa.lp.info.Types[x.Fun]; ok && tv.IsType() {
			if len(x.Args) == 1 {
				if st, isSlice := tv.Type.Underlying().(*types.Slice); isSlice {
					if bt, isBasic := st.Elem().Underlying().(*types.Basic); isBasic && bt.Kind() == types.Uint8 {
						if argTV, ok := fa.lp.info.Types[x.Args[0]]; ok {
							if ab, ok := argTV.Type.Underlying().(*types.Basic); ok && (ab.Info()&types.IsString != 0) {
								return nil
							}
						}
					}
				}
				return fa.exprParamOrigins(x.Args[0])
			}
		}
		if id, ok := x.Fun.(*ast.Ident); ok {
			if b, isB := fa.lp.info.Uses[id].(*types.Builtin); isB {
				switch b.Name() {
				case "make":
					return nil
				case "new":
					if len(x.Args) == 1 {
						if tv, ok := fa.lp.info.Types[x.Args[0]]; ok && tv.IsValue() {
							return fa.exprParamOrigins(x.Args[0])
						}
					}
					return nil
				case "append":
					var merged map[int]bool
					if len(x.Args) > 0 && !appendCreatesFreshSlice(x) {
						merged = mergeIntSets(merged, fa.exprParamOrigins(x.Args[0]))
					}
					for i := 1; i < len(x.Args); i++ {
						if isPointerOrRef(fa.lp.info.TypeOf(x.Args[i])) {
							merged = mergeIntSets(merged, fa.exprParamOrigins(x.Args[i]))
						}
					}
					return merged
				}
			}
		}
		if isPointerOrRefOrTuple(fa.lp.info.TypeOf(x)) {
			var merged map[int]bool
			if sel := unwrapSelectorOnly(x.Fun); sel != nil {
				if tsel := fa.lp.info.Selections[sel]; tsel != nil && tsel.Kind() != types.MethodExpr && isPointerOrRef(fa.lp.info.TypeOf(sel.X)) {
					merged = mergeIntSets(merged, fa.exprParamOrigins(sel.X))
				}
			}
			for _, a := range x.Args {
				if isPointerOrRef(fa.lp.info.TypeOf(a)) {
					merged = mergeIntSets(merged, fa.exprParamOrigins(a))
				}
			}
			return merged
		}
	}
	return nil
}

func (fa *funcAnalyzer) exprGlobalOrigins(e ast.Expr) map[*types.Var]bool {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return fa.exprGlobalOrigins(x.X)
	case *ast.Ident:
		if v, ok := fa.lp.info.Uses[x].(*types.Var); ok {
			if v.Parent() != nil && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
				if fa.isImmutableSentinelVar(v) {
					return nil
				}
				return map[*types.Var]bool{v: true}
			}
			if gs := fa.varAliasGlob[v]; len(gs) > 0 {
				var out map[*types.Var]bool
				for g := range gs {
					if !fa.isImmutableSentinelVar(g) {
						if out == nil {
							out = make(map[*types.Var]bool)
						}
						out[g] = true
					}
				}
				return out
			}
		}
	case *ast.SliceExpr:
		return fa.exprGlobalOrigins(x.X)
	case *ast.IndexExpr:
		return fa.exprGlobalOrigins(x.X)
	case *ast.StarExpr:
		return fa.exprGlobalOrigins(x.X)
	case *ast.TypeAssertExpr:
		return fa.exprGlobalOrigins(x.X)
	case *ast.CompositeLit:
		var merged map[*types.Var]bool
		for _, elt := range x.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				merged = mergeVarSets(merged, fa.exprGlobalOrigins(kv.Key))
				merged = mergeVarSets(merged, fa.exprGlobalOrigins(kv.Value))
			} else {
				merged = mergeVarSets(merged, fa.exprGlobalOrigins(elt))
			}
		}
		return merged
	case *ast.SelectorExpr:
		if v, ok := fa.lp.info.Uses[x.Sel].(*types.Var); ok {
			if v.Parent() != nil && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
				if fa.isImmutableSentinelVar(v) {
					return nil
				}
				return map[*types.Var]bool{v: true}
			}
		}
		return fa.exprGlobalOrigins(x.X)
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return fa.exprGlobalOrigins(x.X)
		}
	case *ast.CallExpr:
		if tv, ok := fa.lp.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
			if isStringToByteSliceConv(tv.Type, fa.lp.info.TypeOf(x.Args[0])) {
				return nil
			}
			return fa.exprGlobalOrigins(x.Args[0])
		}
		if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
			if b, isB := fa.lp.info.Uses[id].(*types.Builtin); isB {
				switch b.Name() {
				case "make":
					return nil
				case "new":
					if len(x.Args) == 1 {
						if tv, ok := fa.lp.info.Types[x.Args[0]]; ok && tv.IsValue() {
							return fa.exprGlobalOrigins(x.Args[0])
						}
					}
					return nil
				case "append":
					var merged map[*types.Var]bool
					if len(x.Args) > 0 && !appendCreatesFreshSlice(x) {
						merged = mergeVarSets(merged, fa.exprGlobalOrigins(x.Args[0]))
					}
					for i := 1; i < len(x.Args); i++ {
						if isPointerOrRef(fa.lp.info.TypeOf(x.Args[i])) {
							merged = mergeVarSets(merged, fa.exprGlobalOrigins(x.Args[i]))
						}
					}
					return merged
				}
			}
		}
		if isPointerOrRefOrTuple(fa.lp.info.TypeOf(x)) {
			var merged map[*types.Var]bool
			if sel := unwrapSelectorOnly(x.Fun); sel != nil {
				if tsel := fa.lp.info.Selections[sel]; tsel != nil && tsel.Kind() != types.MethodExpr && isPointerOrRef(fa.lp.info.TypeOf(sel.X)) {
					merged = mergeVarSets(merged, fa.exprGlobalOrigins(sel.X))
				}
			}
			for _, a := range x.Args {
				if isPointerOrRef(fa.lp.info.TypeOf(a)) {
					merged = mergeVarSets(merged, fa.exprGlobalOrigins(a))
				}
			}
			return merged
		}
	}
	return nil
}

func (fa *funcAnalyzer) trackRangeFuncOrigin(v *types.Var, expr ast.Expr) {
	rx := unwrapParens(expr)
	switch x := rx.(type) {
	case *ast.CallExpr:
		if sel := unwrapSelectorOnly(x.Fun); sel != nil {
			if tsel := fa.lp.info.Selections[sel]; tsel != nil && tsel.Kind() != types.MethodExpr && isPointerOrRef(fa.lp.info.TypeOf(sel.X)) {
				if orig := fa.exprParamOrigins(sel.X); len(orig) > 0 {
					fa.varAliasParam[v] = mergeIntSets(fa.varAliasParam[v], orig)
				}
				if gs := fa.exprGlobalOrigins(sel.X); len(gs) > 0 {
					fa.varAliasGlob[v] = mergeVarSets(fa.varAliasGlob[v], gs)
				}
			}
		}
		for _, a := range x.Args {
			if isPointerOrRef(fa.lp.info.TypeOf(a)) {
				if orig := fa.exprParamOrigins(a); len(orig) > 0 {
					fa.varAliasParam[v] = mergeIntSets(fa.varAliasParam[v], orig)
				}
				if gs := fa.exprGlobalOrigins(a); len(gs) > 0 {
					fa.varAliasGlob[v] = mergeVarSets(fa.varAliasGlob[v], gs)
				}
			}
		}
	case *ast.SelectorExpr:
		if orig := fa.exprParamOrigins(x.X); len(orig) > 0 {
			fa.varAliasParam[v] = mergeIntSets(fa.varAliasParam[v], orig)
		}
		if gs := fa.exprGlobalOrigins(x.X); len(gs) > 0 {
			fa.varAliasGlob[v] = mergeVarSets(fa.varAliasGlob[v], gs)
		}
	}
}

func (fa *funcAnalyzer) trackAssign(v *types.Var, rhs ast.Expr) {
	// Inside a func-literal parameter summary, escaping a literal param into an outer-scoped ref var counts as mutation.
	if fa.scopeStart.IsValid() && isPointerOrRef(v.Type()) && (v.Pos() < fa.scopeStart || v.Pos() > fa.scopeEnd) {
		for idx := range fa.exprParamOrigins(rhs) {
			fa.recordParamMutation(idx, "closure escapes parameter to outer scope")
		}
		return
	}
	if _, isP := fa.paramIndex[v]; isP {
		for idx := range fa.exprParamOrigins(rhs) {
			if fa.varAliasParam[v] == nil {
				fa.varAliasParam[v] = map[int]bool{fa.paramIndex[v]: true}
			}
			fa.varAliasParam[v][idx] = true
		}
		if gs := fa.exprGlobalOrigins(rhs); len(gs) > 0 {
			fa.varAliasGlob[v] = mergeVarSets(fa.varAliasGlob[v], gs)
		}
		return
	}
	fa.mergeOriginsIntoVar(v, fa.exprParamOrigins(rhs), fa.exprGlobalOrigins(rhs))
	fa.recordVarAddrOf(v, rhs)
	if id, ok := unwrapParens(rhs).(*ast.Ident); ok {
		if rv, ok := fa.lp.info.Uses[id].(*types.Var); ok {
			if fa.paramFuncs[rv] {
				fa.paramFuncs[v] = true
			}
			if cb, bound := fa.boundFuncs[rv]; bound && !fa.ambigFuncs[v] {
				if prev, had := fa.boundFuncs[v]; had && prev.key != cb.key {
					delete(fa.boundFuncs, v)
					fa.ambigFuncs[v] = true
				} else {
					fa.boundFuncs[v] = cb
				}
				return
			}
		}
	}
	if _, had := fa.boundFuncs[v]; had {
		delete(fa.boundFuncs, v)
		fa.ambigFuncs[v] = true
	}
}

func unwrapParens(e ast.Expr) ast.Expr {
	for {
		pe, ok := e.(*ast.ParenExpr)
		if !ok {
			return e
		}
		e = pe.X
	}
}

func isFreshLocalOnly(fa *funcAnalyzer, args []ast.Expr, ro []bool) bool {
	return isFreshLocalOnlyRecv(fa, args, ro, false)
}

func isFreshLocalOnlyRecv(fa *funcAnalyzer, args []ast.Expr, ro []bool, recvIsPtr bool) bool {
	for i, a := range args {
		if !isPointerOrRef(fa.lp.info.TypeOf(a)) && !(i == 0 && recvIsPtr) {
			continue
		}
		if i < len(ro) && ro[i] {
			continue
		}
		if len(fa.exprParamOrigins(a)) > 0 || len(fa.exprGlobalOrigins(a)) > 0 {
			return false
		}
	}
	return true
}

func isPointerOrRefOrTuple(t types.Type) bool {
	if t == nil {
		return false
	}
	if tup, ok := t.(*types.Tuple); ok {
		for i := 0; i < tup.Len(); i++ {
			if isPointerOrRef(tup.At(i).Type()) {
				return true
			}
		}
		return false
	}
	return isPointerOrRef(t)
}

func isStringToByteSliceConv(dst, src types.Type) bool {
	if dst == nil || src == nil {
		return false
	}
	st, isSlice := dst.Underlying().(*types.Slice)
	if !isSlice {
		return false
	}
	bt, isBasic := st.Elem().Underlying().(*types.Basic)
	if !isBasic || bt.Kind() != types.Uint8 {
		return false
	}
	ab, ok := src.Underlying().(*types.Basic)
	return ok && ab.Info()&types.IsString != 0
}

func unwrapSelectorOnly(e ast.Expr) *ast.SelectorExpr {
	for {
		e = unwrapParens(e)
		switch x := e.(type) {
		case *ast.IndexExpr:
			e = x.X
		case *ast.IndexListExpr:
			e = x.X
		case *ast.SelectorExpr:
			return x
		default:
			return nil
		}
	}
}

func copyVarSet(in map[*types.Var]bool) map[*types.Var]bool {
	if len(in) == 0 {
		return nil
	}
	out := make(map[*types.Var]bool, len(in))
	for k, v := range in {
		if v {
			out[k] = true
		}
	}
	return out
}

func mergeVarSets(a, b map[*types.Var]bool) map[*types.Var]bool {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make(map[*types.Var]bool, len(a)+len(b))
	for k, v := range a {
		if v {
			out[k] = true
		}
	}
	for k, v := range b {
		if v {
			out[k] = true
		}
	}
	return out
}

func sortedVars(m map[*types.Var]bool) []*types.Var {
	if len(m) == 0 {
		return nil
	}
	out := make([]*types.Var, 0, len(m))
	for v, ok := range m {
		if ok && v != nil {
			out = append(out, v)
		}
	}
	sort.Slice(out, func(i, j int) bool {
		pi, pj := "", ""
		if out[i].Pkg() != nil {
			pi = out[i].Pkg().Path()
		}
		if out[j].Pkg() != nil {
			pj = out[j].Pkg().Path()
		}
		if pi != pj {
			return pi < pj
		}
		return out[i].Name() < out[j].Name()
	})
	return out
}

func clauseEndsWithFallthrough(body []ast.Stmt) bool {
	for i := len(body) - 1; i >= 0; i-- {
		st := body[i]
		for {
			ls, ok := st.(*ast.LabeledStmt)
			if !ok {
				break
			}
			st = ls.Stmt
		}
		if _, isEmpty := st.(*ast.EmptyStmt); isEmpty {
			continue
		}
		br, ok := st.(*ast.BranchStmt)
		return ok && br.Tok == token.FALLTHROUGH
	}
	return false
}

func typeContainsUnsafe(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if b, ok := t.(*types.Basic); ok {
		return b.Kind() == types.UnsafePointer
	}
	if seen == nil {
		seen = make(map[types.Type]bool)
	}
	if seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.(type) {
	case *types.Named:
		if u.Obj() != nil && u.Obj().Pkg() != nil && u.Obj().Pkg().Path() == "unsafe" {
			return true
		}
		if ta := u.TypeArgs(); ta != nil {
			for i := 0; i < ta.Len(); i++ {
				if typeContainsUnsafe(ta.At(i), seen) {
					return true
				}
			}
		}
		return typeContainsUnsafe(u.Underlying(), seen)
	case *types.Pointer:
		return typeContainsUnsafe(u.Elem(), seen)
	case *types.Slice:
		return typeContainsUnsafe(u.Elem(), seen)
	case *types.Array:
		return typeContainsUnsafe(u.Elem(), seen)
	case *types.Chan:
		return typeContainsUnsafe(u.Elem(), seen)
	case *types.Map:
		return typeContainsUnsafe(u.Key(), seen) || typeContainsUnsafe(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if typeContainsUnsafe(u.Field(i).Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if typeContainsUnsafe(u.At(i).Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		return typeContainsUnsafe(u.Params(), seen) || typeContainsUnsafe(u.Results(), seen)
	case *types.Interface:
		for i := 0; i < u.NumEmbeddeds(); i++ {
			if typeContainsUnsafe(u.EmbeddedType(i), seen) {
				return true
			}
		}
		for i := 0; i < u.NumMethods(); i++ {
			if typeContainsUnsafe(u.Method(i).Type(), seen) {
				return true
			}
		}
	case *types.Union:
		for i := 0; i < u.Len(); i++ {
			if typeContainsUnsafe(u.Term(i).Type(), seen) {
				return true
			}
		}
	case *types.TypeParam:
		return typeContainsUnsafe(u.Constraint(), seen)
	}
	return false
}

func isCapacityCappedSlice(e ast.Expr) bool {
	e = unwrapParens(e)
	se, ok := e.(*ast.SliceExpr)
	if !ok || !se.Slice3 || se.High == nil || se.Max == nil {
		return false
	}
	return simpleExprEqual(se.High, se.Max)
}

// appendCreatesFreshSlice reports whether a builtin append call is guaranteed to
// allocate a fresh backing array rather than aliasing its first argument.
// Zero-element appends (append(s[:n:n]) or variadic append(s[:n:n], other...))
// return the original slice header without reallocating when 0 elements are added.
func appendCreatesFreshSlice(call *ast.CallExpr) bool {
	return call != nil && len(call.Args) > 1 && !call.Ellipsis.IsValid() && isCapacityCappedSlice(call.Args[0])
}

func simpleExprEqual(a, b ast.Expr) bool {
	switch x := a.(type) {
	case *ast.Ident:
		y, ok := b.(*ast.Ident)
		return ok && x.Name == y.Name
	case *ast.BasicLit:
		y, ok := b.(*ast.BasicLit)
		return ok && x.Kind == y.Kind && x.Value == y.Value
	case *ast.CallExpr:
		y, ok := b.(*ast.CallExpr)
		if !ok || len(x.Args) != len(y.Args) {
			return false
		}
		idX, ok1 := x.Fun.(*ast.Ident)
		idY, ok2 := y.Fun.(*ast.Ident)
		if !ok1 || !ok2 || idX.Name != idY.Name || (idX.Name != "len" && idX.Name != "cap") {
			return false
		}
		for i := range x.Args {
			if !simpleExprEqual(x.Args[i], y.Args[i]) {
				return false
			}
		}
		return true
	case *ast.BinaryExpr:
		y, ok := b.(*ast.BinaryExpr)
		return ok && x.Op == y.Op && simpleExprEqual(x.X, y.X) && simpleExprEqual(x.Y, y.Y)
	}
	return false
}

// IsPointerOrRef reports whether t contains a pointer, slice, map, channel, or interface reference.
func IsPointerOrRef(t types.Type) bool {
	return isPointerOrRef(t)
}

func isPointerOrRef(t types.Type) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Basic, *types.Signature:
		return false
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface:
		return true
	case *types.Array:
		switch u.Elem().Underlying().(type) {
		case *types.Basic, *types.Signature:
			return false
		case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface:
			return true
		}
		return isPointerOrRefSeen(u.Elem(), map[types.Type]bool{t: true, u: true})
	case *types.Struct:
		n := u.NumFields()
		if n == 0 {
			return false
		}
		var seen map[types.Type]bool
		for i := 0; i < n; i++ {
			ft := u.Field(i).Type()
			switch ft.Underlying().(type) {
			case *types.Basic, *types.Signature:
				continue
			case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface:
				return true
			default:
				if seen == nil {
					seen = map[types.Type]bool{t: true, u: true}
				}
				if isPointerOrRefSeen(ft, seen) {
					return true
				}
			}
		}
		return false
	default:
		return false
	}
}

func isPointerOrRefSeen(t types.Type, seen map[types.Type]bool) bool {
	if t == nil || seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface:
		return true
	case *types.Array:
		return isPointerOrRefSeen(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if isPointerOrRefSeen(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

func isDirectPtr(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := types.Unalias(t).(*types.TypeParam); isTP {
		return true
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

func isMutableIndexTarget(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, isTP := types.Unalias(t).(*types.TypeParam); isTP {
		return true
	}
	switch t.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Pointer:
		return true
	}
	return false
}

func namedTypeName(t types.Type) string {
	if t == nil {
		return ""
	}
	t = types.Unalias(t)
	if p, ok := t.(*types.Pointer); ok {
		t = types.Unalias(p.Elem())
	}
	if n, ok := t.(*types.Named); ok {
		return n.Obj().Name()
	}
	return ""
}

func rootIdent(e ast.Expr) *ast.Ident {
	for {
		switch x := e.(type) {
		case *ast.Ident:
			return x
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.ParenExpr:
			e = x.X
		case *ast.TypeAssertExpr:
			e = x.X
		default:
			return nil
		}
	}
}

func copyIntSet(m map[int]bool) map[int]bool {
	out := make(map[int]bool, len(m))
	for k, v := range m {
		if v {
			out[k] = true
		}
	}
	return out
}

func mergeIntSets(a, b map[int]bool) map[int]bool {
	out := copyIntSet(a)
	for k, v := range b {
		if v {
			out[k] = true
		}
	}
	return out
}

func copyStringSet(m map[string]bool) map[string]bool {
	if len(m) == 0 {
		return nil
	}
	out := make(map[string]bool, len(m))
	for k, v := range m {
		if v {
			out[k] = true
		}
	}
	return out
}

func (fa *funcAnalyzer) mergeOriginsIntoVar(v *types.Var, origins map[int]bool, gs map[*types.Var]bool) {
	if v == nil {
		return
	}
	if fa.scopeStart.IsValid() && isPointerOrRef(v.Type()) && (v.Pos() < fa.scopeStart || v.Pos() > fa.scopeEnd) {
		for idx := range origins {
			fa.recordParamMutation(idx, "closure escapes parameter to outer scope")
		}
		return
	}
	if idxSelf, isP := fa.paramIndex[v]; isP {
		if len(origins) > 0 {
			if fa.varAliasParam[v] == nil {
				fa.varAliasParam[v] = map[int]bool{idxSelf: true}
			}
			for idx := range origins {
				fa.varAliasParam[v][idx] = true
			}
		}
		if len(gs) > 0 {
			fa.varAliasGlob[v] = mergeVarSets(fa.varAliasGlob[v], gs)
		}
		return
	}
	if len(origins) > 0 {
		fa.varAliasParam[v] = mergeIntSets(fa.varAliasParam[v], origins)
	}
	if len(gs) > 0 {
		fa.varAliasGlob[v] = mergeVarSets(fa.varAliasGlob[v], gs)
	}
}

func (fa *funcAnalyzer) recordVarAddrOf(v *types.Var, rhs ast.Expr) {
	if v == nil || rhs == nil {
		return
	}
	addTarget := func(t *types.Var) {
		if t == nil {
			return
		}
		if fa.varAddrOf[v] == nil {
			fa.varAddrOf[v] = make(map[*types.Var]bool)
		}
		fa.varAddrOf[v][t] = true
	}
	switch r := unwrapParens(rhs).(type) {
	case *ast.UnaryExpr:
		if r.Op == token.AND {
			if rid := rootIdent(r.X); rid != nil && rid.Name != "_" {
				if tv, ok := fa.lp.info.ObjectOf(rid).(*types.Var); ok {
					addTarget(tv)
				}
			}
		}
	case *ast.Ident:
		if rv, ok := fa.lp.info.Uses[r].(*types.Var); ok {
			for tv := range fa.varAddrOf[rv] {
				addTarget(tv)
			}
		}
	}
}

func (fa *funcAnalyzer) trackNonIdentAssign(ul, rhs ast.Expr) {
	origins := fa.exprParamOrigins(rhs)
	gs := fa.exprGlobalOrigins(rhs)
	if len(origins) == 0 && len(gs) == 0 {
		return
	}
	root := rootIdent(ul)
	if root == nil || root.Name == "_" {
		return
	}
	var v *types.Var
	if d, ok := fa.lp.info.Defs[root].(*types.Var); ok {
		v = d
	} else if u, ok := fa.lp.info.Uses[root].(*types.Var); ok {
		v = u
	}
	if v == nil {
		return
	}
	fa.mergeOriginsIntoVar(v, origins, gs)
	for tv := range fa.varAddrOf[v] {
		fa.mergeOriginsIntoVar(tv, origins, gs)
	}
}
