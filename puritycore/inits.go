package puritycore

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"sort"
	"strconv"
)

func (lp *loadedPkg) isOwnGlobal(obj types.Object) (*types.Var, bool) {
	v, ok := obj.(*types.Var)
	if !ok || v.Pkg() != lp.pkg {
		return nil, false
	}
	if v.Parent() == lp.pkg.Scope() {
		return v, true
	}
	return nil, false
}

func (lp *loadedPkg) resolveOwnVar(v *types.Var) *types.Var {
	if v == nil || lp == nil || lp.pkg == nil {
		return nil
	}
	if v.Pkg() == lp.pkg {
		return v
	}
	if tv, ok := lp.pkg.Scope().Lookup(v.Name()).(*types.Var); ok {
		return tv
	}
	return nil
}

func (lp *loadedPkg) ensureMutatedGlobals() {
	if lp == nil || lp.globalsComputed {
		return
	}
	lp.globalsComputed = true
	lp.computeMutatedGlobals()
}

func (lp *loadedPkg) isMutatedGlobal(v *types.Var) bool {
	lp.ensureMutatedGlobals()
	tv := lp.resolveOwnVar(v)
	if tv == nil {
		return true
	}
	return lp.mutatedGlobals[tv]
}

func (lp *loadedPkg) isImmutableSentinel(v *types.Var) bool {
	lp.ensureMutatedGlobals()
	tv := lp.resolveOwnVar(v)
	if tv == nil {
		return false
	}
	return lp.immutableSentinels[tv]
}

func isSyscallErrnoType(t types.Type) bool {
	if t == nil {
		return false
	}
	nt, ok := types.Unalias(t).(*types.Named)
	return ok && nt.Obj() != nil && nt.Obj().Pkg() != nil && nt.Obj().Pkg().Path() == "syscall" && nt.Obj().Name() == "Errno"
}

func (lp *loadedPkg) isImmutableSentinelInit(v *types.Var, rhs ast.Expr) bool {
	if v == nil || rhs == nil || v.Parent() != lp.pkg.Scope() {
		return false
	}
	if _, bad := lp.directives[v.Name()]; bad {
		return false
	}
	rhs = unwrapParens(rhs)
	errType := types.Universe.Lookup("error").Type()
	// Case 1: errors.New(<compile-time constant string>)
	if types.Identical(v.Type(), errType) {
		if call, ok := rhs.(*ast.CallExpr); ok && len(call.Args) == 1 && !call.Ellipsis.IsValid() {
			var fn *types.Func
			switch cf := unwrapParens(call.Fun).(type) {
			case *ast.SelectorExpr:
				if lp.info.Selections[cf] == nil {
					fn, _ = lp.info.Uses[cf.Sel].(*types.Func)
				}
			case *ast.Ident:
				fn, _ = lp.info.Uses[cf].(*types.Func)
			}
			if fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "errors" && fn.Name() == "New" {
				if tv, ok := lp.info.Types[call.Args[0]]; ok && tv.Value != nil && tv.Value.Kind() == constant.String {
					return true
				}
			}
		}
	}
	// Case 2: constant syscall.Errno
	if tv, ok := lp.info.Types[rhs]; ok && tv.Value != nil && tv.Value.Kind() == constant.Int {
		if isSyscallErrnoType(v.Type()) || (types.Identical(v.Type(), errType) && isSyscallErrnoType(tv.Type)) {
			return true
		}
	}
	return false
}

func (lp *loadedPkg) computeMutatedGlobals() {
	sentinelCandidates := make(map[*types.Var]bool)
	for _, af := range lp.astFiles {
		for _, decl := range af.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, spec := range gd.Specs {
				vs := spec.(*ast.ValueSpec)
				for i, nm := range vs.Names {
					if i >= len(vs.Values) {
						continue
					}
					if v, ok := lp.info.Defs[nm].(*types.Var); ok && lp.isImmutableSentinelInit(v, vs.Values[i]) {
						sentinelCandidates[v] = true
					}
				}
			}
		}
	}

	// Mark any package global targeted by //go:linkname as mutable.
	for name := range lp.directives {
		if obj := lp.pkg.Scope().Lookup(name); obj != nil {
			if v, ok := obj.(*types.Var); ok {
				lp.mutatedGlobals[v] = true
				delete(sentinelCandidates, v)
			}
		}
	}

	// Precompute which parameters (index 0 = receiver if method) of package-local
	// functions/methods may mutate caller-supplied storage so non-builtin calls
	// passing globals (including implicit &g pointer-receiver calls) are tracked
	// accurately without false positives on read-only helpers.
	localFuncParamMut := lp.computeLocalFuncParamMutations()

	var scanNode func(root ast.Node, markMut bool, inherited map[*types.Var]map[*types.Var]bool)
	scanNode = func(root ast.Node, markMut bool, inherited map[*types.Var]map[*types.Var]bool) {
		aliases := make(map[*types.Var]map[*types.Var]bool, len(inherited))
		for k, s := range inherited {
			aliases[k] = copyVarSet(s)
		}
		addrOf := make(map[*types.Var]map[*types.Var]bool)
		recordAddrOf := func(v *types.Var, rhs ast.Expr) bool {
			if v == nil || rhs == nil {
				return false
			}
			changed := false
			addTarget := func(t *types.Var) {
				if t == nil {
					return
				}
				if !addrOf[v][t] {
					if addrOf[v] == nil {
						addrOf[v] = make(map[*types.Var]bool)
					}
					addrOf[v][t] = true
					changed = true
				}
			}
			switch r := unwrapParens(rhs).(type) {
			case *ast.UnaryExpr:
				if r.Op == token.AND {
					if rid := rootIdent(r.X); rid != nil && rid.Name != "_" {
						if tv, ok := lp.info.ObjectOf(rid).(*types.Var); ok {
							addTarget(tv)
						}
					}
				}
			case *ast.Ident:
				if rv, ok := lp.info.Uses[r].(*types.Var); ok {
					for tv := range addrOf[rv] {
						addTarget(tv)
					}
				}
			}
			return changed
		}
		var exprOwnGlobals func(e ast.Expr) map[*types.Var]bool
		exprOwnGlobals = func(e ast.Expr) map[*types.Var]bool {
			switch x := e.(type) {
			case *ast.ParenExpr:
				return exprOwnGlobals(x.X)
			case *ast.Ident:
				if v, ok := lp.isOwnGlobal(lp.info.Uses[x]); ok {
					return map[*types.Var]bool{v: true}
				}
				if v, ok := lp.info.Uses[x].(*types.Var); ok {
					if gs := aliases[v]; len(gs) > 0 {
						return copyVarSet(gs)
					}
				}
			case *ast.SliceExpr:
				return exprOwnGlobals(x.X)
			case *ast.IndexExpr:
				return exprOwnGlobals(x.X)
			case *ast.SelectorExpr:
				return exprOwnGlobals(x.X)
			case *ast.StarExpr:
				return exprOwnGlobals(x.X)
			case *ast.TypeAssertExpr:
				return exprOwnGlobals(x.X)
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					return exprOwnGlobals(x.X)
				}
			case *ast.CompositeLit:
				var merged map[*types.Var]bool
				for _, elt := range x.Elts {
					if kv, ok := elt.(*ast.KeyValueExpr); ok {
						merged = mergeVarSets(merged, exprOwnGlobals(kv.Key))
						merged = mergeVarSets(merged, exprOwnGlobals(kv.Value))
					} else {
						merged = mergeVarSets(merged, exprOwnGlobals(elt))
					}
				}
				return merged
			case *ast.CallExpr:
				if tv, ok := lp.info.Types[x.Fun]; ok && tv.IsType() && len(x.Args) == 1 {
					if isStringToByteSliceConv(tv.Type, lp.info.TypeOf(x.Args[0])) {
						return nil
					}
					return exprOwnGlobals(x.Args[0])
				}
				if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
					if b, ok := lp.info.Uses[id].(*types.Builtin); ok {
						switch b.Name() {
						case "make":
							return nil
						case "new":
							if len(x.Args) == 1 {
								if tv, ok := lp.info.Types[x.Args[0]]; ok && tv.IsValue() {
									return exprOwnGlobals(x.Args[0])
								}
							}
							return nil
						case "append":
							var merged map[*types.Var]bool
							if len(x.Args) > 0 && !appendCreatesFreshSlice(x) {
								merged = mergeVarSets(merged, exprOwnGlobals(x.Args[0]))
							}
							for i := 1; i < len(x.Args); i++ {
								if isPointerOrRef(lp.info.TypeOf(x.Args[i])) {
									merged = mergeVarSets(merged, exprOwnGlobals(x.Args[i]))
								}
							}
							return merged
						}
					}
				}
				if isPointerOrRefOrTuple(lp.info.TypeOf(x)) {
					var merged map[*types.Var]bool
					if sel := unwrapSelectorOnly(x.Fun); sel != nil && lp.info.Selections[sel] != nil && isPointerOrRef(lp.info.TypeOf(sel.X)) {
						merged = mergeVarSets(merged, exprOwnGlobals(sel.X))
					}
					for _, a := range x.Args {
						if isPointerOrRef(lp.info.TypeOf(a)) {
							merged = mergeVarSets(merged, exprOwnGlobals(a))
						}
					}
					return merged
				}
			}
			return nil
		}
		addAlias := func(v *types.Var, gs map[*types.Var]bool) bool {
			if v == nil || len(gs) == 0 || !isPointerOrRef(v.Type()) {
				return false
			}
			if _, isGlob := lp.isOwnGlobal(v); isGlob {
				return false
			}
			cur := aliases[v]
			changed := false
			for g := range gs {
				if !cur[g] {
					if cur == nil {
						cur = make(map[*types.Var]bool)
						aliases[v] = cur
					}
					cur[g] = true
					changed = true
				}
			}
			return changed
		}
		var aliasNodes []ast.Node
		ast.Inspect(root, func(n ast.Node) bool {
			if fl, ok := n.(*ast.FuncLit); ok && fl != root {
				return false
			}
			switch n.(type) {
			case *ast.ValueSpec, *ast.AssignStmt, *ast.TypeSwitchStmt:
				aliasNodes = append(aliasNodes, n)
			}
			return true
		})
		for pass := 0; pass < 8; pass++ {
			changed := false
			for _, n := range aliasNodes {
				switch x := n.(type) {
				case *ast.ValueSpec:
					for i, nm := range x.Names {
						if nm.Name == "_" {
							continue
						}
						v, _ := lp.info.Defs[nm].(*types.Var)
						var rhs ast.Expr
						if i < len(x.Values) {
							rhs = x.Values[i]
						} else if len(x.Values) == 1 && len(x.Names) > 1 {
							rhs = x.Values[0]
						}
						if rhs != nil {
							if addAlias(v, exprOwnGlobals(rhs)) {
								changed = true
							}
							if recordAddrOf(v, rhs) {
								changed = true
							}
						}
					}
				case *ast.AssignStmt:
					for i, lhs := range x.Lhs {
						ul := unwrapParens(lhs)
						rootID := rootIdent(ul)
						if rootID == nil || rootID.Name == "_" {
							continue
						}
						v, _ := lp.info.ObjectOf(rootID).(*types.Var)
						var rhs ast.Expr
						if i < len(x.Rhs) {
							rhs = x.Rhs[i]
						} else if len(x.Rhs) == 1 && len(x.Lhs) > 1 {
							rhs = x.Rhs[0]
						}
						if rhs != nil {
							gs := exprOwnGlobals(rhs)
							if addAlias(v, gs) {
								changed = true
							}
							if _, isID := ul.(*ast.Ident); isID {
								if recordAddrOf(v, rhs) {
									changed = true
								}
							} else {
								for tv := range addrOf[v] {
									if addAlias(tv, gs) {
										changed = true
									}
								}
							}
						}
					}
				case *ast.TypeSwitchStmt:
					if as, ok := x.Assign.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
						rhs := as.Rhs[0]
						if ta, ok := unwrapParens(rhs).(*ast.TypeAssertExpr); ok {
							rhs = ta.X
						}
						gs := exprOwnGlobals(rhs)
						if len(gs) > 0 {
							if id, ok := unwrapParens(as.Lhs[0]).(*ast.Ident); ok && id.Name != "_" {
								if v, ok := lp.info.Defs[id].(*types.Var); ok && addAlias(v, gs) {
									changed = true
								}
							}
							if x.Body != nil {
								for _, item := range x.Body.List {
									if cc, ok := item.(*ast.CaseClause); ok {
										if v, ok := lp.info.Implicits[cc].(*types.Var); ok && addAlias(v, gs) {
											changed = true
										}
									}
								}
							}
						}
					}
				}
			}
			if !changed {
				break
			}
		}

		markGlobal := func(v *types.Var) {
			delete(sentinelCandidates, v)
			if markMut {
				lp.mutatedGlobals[v] = true
			}
		}
		markSet := func(gs map[*types.Var]bool) {
			for g := range gs {
				markGlobal(g)
			}
		}
		var touchTarget func(e ast.Expr)
		touchTarget = func(e ast.Expr) {
			switch t := unwrapParens(e).(type) {
			case *ast.Ident:
				if v, ok := lp.isOwnGlobal(lp.info.Uses[t]); ok {
					markGlobal(v)
				}
			case *ast.StarExpr:
				markSet(exprOwnGlobals(t.X))
			case *ast.SelectorExpr:
				if isDirectPtr(lp.info.TypeOf(t.X)) {
					markSet(exprOwnGlobals(t.X))
				} else if lp.info.Selections[t] != nil {
					touchTarget(t.X)
				}
			case *ast.IndexExpr:
				if isMutableIndexTarget(lp.info.TypeOf(t.X)) {
					markSet(exprOwnGlobals(t.X))
				} else if xt := lp.info.TypeOf(t.X); xt != nil {
					if _, isArr := xt.Underlying().(*types.Array); isArr {
						touchTarget(t.X)
					}
				}
			}
		}
		ast.Inspect(root, func(n ast.Node) bool {
			if fl, ok := n.(*ast.FuncLit); ok && fl != root {
				if fl.Body != nil {
					scanNode(fl.Body, true, aliases)
				}
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range x.Lhs {
					touchTarget(lhs)
				}
			case *ast.IncDecStmt:
				touchTarget(x.X)
			case *ast.RangeStmt:
				if x.Tok == token.ASSIGN {
					if x.Key != nil {
						touchTarget(x.Key)
					}
					if x.Value != nil {
						touchTarget(x.Value)
					}
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					touchTarget(x.X)
				}
			case *ast.CallExpr:
				if tv, ok := lp.info.Types[x.Fun]; ok && tv.IsType() {
					return true
				}
				funExpr := unwrapParens(x.Fun)
				for {
					switch fx := funExpr.(type) {
					case *ast.IndexExpr:
						if tv, ok := lp.info.Types[fx.Index]; ok && tv.IsType() {
							funExpr = unwrapParens(fx.X)
							continue
						}
					case *ast.IndexListExpr:
						if len(fx.Indices) > 0 {
							if tv, ok := lp.info.Types[fx.Indices[0]]; ok && tv.IsType() {
								funExpr = unwrapParens(fx.X)
								continue
							}
						}
					}
					break
				}
				if id, ok := funExpr.(*ast.Ident); ok {
					if b, ok := lp.info.Uses[id].(*types.Builtin); ok && len(x.Args) > 0 {
						if b.Name() == "delete" || b.Name() == "copy" || b.Name() == "clear" || (b.Name() == "append" && !isCapacityCappedSlice(x.Args[0])) {
							markSet(exprOwnGlobals(x.Args[0]))
						}
						return true
					}
				}
				// Resolve static target (including method values and method expressions).
				var targetFn *types.Func
				var callArgs []ast.Expr
				recvIsPtr := false
				switch fx := funExpr.(type) {
				case *ast.Ident:
					if fn, ok := lp.info.Uses[fx].(*types.Func); ok {
						targetFn = fn.Origin()
						callArgs = x.Args
					} else {
						callArgs = x.Args
					}
				case *ast.SelectorExpr:
					if tsel := lp.info.Selections[fx]; tsel != nil {
						if fn, ok := tsel.Obj().(*types.Func); ok {
							targetFn = fn.Origin()
							if sig, ok := targetFn.Type().(*types.Signature); ok && sig.Recv() != nil {
								recvIsPtr = isDirectPtr(sig.Recv().Type())
							}
						}
						if tsel.Kind() == types.MethodExpr {
							callArgs = x.Args
						} else {
							callArgs = make([]ast.Expr, 0, 1+len(x.Args))
							callArgs = append(callArgs, fx.X)
							callArgs = append(callArgs, x.Args...)
						}
					} else if fn, ok := lp.info.Uses[fx.Sel].(*types.Func); ok {
						targetFn = fn.Origin()
						callArgs = x.Args
					} else {
						callArgs = x.Args
					}
				default:
					callArgs = x.Args
				}
				if targetFn != nil && targetFn.Pkg() == lp.pkg {
					mutMap := localFuncParamMut[targetFn]
					for i, arg := range callArgs {
						if !mutMap[i] {
							continue
						}
						if isPointerOrRef(lp.info.TypeOf(arg)) || (i == 0 && recvIsPtr) {
							markSet(exprOwnGlobals(arg))
						}
					}
				} else {
					for i, arg := range callArgs {
						if isPointerOrRef(lp.info.TypeOf(arg)) || (i == 0 && recvIsPtr) {
							markSet(exprOwnGlobals(arg))
						}
					}
				}
			}
			return true
		})
	}

	// Inspect every function (including init for sentinel disqualification) and package var initializer.
	for _, af := range lp.astFiles {
		for _, decl := range af.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Body == nil {
					continue
				}
				isInit := d.Recv == nil && d.Name.Name == "init"
				scanNode(d.Body, !isInit, nil)
			case *ast.GenDecl:
				if d.Tok != token.VAR {
					continue
				}
				for _, spec := range d.Specs {
					vs := spec.(*ast.ValueSpec)
					for _, val := range vs.Values {
						scanNode(val, false, nil)
					}
				}
			}
		}
	}

	lp.immutableSentinels = sentinelCandidates

	// Exported package variables can be mutated by arbitrary external callers,
	// except verified immutable sentinel error declarations.
	for _, name := range lp.pkg.Scope().Names() {
		if v, ok := lp.pkg.Scope().Lookup(name).(*types.Var); ok && v.Exported() {
			if !lp.immutableSentinels[v] {
				lp.mutatedGlobals[v] = true
			}
		}
	}
}

// computeLocalFuncParamMutations computes, for every function/method declared in lp,
// which parameter indices (0 = receiver for methods) may be mutated (directly,
// via local aliases, or transitively through callees).
// Immutable paramIdx/aliases and local call edges are extracted once per function,
// avoiding repeated AST walks across fixed-point propagation passes.
func (lp *loadedPkg) computeLocalFuncParamMutations() map[*types.Func]map[int]bool {
	res := make(map[*types.Func]map[int]bool, len(lp.funcDecls))
	for fn := range lp.funcDecls {
		res[fn] = make(map[int]bool)
	}
	markMut := func(fn *types.Func, idx int) bool {
		if fn == nil {
			return false
		}
		m := res[fn]
		if m == nil {
			m = make(map[int]bool)
			res[fn] = m
		}
		if m[idx] {
			return false
		}
		m[idx] = true
		return true
	}

	type localCallEdge struct {
		caller       *types.Func
		callee       *types.Func
		calleeParam  int
		callerParams []int
	}
	var edges []localCallEdge

	for fn, fd := range lp.funcDecls {
		if fd == nil || fd.Body == nil {
			sig, _ := fn.Type().(*types.Signature)
			if sig != nil {
				total := sig.Params().Len()
				if sig.Recv() != nil {
					total++
				}
				for i := 0; i < total; i++ {
					markMut(fn, i)
				}
			}
			continue
		}
		paramIdx := make(map[*types.Var]int)
		idx := 0
		reg := func(fl *ast.FieldList) {
			if fl == nil {
				return
			}
			for _, field := range fl.List {
				if len(field.Names) == 0 {
					idx++
					continue
				}
				for _, nm := range field.Names {
					if v, ok := lp.info.Defs[nm].(*types.Var); ok {
						paramIdx[v] = idx
					}
					idx++
				}
			}
		}
		reg(fd.Recv)
		reg(fd.Type.Params)
		if len(paramIdx) == 0 {
			continue
		}

		aliases := make(map[*types.Var]map[int]bool)
		var exprParams func(e ast.Expr) map[int]bool
		exprParams = func(e ast.Expr) map[int]bool {
			switch x := e.(type) {
			case *ast.ParenExpr:
				return exprParams(x.X)
			case *ast.Ident:
				if v, ok := lp.info.Uses[x].(*types.Var); ok {
					if pi, isP := paramIdx[v]; isP {
						return mergeIntSets(map[int]bool{pi: true}, aliases[v])
					}
					if m := aliases[v]; len(m) > 0 {
						return copyIntSet(m)
					}
				}
			case *ast.SliceExpr:
				return exprParams(x.X)
			case *ast.IndexExpr:
				return exprParams(x.X)
			case *ast.SelectorExpr:
				return exprParams(x.X)
			case *ast.StarExpr:
				return exprParams(x.X)
			case *ast.TypeAssertExpr:
				return exprParams(x.X)
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					return exprParams(x.X)
				}
			case *ast.CallExpr:
				if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
					if b, ok := lp.info.Uses[id].(*types.Builtin); ok && b.Name() == "append" {
						var merged map[int]bool
						if len(x.Args) > 0 && !appendCreatesFreshSlice(x) {
							merged = mergeIntSets(merged, exprParams(x.Args[0]))
						}
						for i := 1; i < len(x.Args); i++ {
							if isPointerOrRef(lp.info.TypeOf(x.Args[i])) {
								merged = mergeIntSets(merged, exprParams(x.Args[i]))
							}
						}
						return merged
					}
				}
			}
			return nil
		}

		// Single AST walk to collect alias-bearing statements and mutation/call sites.
		var aliasNodes []ast.Node
		var assignStmts []*ast.AssignStmt
		var incDecStmts []*ast.IncDecStmt
		var callExprs []*ast.CallExpr
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.AssignStmt:
				aliasNodes = append(aliasNodes, x)
				assignStmts = append(assignStmts, x)
			case *ast.ValueSpec:
				aliasNodes = append(aliasNodes, x)
			case *ast.IncDecStmt:
				incDecStmts = append(incDecStmts, x)
			case *ast.CallExpr:
				callExprs = append(callExprs, x)
			}
			return true
		})

		for ap := 0; ap < 6; ap++ {
			ach := false
			for _, n := range aliasNodes {
				switch x := n.(type) {
				case *ast.AssignStmt:
					for i, l := range x.Lhs {
						ul := unwrapParens(l)
						r := rootIdent(ul)
						if r == nil || r.Name == "_" {
							continue
						}
						v, _ := lp.info.ObjectOf(r).(*types.Var)
						if v == nil {
							continue
						}
						var rhs ast.Expr
						if i < len(x.Rhs) {
							rhs = x.Rhs[i]
						} else if len(x.Rhs) == 1 && len(x.Lhs) > 1 {
							rhs = x.Rhs[0]
						}
						if rhs != nil {
							for pi := range exprParams(rhs) {
								if aliases[v] == nil {
									aliases[v] = make(map[int]bool)
								}
								if !aliases[v][pi] {
									aliases[v][pi] = true
									ach = true
								}
							}
						}
					}
				case *ast.ValueSpec:
					for i, nm := range x.Names {
						if nm.Name == "_" {
							continue
						}
						v, _ := lp.info.Defs[nm].(*types.Var)
						if v == nil || i >= len(x.Values) {
							continue
						}
						for pi := range exprParams(x.Values[i]) {
							if aliases[v] == nil {
								aliases[v] = make(map[int]bool)
							}
							if !aliases[v][pi] {
								aliases[v][pi] = true
								ach = true
							}
						}
					}
				}
			}
			if !ach {
				break
			}
		}

		var touchParam func(e ast.Expr)
		touchParam = func(e ast.Expr) {
			switch t := unwrapParens(e).(type) {
			case *ast.StarExpr:
				for pi := range exprParams(t.X) {
					markMut(fn, pi)
				}
			case *ast.SelectorExpr:
				if isDirectPtr(lp.info.TypeOf(t.X)) {
					for pi := range exprParams(t.X) {
						markMut(fn, pi)
					}
				} else if lp.info.Selections[t] != nil {
					touchParam(t.X)
				}
			case *ast.IndexExpr:
				if isMutableIndexTarget(lp.info.TypeOf(t.X)) {
					for pi := range exprParams(t.X) {
						markMut(fn, pi)
					}
				} else if xt := lp.info.TypeOf(t.X); xt != nil {
					if _, isArr := xt.Underlying().(*types.Array); isArr {
						touchParam(t.X)
					}
				}
			}
		}

		for _, x := range assignStmts {
			for _, l := range x.Lhs {
				touchParam(l)
			}
		}
		for _, x := range incDecStmts {
			touchParam(x.X)
		}
		for _, x := range callExprs {
			if tv, ok := lp.info.Types[x.Fun]; ok && tv.IsType() {
				continue
			}
			fx := unwrapParens(x.Fun)
			if id, ok := fx.(*ast.Ident); ok {
				if b, ok := lp.info.Uses[id].(*types.Builtin); ok {
					if len(x.Args) > 0 && (b.Name() == "delete" || b.Name() == "copy" || b.Name() == "clear" || (b.Name() == "append" && !isCapacityCappedSlice(x.Args[0]))) {
						for pi := range exprParams(x.Args[0]) {
							markMut(fn, pi)
						}
					}
					continue
				}
			}
			var callee *types.Func
			var cargs []ast.Expr
			cRecvPtr := false
			switch f := fx.(type) {
			case *ast.Ident:
				if cf, ok := lp.info.Uses[f].(*types.Func); ok {
					callee = cf.Origin()
				}
				cargs = x.Args
			case *ast.SelectorExpr:
				if tsel := lp.info.Selections[f]; tsel != nil {
					if cf, ok := tsel.Obj().(*types.Func); ok {
						callee = cf.Origin()
						if sig, ok := callee.Type().(*types.Signature); ok && sig.Recv() != nil {
							cRecvPtr = isDirectPtr(sig.Recv().Type())
						}
					}
					if tsel.Kind() == types.MethodExpr {
						cargs = x.Args
					} else {
						cargs = make([]ast.Expr, 0, 1+len(x.Args))
						cargs = append(cargs, f.X)
						cargs = append(cargs, x.Args...)
					}
				} else if cf, ok := lp.info.Uses[f.Sel].(*types.Func); ok {
					callee = cf.Origin()
					cargs = x.Args
				} else {
					cargs = x.Args
				}
			default:
				cargs = x.Args
			}
			if callee != nil && callee.Pkg() == lp.pkg {
				for ci, arg := range cargs {
					if isPointerOrRef(lp.info.TypeOf(arg)) || (ci == 0 && cRecvPtr) {
						ps := exprParams(arg)
						if len(ps) > 0 {
							cparams := make([]int, 0, len(ps))
							for pi := range ps {
								cparams = append(cparams, pi)
							}
							edges = append(edges, localCallEdge{
								caller:       fn,
								callee:       callee,
								calleeParam:  ci,
								callerParams: cparams,
							})
						}
					}
				}
			} else {
				for ci, arg := range cargs {
					if isPointerOrRef(lp.info.TypeOf(arg)) || (ci == 0 && cRecvPtr) {
						for pi := range exprParams(arg) {
							markMut(fn, pi)
						}
					}
				}
			}
		}
	}

	// Propagate parameter mutations across local call edges to full fixpoint (0 AST walks).
	for {
		changed := false
		for _, e := range edges {
			if cm := res[e.callee]; cm != nil && cm[e.calleeParam] {
				for _, pi := range e.callerParams {
					if markMut(e.caller, pi) {
						changed = true
					}
				}
			}
		}
		if !changed {
			break
		}
	}
	return res
}

func (s *scanner) analyzeInits(lp *loadedPkg) (bool, string) {
	if lp == nil {
		return false, "nil package"
	}
	if lp.initChecked {
		s.markDeps(lp.initDeps)
		return lp.initPure, lp.initReason
	}
	if s.initVisiting[lp.importPath] {
		return true, ""
	}
	s.initVisiting[lp.importPath] = true
	defer delete(s.initVisiting, lp.importPath)

	s.pushDepFrame()
	s.markDep(lp.importPath)
	finish := func(ok bool, reason string) (bool, string) {
		lp.initChecked = true
		lp.initPure = ok
		lp.initReason = reason
		lp.initDeps = s.popDepFrame()
		return ok, reason
	}

	if lp.loadErr != "" {
		return finish(false, lp.loadErr)
	}
	if lp.hasSyso {
		return finish(false, "package contains precompiled .syso object")
	}
	if lp.hasCgo {
		return finish(false, "package imports \"C\" (cgo)")
	}
	if len(lp.typeErrors) > 0 {
		return finish(false, fmt.Sprintf("type-checker error in %s: %s", lp.importPath, lp.typeErrors[0]))
	}

	// Recursively verify init() purity for every transitive AST import (including blank imports),
	// skipping only compiler pseudo-package "unsafe".
	impSet := make(map[string]bool)
	for _, af := range lp.astFiles {
		for _, imp := range af.Imports {
			if imp == nil || imp.Path == nil {
				continue
			}
			p, err := strconv.Unquote(imp.Path.Value)
			if err != nil || p == "" {
				return finish(false, fmt.Sprintf("invalid import path literal %q in %s", imp.Path.Value, lp.importPath))
			}
			if p == "unsafe" {
				continue
			}
			if p == "C" {
				return finish(false, "package imports \"C\" (cgo)")
			}
			impSet[p] = true
		}
	}
	if len(impSet) > 0 {
		imps := make([]string, 0, len(impSet))
		for p := range impSet {
			imps = append(imps, p)
		}
		sort.Strings(imps)
		for _, impPath := range imps {
			dep := s.loadPackage(impPath)
			depOK, depReason := s.analyzeInits(dep)
			if !depOK {
				return finish(false, fmt.Sprintf("imported package %s: %s", impPath, depReason))
			}
		}
	}

	lp.ensureMutatedGlobals()
	for _, af := range lp.astFiles {
		for _, decl := range af.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, spec := range gd.Specs {
				vs := spec.(*ast.ValueSpec)
				for i, val := range vs.Values {
					if i < len(vs.Names) {
						if v, ok := lp.info.Defs[vs.Names[i]].(*types.Var); ok && lp.immutableSentinels[v] {
							continue
						}
					}
					fa := newFuncAnalyzer(s, lp, nil, true, nil)
					fa.visitExpr(val)
					if statusRank(fa.status) >= statusRank(Conditional) {
						return finish(false, fmt.Sprintf("var init: %s (%s)", fa.status, fa.reason))
					}
				}
			}
		}
	}
	for _, fd := range lp.inits {
		if fd.Body == nil {
			return finish(false, "bodyless init()")
		}
		fa := newFuncAnalyzer(s, lp, fd, true, nil)
		fa.visitBlock(fd.Body)
		if statusRank(fa.status) >= statusRank(Conditional) {
			return finish(false, fmt.Sprintf("init(): %s (%s)", fa.status, fa.reason))
		}
	}
	return finish(true, "")
}
