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

func (lp *loadedPkg) isMutatedGlobal(v *types.Var) bool {
	tv := lp.resolveOwnVar(v)
	if tv == nil {
		return true
	}
	return lp.mutatedGlobals[tv]
}

func (lp *loadedPkg) isImmutableSentinel(v *types.Var) bool {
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
							if len(x.Args) > 0 && !isCapacityCappedSlice(x.Args[0]) {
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
		for pass := 0; pass < 8; pass++ {
			changed := false
			ast.Inspect(root, func(n ast.Node) bool {
				if fl, ok := n.(*ast.FuncLit); ok && fl != root {
					return false
				}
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
						root := rootIdent(ul)
						if root == nil || root.Name == "_" {
							continue
						}
						v, _ := lp.info.ObjectOf(root).(*types.Var)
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
				return true
			})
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
				if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
					if b, ok := lp.info.Uses[id].(*types.Builtin); ok && len(x.Args) > 0 {
						if b.Name() == "delete" || b.Name() == "copy" || b.Name() == "clear" || (b.Name() == "append" && !isCapacityCappedSlice(x.Args[0])) {
							markSet(exprOwnGlobals(x.Args[0]))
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
