package puritycore

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

type funcAnalyzer struct {
	s                    *scanner
	lp                   *loadedPkg
	isInit               bool
	scopeStart           token.Pos
	scopeEnd             token.Pos
	status               Status
	reason               string
	paramMutReason       string
	paramIndex           map[*types.Var]int
	paramFuncs           map[*types.Var]bool
	boundFuncs           map[*types.Var]cbBinding
	ambigFuncs           map[*types.Var]bool
	namedResults         []*types.Var
	varAliasParam        map[*types.Var]map[int]bool
	varAliasGlob         map[*types.Var]map[*types.Var]bool
	varAddrOf            map[*types.Var]map[*types.Var]bool
	mutatedParams        map[int]bool
	returnedParamOrigins map[int]bool
	blockers             map[string]bool
	directCallees        map[string]bool
	mutatesGlobals       bool
	escapesGlobals       bool
	readsNonSentinelGlob bool
}

func extractNamedResults(fl *ast.FieldList, info *types.Info) []*types.Var {
	if fl == nil {
		return nil
	}
	var out []*types.Var
	for _, field := range fl.List {
		for _, nm := range field.Names {
			if nm.Name == "_" {
				continue
			}
			if v, ok := info.Defs[nm].(*types.Var); ok {
				out = append(out, v)
			}
		}
	}
	return out
}

func newFuncAnalyzer(s *scanner, lp *loadedPkg, fd *ast.FuncDecl, isInit bool, bindings map[int]cbBinding) *funcAnalyzer {
	fa := &funcAnalyzer{
		s:                    s,
		lp:                   lp,
		isInit:               isInit,
		status:               PureTotal,
		paramIndex:           make(map[*types.Var]int),
		paramFuncs:           make(map[*types.Var]bool),
		boundFuncs:           make(map[*types.Var]cbBinding),
		ambigFuncs:           make(map[*types.Var]bool),
		varAliasParam:        make(map[*types.Var]map[int]bool),
		varAliasGlob:         make(map[*types.Var]map[*types.Var]bool),
		varAddrOf:            make(map[*types.Var]map[*types.Var]bool),
		mutatedParams:        make(map[int]bool),
		returnedParamOrigins: make(map[int]bool),
		blockers:             make(map[string]bool),
		directCallees:        make(map[string]bool),
	}
	idx := 0
	regFieldList := func(fl *ast.FieldList) {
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
					fa.paramIndex[v] = idx
					if _, isSig := v.Type().Underlying().(*types.Signature); isSig {
						fa.paramFuncs[v] = true
						if cb, bound := bindings[idx]; bound {
							fa.boundFuncs[v] = cb
						}
					}
				}
				idx++
			}
		}
	}
	if fd != nil {
		regFieldList(fd.Recv)
		regFieldList(fd.Type.Params)
		fa.namedResults = extractNamedResults(fd.Type.Results, lp.info)
	}
	return fa
}

func (fa *funcAnalyzer) finalize(key string, paramCount int) funcResult {
	paramAliasOnly := false
	if len(fa.mutatedParams) > 0 {
		leaksMutParam := false
		for idx := range fa.mutatedParams {
			if fa.returnedParamOrigins[idx] {
				leaksMutParam = true
				break
			}
		}
		if leaksMutParam {
			if statusRank(fa.status) <= statusRank(PureIsolatedMut) && !fa.mutatesGlobals && !fa.escapesGlobals && !fa.readsNonSentinelGlob {
				paramAliasOnly = true
			}
			reason := fa.paramMutReason
			if reason == "" {
				reason = "mutates caller parameter and returns aliasing reference"
			} else {
				reason += " and returns aliasing reference"
			}
			fa.degradeWithBlocker(Impure, reason, "param-alias:"+key)
		} else {
			reason := fa.paramMutReason
			if reason == "" {
				reason = "mutates caller-supplied parameter storage only"
			}
			fa.degrade(PureIsolatedMut, reason)
		}
	}
	var ro []bool
	if paramCount > 0 {
		ro = make([]bool, paramCount)
		for i := 0; i < paramCount; i++ {
			ro[i] = !fa.mutatedParams[i]
		}
	}
	return funcResult{
		status:               fa.status,
		reason:               fa.reason,
		readOnlyParams:       ro,
		blockers:             fa.blockers,
		directCallees:        fa.directCallees,
		mutatesGlobals:       fa.mutatesGlobals,
		escapesGlobals:       fa.escapesGlobals,
		paramAliasOnly:       paramAliasOnly,
		readsNonSentinelGlob: fa.readsNonSentinelGlob,
	}
}

func (fa *funcAnalyzer) summarizeFuncLit(fl *ast.FuncLit) cbBinding {
	sub := &funcAnalyzer{
		s:                    fa.s,
		lp:                   fa.lp,
		isInit:               fa.isInit,
		scopeStart:           fl.Pos(),
		scopeEnd:             fl.End(),
		status:               PureTotal,
		paramIndex:           make(map[*types.Var]int),
		paramFuncs:           make(map[*types.Var]bool, len(fa.paramFuncs)),
		boundFuncs:           make(map[*types.Var]cbBinding, len(fa.boundFuncs)),
		ambigFuncs:           make(map[*types.Var]bool),
		namedResults:         extractNamedResults(fl.Type.Results, fa.lp.info),
		varAliasParam:        make(map[*types.Var]map[int]bool),
		varAliasGlob:         make(map[*types.Var]map[*types.Var]bool),
		varAddrOf:            make(map[*types.Var]map[*types.Var]bool),
		mutatedParams:        make(map[int]bool),
		returnedParamOrigins: make(map[int]bool),
		blockers:             make(map[string]bool),
		directCallees:        make(map[string]bool),
	}
	for k, v := range fa.paramFuncs {
		sub.paramFuncs[k] = v
	}
	for k, v := range fa.boundFuncs {
		sub.boundFuncs[k] = v
	}
	paramCount := 0
	if fl.Type != nil && fl.Type.Params != nil {
		for _, field := range fl.Type.Params.List {
			if len(field.Names) == 0 {
				paramCount++
				continue
			}
			for _, nm := range field.Names {
				if v, ok := fa.lp.info.Defs[nm].(*types.Var); ok {
					sub.paramIndex[v] = paramCount
					delete(sub.paramFuncs, v)
					delete(sub.boundFuncs, v)
				}
				paramCount++
			}
		}
	}
	sub.visitBlock(fl.Body)
	res := sub.finalize("funclit", paramCount)
	return cbBinding{
		kind:      cbFuncLit,
		key:       formatLitKey(res.status, res.readOnlyParams),
		litRO:     res.readOnlyParams,
		litStatus: res.status,
		litReason: res.reason,
	}
}

func (fa *funcAnalyzer) isImmutableSentinelVar(v *types.Var) bool {
	if v == nil || v.Pkg() == nil {
		return false
	}
	if v.Pkg() == fa.lp.pkg {
		fa.lp.ensureMutatedGlobals()
		return fa.lp.immutableSentinels[v]
	}
	dep := fa.s.loadPackage(v.Pkg().Path())
	if dep.loadErr != "" || len(dep.typeErrors) > 0 {
		return false
	}
	return dep.isImmutableSentinel(v)
}

func (fa *funcAnalyzer) checkGlobalRead(v *types.Var) {
	if v == nil || v.Parent() == nil || v.Pkg() == nil || v.Parent() != v.Pkg().Scope() {
		return
	}
	if v.Pkg() == fa.lp.pkg {
		fa.lp.ensureMutatedGlobals()
		if fa.lp.immutableSentinels[v] {
			return
		}
		if isPointerOrRef(v.Type()) {
			fa.readsNonSentinelGlob = true
		}
		if fa.lp.mutatedGlobals[v] && !fa.isInit {
			fa.degradeWithBlocker(Impure, fmt.Sprintf("reads mutable package global %s", v.Name()), "global:"+v.Pkg().Path()+"."+v.Name())
		}
		return
	}
	dep := fa.s.loadPackage(v.Pkg().Path())
	if dep.loadErr != "" {
		fa.degradeWithBlocker(Impure, fmt.Sprintf("reads mutable external global %s.%s", v.Pkg().Path(), v.Name()), "global:"+v.Pkg().Path()+"."+v.Name())
		return
	}
	if len(dep.typeErrors) > 0 {
		fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("type-checker error in %s: %s", dep.importPath, dep.typeErrors[0]), "typeerr:"+dep.importPath)
		return
	}
	if dep.isImmutableSentinel(v) {
		return
	}
	if isPointerOrRef(v.Type()) {
		fa.readsNonSentinelGlob = true
	}
	if dep.isMutatedGlobal(v) {
		fa.degradeWithBlocker(Impure, fmt.Sprintf("reads mutable external global %s.%s", v.Pkg().Path(), v.Name()), "global:"+v.Pkg().Path()+"."+v.Name())
	}
}

func (fa *funcAnalyzer) degrade(st Status, reason string) {
	fa.status, fa.reason = worse(fa.status, fa.reason, st, reason)
	if statusRank(st) >= statusRank(Conditional) && len(fa.blockers) == 0 && reason != "" {
		fa.blockers[reason] = true
	}
}

func (fa *funcAnalyzer) degradeWithBlocker(st Status, reason, blocker string) {
	fa.status, fa.reason = worse(fa.status, fa.reason, st, reason)
	if statusRank(st) >= statusRank(Conditional) && blocker != "" {
		fa.blockers[blocker] = true
	}
}

func (fa *funcAnalyzer) recordParamMutation(idx int, desc string) {
	fa.mutatedParams[idx] = true
	if fa.paramMutReason == "" {
		fa.paramMutReason = desc
	}
}

func (fa *funcAnalyzer) recordGlobalMutation(g *types.Var, reason string) {
	if g == nil || (fa.isInit && g.Pkg() == fa.lp.pkg) {
		return
	}
	fa.mutatesGlobals = true
	fa.degradeWithBlocker(Impure, reason, "global:"+g.Pkg().Path()+"."+g.Name())
}

func (fa *funcAnalyzer) recordMutation(target ast.Expr, desc string) {
	switch t := unwrapParens(target).(type) {
	case *ast.Ident:
		if v, ok := fa.lp.info.Uses[t].(*types.Var); ok {
			if v.Parent() != nil && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
				fa.recordGlobalMutation(v, fmt.Sprintf("mutates package global %s.%s", v.Pkg().Path(), v.Name()))
			}
		}
	case *ast.SelectorExpr:
		if v, ok := fa.lp.info.Uses[t.Sel].(*types.Var); ok {
			if v.Parent() != nil && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
				fa.mutatesGlobals = true
				fa.degradeWithBlocker(Impure, fmt.Sprintf("mutates external global %s.%s", v.Pkg().Path(), v.Name()), "global:"+v.Pkg().Path()+"."+v.Name())
				return
			}
		}
		if isDirectPtr(fa.lp.info.TypeOf(t.X)) {
			for _, g := range sortedVars(fa.exprGlobalOrigins(t.X)) {
				fa.recordGlobalMutation(g, fmt.Sprintf("mutates global %s via selector", g.Name()))
			}
			for idx := range fa.exprParamOrigins(t.X) {
				fa.recordParamMutation(idx, desc)
			}
		} else if fa.lp.info.Selections[t] != nil {
			fa.recordMutation(t.X, desc)
		}
	case *ast.IndexExpr:
		if isMutableIndexTarget(fa.lp.info.TypeOf(t.X)) {
			for _, g := range sortedVars(fa.exprGlobalOrigins(t.X)) {
				fa.recordGlobalMutation(g, fmt.Sprintf("mutates global %s element", g.Name()))
			}
			for idx := range fa.exprParamOrigins(t.X) {
				fa.recordParamMutation(idx, desc)
			}
		} else if xt := fa.lp.info.TypeOf(t.X); xt != nil {
			if _, isArr := xt.Underlying().(*types.Array); isArr {
				fa.recordMutation(t.X, desc)
			}
		}
	case *ast.StarExpr:
		for _, g := range sortedVars(fa.exprGlobalOrigins(t.X)) {
			fa.recordGlobalMutation(g, fmt.Sprintf("mutates global %s via pointer dereference", g.Name()))
		}
		for idx := range fa.exprParamOrigins(t.X) {
			fa.recordParamMutation(idx, desc)
		}
	}
}

func (fa *funcAnalyzer) visitBlock(b *ast.BlockStmt) {
	if b == nil {
		return
	}
	for _, st := range b.List {
		fa.visitStmt(st)
	}
}

func (fa *funcAnalyzer) visitStmt(st ast.Stmt) {
	if st == nil {
		return
	}
	switch x := st.(type) {
	case *ast.BlockStmt:
		fa.visitBlock(x)
	case *ast.EmptyStmt, *ast.BranchStmt:
	case *ast.LabeledStmt:
		fa.visitStmt(x.Stmt)
	case *ast.ExprStmt:
		fa.visitExpr(x.X)
	case *ast.DeclStmt:
		gd, ok := x.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return
		}
		for _, spec := range gd.Specs {
			vs := spec.(*ast.ValueSpec)
			for _, val := range vs.Values {
				fa.visitExpr(val)
			}
			for i, nm := range vs.Names {
				if nm.Name == "_" {
					continue
				}
				var rhs ast.Expr
				if i < len(vs.Values) {
					rhs = vs.Values[i]
				} else if len(vs.Values) == 1 && len(vs.Names) > 1 {
					rhs = vs.Values[0]
				}
				if rhs != nil {
					if v, ok := fa.lp.info.Defs[nm].(*types.Var); ok {
						fa.trackAssign(v, rhs)
					}
				}
			}
		}
	case *ast.AssignStmt:
		for _, r := range x.Rhs {
			fa.visitExpr(r)
		}
		for i, l := range x.Lhs {
			ul := unwrapParens(l)
			fa.recordMutation(ul, "mutates parameter storage")
			var rhs ast.Expr
			if i < len(x.Rhs) {
				rhs = x.Rhs[i]
			} else if len(x.Rhs) == 1 && len(x.Lhs) > 1 {
				rhs = x.Rhs[0]
			}
			if _, isIdent := ul.(*ast.Ident); !isIdent {
				fa.visitExpr(ul)
				if _, ok := ul.(*ast.IndexExpr); ok {
					fa.degrade(PurePartial, "index assignment")
				}
				if rhs != nil {
					fa.trackNonIdentAssign(ul, rhs)
				}
				continue
			}
			id := ul.(*ast.Ident)
			if id.Name != "_" {
				var v *types.Var
				if d, ok := fa.lp.info.Defs[id].(*types.Var); ok {
					v = d
				} else if u, ok := fa.lp.info.Uses[id].(*types.Var); ok {
					v = u
				}
				if v != nil && rhs != nil {
					fa.trackAssign(v, rhs)
				}
			}
		}
	case *ast.IncDecStmt:
		fa.recordMutation(x.X, "mutates parameter via inc/dec")
		fa.visitExpr(x.X)
	case *ast.ReturnStmt:
		if len(x.Results) == 0 {
			for _, rv := range fa.namedResults {
				if !isPointerOrRef(rv.Type()) {
					continue
				}
				for _, g := range sortedVars(fa.varAliasGlob[rv]) {
					if !fa.isImmutableSentinelVar(g) {
						fa.escapesGlobals = true
						fa.degradeWithBlocker(Impure, fmt.Sprintf("returns reference aliasing package global %s", g.Name()), "global:"+g.Pkg().Path()+"."+g.Name())
					}
				}
				fa.returnedParamOrigins = mergeIntSets(fa.returnedParamOrigins, fa.varAliasParam[rv])
			}
			return
		}
		for _, r := range x.Results {
			fa.visitExpr(r)
			if isPointerOrRefOrTuple(fa.lp.info.TypeOf(r)) {
				for _, g := range sortedVars(fa.exprGlobalOrigins(r)) {
					if !fa.isImmutableSentinelVar(g) {
						fa.escapesGlobals = true
						fa.degradeWithBlocker(Impure, fmt.Sprintf("returns reference aliasing package global %s", g.Name()), "global:"+g.Pkg().Path()+"."+g.Name())
					}
				}
				fa.returnedParamOrigins = mergeIntSets(fa.returnedParamOrigins, fa.exprParamOrigins(r))
			}
		}
	case *ast.IfStmt:
		fa.visitStmt(x.Init)
		if tv, ok := fa.lp.info.Types[x.Cond]; ok && tv.Value != nil && tv.Value.Kind() == constant.Bool {
			if constant.BoolVal(tv.Value) {
				fa.visitBlock(x.Body)
			} else {
				fa.visitStmt(x.Else)
			}
			return
		}
		fa.visitExpr(x.Cond)
		fa.visitBlock(x.Body)
		fa.visitStmt(x.Else)
	case *ast.SwitchStmt:
		fa.visitStmt(x.Init)
		fa.visitExpr(x.Tag)
		var tagConst constant.Value
		if x.Tag != nil {
			tagConst = fa.lp.info.Types[x.Tag].Value
		} else {
			tagConst = constant.MakeBool(true)
		}
		visitClausesFrom := func(start int) {
			for j := start; j < len(x.Body.List); j++ {
				c := x.Body.List[j].(*ast.CaseClause)
				for _, s := range c.Body {
					fa.visitStmt(s)
				}
				if !clauseEndsWithFallthrough(c.Body) {
					break
				}
			}
		}
		matchedConst := false
		defaultIdx := -1
		visitedDefault := false
		for i, item := range x.Body.List {
			cc := item.(*ast.CaseClause)
			if len(cc.List) == 0 {
				defaultIdx = i
				if tagConst == nil {
					visitedDefault = true
					for _, s := range cc.Body {
						fa.visitStmt(s)
					}
				}
				continue
			}
			if tagConst != nil {
				allConst := true
				hit := false
				for _, ce := range cc.List {
					cv := fa.lp.info.Types[ce].Value
					if cv == nil {
						allConst = false
						break
					}
					if constant.Compare(tagConst, token.EQL, cv) {
						hit = true
					}
				}
				if allConst {
					if hit {
						matchedConst = true
						visitClausesFrom(i)
						return
					}
					continue
				}
				tagConst = nil
				if defaultIdx >= 0 && !visitedDefault {
					visitedDefault = true
					for _, s := range x.Body.List[defaultIdx].(*ast.CaseClause).Body {
						fa.visitStmt(s)
					}
				}
			}
			for _, ce := range cc.List {
				fa.visitExpr(ce)
			}
			for _, s := range cc.Body {
				fa.visitStmt(s)
			}
		}
		if tagConst != nil && !matchedConst && defaultIdx >= 0 {
			visitClausesFrom(defaultIdx)
		}
	case *ast.TypeSwitchStmt:
		fa.visitStmt(x.Init)
		fa.visitStmt(x.Assign)
		var switchRHS ast.Expr
		if as, ok := x.Assign.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
			switchRHS = as.Rhs[0]
			if ta, ok := unwrapParens(switchRHS).(*ast.TypeAssertExpr); ok {
				switchRHS = ta.X
			}
			if id, ok := unwrapParens(as.Lhs[0]).(*ast.Ident); ok && id.Name != "_" {
				if v, ok := fa.lp.info.Defs[id].(*types.Var); ok && switchRHS != nil {
					fa.trackAssign(v, switchRHS)
				}
			}
		}
		if x.Body != nil {
			for _, item := range x.Body.List {
				if cc, ok := item.(*ast.CaseClause); ok && switchRHS != nil {
					if v, ok := fa.lp.info.Implicits[cc].(*types.Var); ok {
						fa.trackAssign(v, switchRHS)
					}
				}
				fa.visitStmt(item)
			}
		}
	case *ast.CaseClause:
		for _, e := range x.List {
			fa.visitExpr(e)
		}
		for _, s := range x.Body {
			fa.visitStmt(s)
		}
	case *ast.ForStmt:
		fa.visitStmt(x.Init)
		converged := false
		for iter := 0; iter < 8; iter++ {
			before := fa.loopStateFingerprint()
			fa.visitExpr(x.Cond)
			fa.visitBlock(x.Body)
			fa.visitStmt(x.Post)
			if fa.loopStateFingerprint() == before {
				converged = true
				break
			}
		}
		if !converged {
			fa.degradeWithBlocker(Inconclusive, "for-loop alias/mutation analysis did not converge within iteration bound", "loop-fixpoint")
		}
	case *ast.RangeStmt:
		var rangeType types.Type
		if tv, ok := fa.lp.info.Types[x.X]; ok {
			rangeType = tv.Type
		}
		if rangeType != nil {
			if tp, isTP := types.Unalias(rangeType).(*types.TypeParam); isTP {
				fa.visitExpr(x.X)
				switch classifyGenericRange(tp) {
				case genericRangeMap:
					fa.degradeWithBlocker(Impure, "map iteration order is nondeterministic", "map-range")
				case genericRangeUnsupported:
					fa.degradeWithBlocker(Inconclusive, "generic type parameters outside verified purity subset", "generic-range")
				}
			} else {
				switch rangeType.Underlying().(type) {
				case *types.Map:
					fa.visitExpr(x.X)
					fa.degradeWithBlocker(Impure, "map iteration order is nondeterministic", "map-range")
				case *types.Chan:
					fa.visitExpr(x.X)
					fa.degrade(Impure, "channel receive in range")
				case *types.Signature:
					fa.visitRangeFunc(x.X)
				default:
					fa.visitExpr(x.X)
				}
			}
		} else {
			fa.visitExpr(x.X)
		}
		converged := false
		for iter := 0; iter < 8; iter++ {
			before := fa.loopStateFingerprint()
			for _, target := range []ast.Expr{x.Key, x.Value} {
				if target == nil {
					continue
				}
				if x.Tok == token.ASSIGN {
					fa.recordMutation(target, "mutates parameter storage in range")
				}
				if _, isID := unwrapParens(target).(*ast.Ident); !isID {
					fa.trackNonIdentAssign(unwrapParens(target), x.X)
				} else if id, ok := unwrapParens(target).(*ast.Ident); ok && id.Name != "_" {
					var v *types.Var
					if d, ok := fa.lp.info.Defs[id].(*types.Var); ok {
						v = d
					} else if u, ok := fa.lp.info.Uses[id].(*types.Var); ok {
						v = u
					}
					if v != nil && isPointerOrRef(v.Type()) {
						fa.trackAssign(v, x.X)
						if rangeType != nil {
							if _, isSig := rangeType.Underlying().(*types.Signature); isSig {
								fa.trackRangeFuncOrigin(v, x.X)
							}
						}
					}
				}
			}
			fa.visitBlock(x.Body)
			if fa.loopStateFingerprint() == before {
				converged = true
				break
			}
		}
		if !converged {
			fa.degradeWithBlocker(Inconclusive, "range-loop alias/mutation analysis did not converge within iteration bound", "loop-fixpoint")
		}
	case *ast.GoStmt:
		fa.degrade(Impure, "launches goroutine")
	case *ast.SendStmt:
		fa.degrade(Impure, "channel send")
	case *ast.SelectStmt:
		fa.degrade(Impure, "channel select")
	case *ast.DeferStmt:
		fa.degrade(Inconclusive, "defer statement")
	default:
		fa.degrade(Inconclusive, fmt.Sprintf("unsupported statement %T", st))
	}
}

type genericRangeClass int

const (
	genericRangeSafe genericRangeClass = iota
	genericRangeMap
	genericRangeUnsupported
)

func classifyGenericRange(tp *types.TypeParam) genericRangeClass {
	iface, ok := tp.Underlying().(*types.Interface)
	if !ok || iface.NumEmbeddeds() == 0 {
		return genericRangeUnsupported
	}
	var terms []*types.Term
	var collect func(t types.Type) bool
	collect = func(t types.Type) bool {
		switch u := t.(type) {
		case *types.Union:
			for i := 0; i < u.Len(); i++ {
				terms = append(terms, u.Term(i))
			}
			return true
		case *types.Interface:
			if u.NumEmbeddeds() == 0 {
				return false
			}
			for i := 0; i < u.NumEmbeddeds(); i++ {
				if !collect(u.EmbeddedType(i)) {
					return false
				}
			}
			return true
		default:
			terms = append(terms, types.NewTerm(false, t))
			return true
		}
	}
	if !collect(iface) || len(terms) == 0 {
		return genericRangeUnsupported
	}
	allMap := true
	allSafe := true
	for _, tm := range terms {
		switch u := tm.Type().Underlying().(type) {
		case *types.Map:
			allSafe = false
		case *types.Slice, *types.Array:
			allMap = false
		case *types.Basic:
			allMap = false
			if u.Info()&(types.IsString|types.IsInteger) == 0 {
				allSafe = false
			}
		default:
			allMap = false
			allSafe = false
		}
	}
	if allMap {
		return genericRangeMap
	}
	if allSafe {
		return genericRangeSafe
	}
	return genericRangeUnsupported
}

func (fa *funcAnalyzer) visitRangeFunc(expr ast.Expr) {
	rx := unwrapParens(expr)
	if fl, ok := rx.(*ast.FuncLit); ok {
		var yieldVar *types.Var
		if fl.Type != nil && fl.Type.Params != nil && len(fl.Type.Params.List) > 0 && len(fl.Type.Params.List[0].Names) > 0 {
			yieldVar, _ = fa.lp.info.Defs[fl.Type.Params.List[0].Names[0]].(*types.Var)
		}
		var prev cbBinding
		var hadPrev bool
		if yieldVar != nil {
			prev, hadPrev = fa.boundFuncs[yieldVar]
			fa.boundFuncs[yieldVar] = cbBinding{kind: cbYield, key: "yield"}
		}
		fa.visitBlock(fl.Body)
		if yieldVar != nil {
			if hadPrev {
				fa.boundFuncs[yieldVar] = prev
			} else {
				delete(fa.boundFuncs, yieldVar)
			}
		}
		return
	}

	target, unsafeTypeArg := fa.unwrapCallFun(rx)
	if unsafeTypeArg {
		fa.degrade(Inconclusive, "unsafe type argument")
	}
	yieldBind := cbBinding{kind: cbYield, key: "yield"}
	if id, ok := target.(*ast.Ident); ok {
		switch obj := fa.lp.info.Uses[id].(type) {
		case *types.Var:
			if cb, bound := fa.boundFuncs[obj]; bound {
				if cb.kind == cbStaticFunc {
					fa.invokeResolved(cb.lp, cb.fn, nil, nil, map[int]cbBinding{0: yieldBind})
				} else if cb.kind == cbFuncLit && statusRank(cb.litStatus) > statusRank(PureTotal) {
					fa.degrade(cb.litStatus, cb.litReason)
				}
			} else if fa.paramFuncs[obj] {
				fa.degrade(Conditional, fmt.Sprintf("range over callback iterator parameter %s", obj.Name()))
			} else {
				fa.degrade(Inconclusive, fmt.Sprintf("range over dynamic function iterator %s", obj.Name()))
			}
			return
		case *types.Func:
			fa.invokeStatic(obj, nil, nil, map[int]cbBinding{0: yieldBind})
			return
		}
	}
	if sel, ok := target.(*ast.SelectorExpr); ok {
		if tsel, ok := fa.lp.info.Selections[sel]; ok {
			fa.visitExpr(sel.X)
			if _, isIface := tsel.Recv().Underlying().(*types.Interface); isIface {
				fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("range over dynamic interface iterator %s", sel.Sel.Name), "iface:"+tsel.Recv().String()+"."+sel.Sel.Name)
				return
			}
			if fn, ok := tsel.Obj().(*types.Func); ok {
				fa.invokeStatic(fn, sel.X, nil, map[int]cbBinding{1: yieldBind})
				return
			}
			fa.degrade(Inconclusive, fmt.Sprintf("range over dynamic method iterator %s", sel.Sel.Name))
			return
		}
		if obj := fa.lp.info.Uses[sel.Sel]; obj != nil {
			if pkg := obj.Pkg(); pkg != nil && (pkg.Path() == "unsafe" || pkg.Path() == "reflect") {
				fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("range over %s.%s", pkg.Path(), obj.Name()), pkg.Path()+"."+obj.Name())
				return
			}
			if fn, ok := obj.(*types.Func); ok {
				fa.invokeStatic(fn, nil, nil, map[int]cbBinding{0: yieldBind})
				return
			}
		}
	}
	fa.visitExpr(expr)
	fa.degrade(Inconclusive, "range over dynamic function iterator")
}

type loopStateSig struct {
	paramAliases int
	globAliases  int
	addrEdges    int
	mutParams    int
	retOrigins   int
	status       Status
	mutGlob      bool
	escGlob      bool
	readGlob     bool
}

func (fa *funcAnalyzer) loopStateFingerprint() loopStateSig {
	pa := 0
	for _, m := range fa.varAliasParam {
		pa += len(m)
	}
	ga := 0
	for _, m := range fa.varAliasGlob {
		ga += len(m)
	}
	ae := 0
	for _, m := range fa.varAddrOf {
		ae += len(m)
	}
	return loopStateSig{
		paramAliases: pa,
		globAliases:  ga,
		addrEdges:    ae,
		mutParams:    len(fa.mutatedParams),
		retOrigins:   len(fa.returnedParamOrigins),
		status:       fa.status,
		mutGlob:      fa.mutatesGlobals,
		escGlob:      fa.escapesGlobals,
		readGlob:     fa.readsNonSentinelGlob,
	}
}
