package puritycore

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
)

func (fa *funcAnalyzer) visitExpr(e ast.Expr) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *ast.BasicLit:
	case *ast.Ident:
		obj := fa.lp.info.Uses[x]
		if obj == nil {
			return
		}
		if pkg := obj.Pkg(); pkg != nil && (pkg.Path() == "unsafe" || pkg.Path() == "reflect") {
			fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("references %s.%s", pkg.Path(), obj.Name()), pkg.Path()+"."+obj.Name())
			return
		}
		if v, ok := obj.(*types.Var); ok {
			fa.checkGlobalRead(v)
		}
	case *ast.ParenExpr:
		fa.visitExpr(x.X)
	case *ast.SelectorExpr:
		if sel, ok := fa.lp.info.Selections[x]; ok {
			fa.visitExpr(x.X)
			if sel.Indirect() {
				fa.degrade(PurePartial, "indirect field selection")
			}
			return
		}
		if obj := fa.lp.info.Uses[x.Sel]; obj != nil {
			if pkg := obj.Pkg(); pkg != nil && (pkg.Path() == "unsafe" || pkg.Path() == "reflect") {
				fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("references %s.%s", pkg.Path(), obj.Name()), pkg.Path()+"."+obj.Name())
				return
			}
			if v, ok := obj.(*types.Var); ok {
				fa.checkGlobalRead(v)
			}
		}
	case *ast.UnaryExpr:
		if x.Op == token.ARROW {
			fa.degrade(Impure, "channel receive")
		}
		fa.visitExpr(x.X)
	case *ast.BinaryExpr:
		fa.visitExpr(x.X)
		fa.visitExpr(x.Y)
		if x.Op == token.QUO || x.Op == token.REM {
			yv := fa.lp.info.Types[x.Y].Value
			if yv == nil || yv.Kind() != constant.Int || constant.Sign(yv) == 0 {
				fa.degrade(PurePartial, "division/remainder may trap on zero or overflow")
			}
		}
	case *ast.StarExpr:
		fa.visitExpr(x.X)
		fa.degrade(PurePartial, "pointer dereference")
	case *ast.IndexExpr:
		fa.visitExpr(x.X)
		if tv, ok := fa.lp.info.Types[x.Index]; ok && tv.IsType() {
			if typeContainsUnsafe(tv.Type, make(map[types.Type]bool)) {
				fa.degrade(Inconclusive, "unsafe type argument")
			}
			return
		}
		fa.visitExpr(x.Index)
		if tp := fa.lp.info.TypeOf(x.X); tp != nil {
			if _, isMap := tp.Underlying().(*types.Map); !isMap {
				fa.degrade(PurePartial, "slice/array/string indexing")
			}
		}
	case *ast.IndexListExpr:
		fa.visitExpr(x.X)
		for _, idx := range x.Indices {
			if tv, ok := fa.lp.info.Types[idx]; ok && tv.IsType() && typeContainsUnsafe(tv.Type, make(map[types.Type]bool)) {
				fa.degrade(Inconclusive, "unsafe type argument")
			}
		}
	case *ast.SliceExpr:
		fa.visitExpr(x.X)
		fa.visitExpr(x.Low)
		fa.visitExpr(x.High)
		fa.visitExpr(x.Max)
		fa.degrade(PurePartial, "slice bounds operation")
	case *ast.TypeAssertExpr:
		fa.visitExpr(x.X)
		fa.degrade(PurePartial, "type assertion")
	case *ast.CompositeLit:
		for _, elt := range x.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				fa.visitExpr(kv.Key)
				fa.visitExpr(kv.Value)
			} else {
				fa.visitExpr(elt)
			}
		}
	case *ast.KeyValueExpr:
		fa.visitExpr(x.Key)
		fa.visitExpr(x.Value)
	case *ast.FuncLit:
		savedNamed := fa.namedResults
		fa.namedResults = extractNamedResults(x.Type.Results, fa.lp.info)
		fa.visitBlock(x.Body)
		fa.namedResults = savedNamed
	case *ast.CallExpr:
		fa.visitCall(x)
	}
}

func (fa *funcAnalyzer) unwrapCallFun(e ast.Expr) (ast.Expr, bool) {
	unsafeArg := false
	for {
		switch x := e.(type) {
		case *ast.ParenExpr:
			e = x.X
		case *ast.IndexExpr:
			if tv, ok := fa.lp.info.Types[x.Index]; ok && tv.IsType() {
				if typeContainsUnsafe(tv.Type, make(map[types.Type]bool)) {
					unsafeArg = true
				}
				e = x.X
				continue
			}
			return e, unsafeArg
		case *ast.IndexListExpr:
			if len(x.Indices) > 0 {
				if tv, ok := fa.lp.info.Types[x.Indices[0]]; ok && tv.IsType() {
					for _, idx := range x.Indices {
						if itv, ok := fa.lp.info.Types[idx]; ok && itv.Type != nil && typeContainsUnsafe(itv.Type, make(map[types.Type]bool)) {
							unsafeArg = true
						}
					}
					e = x.X
					continue
				}
			}
			return e, unsafeArg
		default:
			return e, unsafeArg
		}
	}
}

func (fa *funcAnalyzer) visitCall(call *ast.CallExpr) {
	if tv, ok := fa.lp.info.Types[call.Fun]; ok && tv.IsType() {
		if typeContainsUnsafe(tv.Type, make(map[types.Type]bool)) {
			fa.degrade(Inconclusive, "unsafe pointer conversion")
		}
		for _, a := range call.Args {
			fa.visitExpr(a)
		}
		return
	}
	for _, a := range call.Args {
		fa.visitExpr(a)
	}

	funExpr, unsafeTypeArg := fa.unwrapCallFun(call.Fun)
	if unsafeTypeArg {
		fa.degrade(Inconclusive, "unsafe type argument")
	}

	if id, ok := funExpr.(*ast.Ident); ok {
		if b, isB := fa.lp.info.Uses[id].(*types.Builtin); isB {
			fa.handleBuiltin(b.Name(), call)
			return
		}
		if v, isV := fa.lp.info.Uses[id].(*types.Var); isV {
			if cb, bound := fa.boundFuncs[v]; bound {
				fa.invokeBoundCallback(cb, call.Args)
				return
			}
			if fa.paramFuncs[v] {
				fa.degrade(Conditional, fmt.Sprintf("invokes callback parameter %s", v.Name()))
			} else {
				fa.degrade(Inconclusive, fmt.Sprintf("dynamic call through variable %s", v.Name()))
			}
			return
		}
		if fn, isF := fa.lp.info.Uses[id].(*types.Func); isF {
			fa.invokeStatic(fn, nil, call.Args, nil)
			return
		}
	}

	if sel, ok := funExpr.(*ast.SelectorExpr); ok {
		if tsel, ok := fa.lp.info.Selections[sel]; ok {
			if tsel.Kind() == types.MethodExpr {
				if _, isIface := tsel.Recv().Underlying().(*types.Interface); isIface {
					fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("dynamic interface dispatch %s", sel.Sel.Name), "iface:"+tsel.Recv().String()+"."+sel.Sel.Name)
					return
				}
				if fn, ok := tsel.Obj().(*types.Func); ok {
					fa.invokeStatic(fn, nil, call.Args, nil)
					return
				}
				fa.degrade(Inconclusive, fmt.Sprintf("dynamic method/field call %s", sel.Sel.Name))
				return
			}
			fa.visitExpr(sel.X)
			if _, isIface := tsel.Recv().Underlying().(*types.Interface); isIface {
				fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("dynamic interface dispatch %s", sel.Sel.Name), "iface:"+tsel.Recv().String()+"."+sel.Sel.Name)
				return
			}
			if fn, ok := tsel.Obj().(*types.Func); ok {
				fa.invokeStatic(fn, sel.X, call.Args, nil)
				return
			}
			fa.degrade(Inconclusive, fmt.Sprintf("dynamic method/field call %s", sel.Sel.Name))
			return
		}
		if obj := fa.lp.info.Uses[sel.Sel]; obj != nil {
			if pkg := obj.Pkg(); pkg != nil && (pkg.Path() == "unsafe" || pkg.Path() == "reflect") {
				fa.degradeWithBlocker(Inconclusive, fmt.Sprintf("calls %s.%s", pkg.Path(), obj.Name()), pkg.Path()+"."+obj.Name())
				return
			}
			if fn, ok := obj.(*types.Func); ok {
				fa.invokeStatic(fn, nil, call.Args, nil)
				return
			}
			fa.degrade(Inconclusive, fmt.Sprintf("dynamic call %s", sel.Sel.Name))
			return
		}
	}
	if fl, ok := funExpr.(*ast.FuncLit); ok {
		cb := fa.summarizeFuncLit(fl)
		savedNamed := fa.namedResults
		fa.namedResults = extractNamedResults(fl.Type.Results, fa.lp.info)
		fa.visitBlock(fl.Body)
		fa.namedResults = savedNamed
		fa.invokeBoundCallback(cb, call.Args)
		return
	}
	fa.degrade(Inconclusive, "dynamic function call")
}

func (fa *funcAnalyzer) invokeBoundCallback(cb cbBinding, args []ast.Expr) {
	switch cb.kind {
	case cbStaticFunc:
		fa.invokeResolved(cb.lp, cb.fn, nil, args, nil)
	case cbFuncLit:
		for i, arg := range args {
			if !isPointerOrRef(fa.lp.info.TypeOf(arg)) {
				continue
			}
			if i < len(cb.litRO) && cb.litRO[i] {
				continue
			}
			for _, g := range sortedVars(fa.exprGlobalOrigins(arg)) {
				fa.recordGlobalMutation(g, fmt.Sprintf("passes global %s to non-read-only callback literal param", g.Name()))
			}
			for idx := range fa.exprParamOrigins(arg) {
				fa.recordParamMutation(idx, "passes parameter to non-read-only callback literal param")
			}
		}
		if cb.litStatus == PureIsolatedMut {
			if isFreshLocalOnly(fa, args, cb.litRO) {
				fa.degrade(PurePartial, "local isolated mutation in callback literal")
			} else {
				fa.degrade(PurePartial, "isolated mutation in callback literal")
			}
			return
		}
		if statusRank(cb.litStatus) > statusRank(PureTotal) {
			fa.degrade(cb.litStatus, cb.litReason)
		}
	case cbYield:
		for _, arg := range args {
			if !isPointerOrRef(fa.lp.info.TypeOf(arg)) {
				continue
			}
			for _, g := range sortedVars(fa.exprGlobalOrigins(arg)) {
				if !fa.isImmutableSentinelVar(g) && !(fa.isInit && g.Pkg() == fa.lp.pkg) {
					fa.escapesGlobals = true
					fa.degradeWithBlocker(Impure, fmt.Sprintf("yields reference aliasing package global %s", g.Name()), "global:"+g.Pkg().Path()+"."+g.Name())
				}
			}
		}
	}
}

func (fa *funcAnalyzer) handleBuiltin(name string, call *ast.CallExpr) {
	switch name {
	case "len", "cap", "complex", "real", "imag", "new", "make", "min", "max":
	case "panic":
		fa.degrade(PurePartial, "explicit panic")
	case "close", "print", "println":
		fa.degrade(Impure, fmt.Sprintf("impure builtin %s", name))
	case "recover":
		fa.degrade(Inconclusive, "recover builtin")
	case "delete", "copy", "clear":
		if len(call.Args) > 0 {
			for _, g := range sortedVars(fa.exprGlobalOrigins(call.Args[0])) {
				fa.recordGlobalMutation(g, fmt.Sprintf("%s mutates global %s", name, g.Name()))
			}
			for idx := range fa.exprParamOrigins(call.Args[0]) {
				fa.recordParamMutation(idx, fmt.Sprintf("%s mutates caller parameter storage", name))
			}
		}
	case "append":
		if len(call.Args) > 0 && !isCapacityCappedSlice(call.Args[0]) {
			for _, g := range sortedVars(fa.exprGlobalOrigins(call.Args[0])) {
				fa.recordGlobalMutation(g, fmt.Sprintf("append on global slice %s without full-slice cap bound", g.Name()))
			}
			for idx := range fa.exprParamOrigins(call.Args[0]) {
				fa.recordParamMutation(idx, "append on parameter slice without full-slice cap bound may overwrite caller backing array")
			}
		}
	default:
		fa.degrade(Inconclusive, fmt.Sprintf("unhandled builtin %s", name))
	}
}

func (fa *funcAnalyzer) resolveTargetFunc(fn *types.Func) (*loadedPkg, *types.Func, string) {
	fn = fn.Origin()
	pkg := fn.Pkg()
	if pkg == nil {
		return nil, nil, fmt.Sprintf("dynamic call to built-in %s", fn.Name())
	}
	if pkg.Path() == "unsafe" || pkg.Path() == "reflect" {
		return nil, nil, fmt.Sprintf("calls %s.%s", pkg.Path(), fn.Name())
	}
	var targetLP *loadedPkg
	if pkg == fa.lp.pkg {
		targetLP = fa.lp
	} else {
		targetLP = fa.s.loadPackage(pkg.Path())
		if targetLP.loadErr != "" {
			return nil, nil, fmt.Sprintf("callee %s.%s unavailable: %s", pkg.Path(), fn.Name(), targetLP.loadErr)
		}
	}
	targetFn := fn
	if targetLP.pkg != pkg && targetLP.pkg != nil {
		sig := fn.Type().(*types.Signature)
		if sig.Recv() == nil {
			if f2, ok := targetLP.pkg.Scope().Lookup(fn.Name()).(*types.Func); ok {
				targetFn = f2.Origin()
			}
		} else {
			rn := namedTypeName(sig.Recv().Type())
			if tn, ok := targetLP.pkg.Scope().Lookup(rn).(*types.TypeName); ok {
				if nt, ok := types.Unalias(tn.Type()).(*types.Named); ok {
					nt = nt.Origin()
					for i := 0; i < nt.NumMethods(); i++ {
						if nt.Method(i).Name() == fn.Name() {
							targetFn = nt.Method(i).Origin()
							break
						}
					}
				}
			}
		}
	}
	return targetLP, targetFn.Origin(), ""
}

func (fa *funcAnalyzer) resolveCallbackArg(arg ast.Expr) (cbBinding, bool) {
	rx, unsafeArg := fa.unwrapCallFun(arg)
	if unsafeArg {
		return cbBinding{}, false
	}
	switch x := rx.(type) {
	case *ast.Ident:
		switch obj := fa.lp.info.Uses[x].(type) {
		case *types.Func:
			cbLP, cbFn, errMsg := fa.resolveTargetFunc(obj)
			if errMsg != "" {
				return cbBinding{}, false
			}
			return cbBinding{
				kind: cbStaticFunc,
				key:  funcKey(cbLP.importPath, cbFn),
				lp:   cbLP,
				fn:   cbFn,
			}, true
		case *types.Var:
			if cb, ok := fa.boundFuncs[obj]; ok {
				return cb, true
			}
		}
	case *ast.SelectorExpr:
		if fa.lp.info.Selections[x] == nil {
			if fn, ok := fa.lp.info.Uses[x.Sel].(*types.Func); ok {
				cbLP, cbFn, errMsg := fa.resolveTargetFunc(fn)
				if errMsg != "" {
					return cbBinding{}, false
				}
				return cbBinding{
					kind: cbStaticFunc,
					key:  funcKey(cbLP.importPath, cbFn),
					lp:   cbLP,
					fn:   cbFn,
				}, true
			}
		}
	case *ast.FuncLit:
		return fa.summarizeFuncLit(x), true
	}
	return cbBinding{}, false
}

func (fa *funcAnalyzer) invokeStatic(fn *types.Func, recv ast.Expr, args []ast.Expr, extraBindings map[int]cbBinding) {
	targetLP, targetFn, errMsg := fa.resolveTargetFunc(fn)
	if errMsg != "" {
		fa.degrade(Inconclusive, errMsg)
		return
	}
	fa.invokeResolved(targetLP, targetFn, recv, args, extraBindings)
}

func (fa *funcAnalyzer) invokeResolved(targetLP *loadedPkg, targetFn *types.Func, recv ast.Expr, args []ast.Expr, extraBindings map[int]cbBinding) {
	var allArgs []ast.Expr
	if recv != nil {
		allArgs = append(allArgs, recv)
	}
	allArgs = append(allArgs, args...)

	var bindings map[int]cbBinding
	for k, v := range extraBindings {
		if bindings == nil {
			bindings = make(map[int]cbBinding)
		}
		bindings[k] = v
	}

	multiReturnForward := false
	if len(args) == 1 {
		if tup, ok := fa.lp.info.TypeOf(args[0]).(*types.Tuple); ok && tup.Len() > 1 {
			multiReturnForward = true
		}
	}
	if !multiReturnForward {
		if fd := targetLP.funcDecls[targetFn]; fd != nil && fd.Body != nil {
			sig := targetFn.Type().(*types.Signature)
			offset := 0
			if sig.Recv() != nil {
				offset = 1
			}
			nonVar := sig.Params().Len()
			if sig.Variadic() && nonVar > 0 {
				nonVar--
			}
			for pi := 0; pi < nonVar; pi++ {
				if _, isSig := sig.Params().At(pi).Type().Underlying().(*types.Signature); !isSig {
					continue
				}
				argIdx := offset + pi
				if argIdx >= len(allArgs) {
					break
				}
				if cb, ok := fa.resolveCallbackArg(allArgs[argIdx]); ok {
					if bindings == nil {
						bindings = make(map[int]cbBinding)
					}
					bindings[argIdx] = cb
				}
			}
		}
	}

	fa.directCallees[funcKey(targetLP.importPath, targetFn)] = true
	res := fa.s.analyzeFuncSpecialized(targetLP, targetFn, bindings)
	if res.readsNonSentinelGlob {
		fa.readsNonSentinelGlob = true
	}
	pkgPath := targetLP.importPath
	targetSig, _ := targetFn.Type().(*types.Signature)
	recvIsPtr := targetSig != nil && targetSig.Recv() != nil && isDirectPtr(targetSig.Recv().Type())
	checkSingleArg := func(i int, arg ast.Expr) {
		if !isPointerOrRef(fa.lp.info.TypeOf(arg)) && !(i == 0 && recvIsPtr) {
			return
		}
		paramRO := i < len(res.readOnlyParams) && res.readOnlyParams[i]
		if !paramRO {
			for _, g := range sortedVars(fa.exprGlobalOrigins(arg)) {
				fa.recordGlobalMutation(g, fmt.Sprintf("passes global %s to non-read-only param of %s.%s", g.Name(), pkgPath, targetFn.Name()))
			}
			for idx := range fa.exprParamOrigins(arg) {
				fa.recordParamMutation(idx, fmt.Sprintf("passes parameter to non-read-only param of %s.%s", pkgPath, targetFn.Name()))
			}
		}
	}
	if multiReturnForward {
		offset := 0
		if recv != nil {
			checkSingleArg(0, recv)
			offset = 1
		}
		tup := fa.lp.info.TypeOf(args[0]).(*types.Tuple)
		for ti := 0; ti < tup.Len(); ti++ {
			if !isPointerOrRef(tup.At(ti).Type()) {
				continue
			}
			paramIdx := offset + ti
			paramRO := paramIdx < len(res.readOnlyParams) && res.readOnlyParams[paramIdx]
			if !paramRO {
				fa.degrade(Inconclusive, fmt.Sprintf("forwards multi-return reference value to non-read-only param of %s.%s", pkgPath, targetFn.Name()))
			}
		}
	} else {
		for i, arg := range allArgs {
			checkSingleArg(i, arg)
		}
	}
	if res.status == PureIsolatedMut || (res.status == Impure && res.paramAliasOnly && !multiReturnForward && isFreshLocalOnlyRecv(fa, allArgs, res.readOnlyParams, recvIsPtr)) {
		if isFreshLocalOnlyRecv(fa, allArgs, res.readOnlyParams, recvIsPtr) {
			fa.degrade(PurePartial, fmt.Sprintf("local isolated mutation on %s.%s", pkgPath, targetFn.Name()))
		} else {
			fa.degrade(PurePartial, fmt.Sprintf("isolated mutation on %s.%s", pkgPath, targetFn.Name()))
		}
		return
	}
	if statusRank(res.status) > statusRank(PureTotal) {
		reason := res.reason
		if reason == "" {
			reason = fmt.Sprintf("calls %s.%s", pkgPath, targetFn.Name())
		} else if !strings.Contains(reason, targetFn.Name()) {
			reason = fmt.Sprintf("%s.%s: %s", pkgPath, targetFn.Name(), reason)
		}
		if statusRank(res.status) >= statusRank(Conditional) {
			if len(res.blockers) > 0 {
				for b := range res.blockers {
					fa.blockers[b] = true
				}
			} else {
				fa.blockers[funcKey(pkgPath, targetFn)] = true
			}
		}
		fa.status, fa.reason = worse(fa.status, fa.reason, res.status, reason)
	}
}
