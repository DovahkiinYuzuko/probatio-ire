package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"sort"
)

// rtCopyAllowlist strictly enumerates the canonical runtime defensive-copy
// helpers permitted to wrap mutable FFI arguments in package main.
var rtCopyAllowlist = map[string]bool{
	"CopyBytes":         true,
	"CopySlice":         true,
	"CopyListToSlice":   true,
	"CopyListIntToGo":   true,
	"CopyListBytesToGo": true,
	"CopyMap":           true,
	"CopyMapToGo":       true,
	"CopyMapIntToGo":    true,
	"CopyMapBytesToGo":  true,
}

func hasGenericTypeParams(d *ast.FuncDecl, info *types.Info) bool {
	if d == nil {
		return false
	}
	if d.Type != nil && d.Type.TypeParams != nil && d.Type.TypeParams.NumFields() > 0 {
		return true
	}
	if info != nil {
		if fnObj, ok := info.Defs[d.Name].(*types.Func); ok {
			if sig, ok := fnObj.Type().(*types.Signature); ok {
				if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
					return true
				}
			}
		}
	}
	return false
}

func isValidTagAssertFresh(d *ast.FuncDecl, info *types.Info) bool {
	if d == nil || d.Recv == nil || len(d.Recv.List) != 1 || len(d.Recv.List[0].Names) != 1 || d.Body == nil || len(d.Body.List) != 1 {
		return false
	}
	if _, isValRecv := d.Recv.List[0].Type.(*ast.Ident); !isValRecv {
		return false
	}
	recvObj := info.Defs[d.Recv.List[0].Names[0]]
	if recvObj == nil || d.Type.Params == nil || d.Type.Params.NumFields() != 1 || (d.Type.Results != nil && d.Type.Results.NumFields() != 0) {
		return false
	}
	paramIdent := firstParamIdent(d.Type.Params)
	paramObj := info.Defs[paramIdent]
	if paramObj == nil {
		return false
	}
	sig, ok := types.Unalias(paramObj.Type()).(*types.Signature)
	if !ok || sig.Variadic() || sig.Params().Len() != 1 || sig.Results().Len() != 1 {
		return false
	}
	pb, ok1 := types.Unalias(sig.Params().At(0).Type()).(*types.Basic)
	rb, ok2 := types.Unalias(sig.Results().At(0).Type()).(*types.Basic)
	if !ok1 || pb.Kind() != types.String || !ok2 || rb.Kind() != types.Bool {
		return false
	}
	ifSt, ok := d.Body.List[0].(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || !blockCallsBuiltinPanicUnconditionally(ifSt.Body, info) {
		return false
	}
	terms := collectOrTerms(ifSt.Cond)
	if len(terms) != 2 {
		return false
	}
	hasOk := false
	hasScopeGuard := false
	for _, term := range terms {
		switch {
		case !hasOk && isNegatedRecvField(term, info, recvObj, "ok"):
			hasOk = true
		case !hasScopeGuard && isScopeFreshnessGuard(term, info, recvObj, paramObj):
			hasScopeGuard = true
		default:
			return false
		}
	}
	return hasOk && hasScopeGuard
}

func isRecvFieldEqString(e ast.Expr, info *types.Info, recvObj types.Object, field string, op token.Token, want string) bool {
	be, ok := unwrapParens(e).(*ast.BinaryExpr)
	if !ok || be.Op != op {
		return false
	}
	matchPair := func(a, b ast.Expr) bool {
		sel, ok := unwrapParens(a).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != field {
			return false
		}
		xid, ok := unwrapParens(sel.X).(*ast.Ident)
		sv, sok := stringLit(unwrapParens(b))
		return ok && sok && info.Uses[xid] == recvObj && sv == want
	}
	return matchPair(be.X, be.Y) || matchPair(be.Y, be.X)
}

func isIdentNilCmp(e ast.Expr, info *types.Info, obj types.Object, op token.Token) bool {
	be, ok := unwrapParens(e).(*ast.BinaryExpr)
	if !ok || be.Op != op {
		return false
	}
	matchPair := func(a, b ast.Expr) bool {
		aid, ok1 := unwrapParens(a).(*ast.Ident)
		bid, ok2 := unwrapParens(b).(*ast.Ident)
		if !ok1 || !ok2 || info.Uses[aid] != obj {
			return false
		}
		_, isNil := info.Uses[bid].(*types.Nil)
		return isNil
	}
	return matchPair(be.X, be.Y) || matchPair(be.Y, be.X)
}

func isNegatedCheckScopeCall(e ast.Expr, info *types.Info, recvObj, paramObj types.Object) bool {
	un, ok := unwrapParens(e).(*ast.UnaryExpr)
	if !ok || un.Op != token.NOT {
		return false
	}
	call, ok := unwrapParens(un.X).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return false
	}
	fid, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok || info.Uses[fid] != paramObj {
		return false
	}
	sel, ok := unwrapParens(call.Args[0]).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "scope" {
		return false
	}
	rid, ok := unwrapParens(sel.X).(*ast.Ident)
	return ok && info.Uses[rid] == recvObj
}

func isScopeFreshnessGuard(e ast.Expr, info *types.Info, recvObj, paramObj types.Object) bool {
	be, ok := unwrapParens(e).(*ast.BinaryExpr)
	if !ok || be.Op != token.LAND {
		return false
	}
	match := func(nonEmpty, checkPart ast.Expr) bool {
		if !isRecvFieldEqString(nonEmpty, info, recvObj, "scope", token.NEQ, "") {
			return false
		}
		cterms := collectOrTerms(checkPart)
		if len(cterms) != 2 {
			return false
		}
		hasNil := false
		hasNegCall := false
		for _, t := range cterms {
			switch {
			case !hasNil && isIdentNilCmp(t, info, paramObj, token.EQL):
				hasNil = true
			case !hasNegCall && isNegatedCheckScopeCall(t, info, recvObj, paramObj):
				hasNegCall = true
			default:
				return false
			}
		}
		return hasNil && hasNegCall
	}
	return match(be.X, be.Y) || match(be.Y, be.X)
}

func isValidMintScopePropagation(d *ast.FuncDecl, info *types.Info, isBound bool) bool {
	if d == nil || d.Recv != nil || d.Type == nil || d.Type.Params == nil || d.Body == nil || len(d.Body.List) < 3 {
		return false
	}
	fnObj, ok := info.Defs[d.Name].(*types.Func)
	if !ok {
		return false
	}
	sig := fnObj.Type().(*types.Signature)
	if sig.Results().Len() != 1 {
		return false
	}
	retType := sig.Results().At(0).Type()
	wantParams := 2
	if isBound {
		wantParams = 3
	}
	if !sig.Variadic() || sig.Params().Len() != wantParams {
		return false
	}
	params := flattenParams(d.Type.Params, info)
	if len(params) != wantParams {
		return false
	}
	tokObj := params[0].obj
	var boundObj types.Object
	if isBound {
		boundObj = params[1].obj
		if boundObj == nil {
			return false
		}
		bb, ok := types.Unalias(boundObj.Type()).(*types.Basic)
		if !ok || bb.Kind() != types.String {
			return false
		}
	}
	scopeParamIdx := wantParams - 1
	scopeObj := params[scopeParamIdx].obj
	if tokObj == nil || scopeObj == nil {
		return false
	}
	sl, ok := sig.Params().At(scopeParamIdx).Type().(*types.Slice)
	if !ok {
		return false
	}
	eb, ok := types.Unalias(sl.Elem()).(*types.Basic)
	if !ok || eb.Kind() != types.String {
		return false
	}

	retIdx := len(d.Body.List) - 1
	ret, ok := d.Body.List[retIdx].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}

	// Match the single top-level `if len(scope) > 0 { sc = scope[0] }` and optional `if len(scope) > 1 { wid = scope[1] }`.
	ifIdx := -1
	var approvedAssign *ast.AssignStmt
	var approvedWidAssign *ast.AssignStmt
	var scopeLenArg, scopeIdxBase *ast.Ident
	var widLenArg, widIdxBase *ast.Ident
	var scObj, widObj types.Object
	for i, st := range d.Body.List[:retIdx] {
		ifSt, ok := st.(*ast.IfStmt)
		if !ok || ifSt.Init != nil || ifSt.Else != nil || ifSt.Body == nil || len(ifSt.Body.List) != 1 {
			continue
		}
		be, ok := unwrapParens(ifSt.Cond).(*ast.BinaryExpr)
		if !ok || be.Op != token.GTR {
			continue
		}
		lcall, ok := unwrapParens(be.X).(*ast.CallExpr)
		if !ok || len(lcall.Args) != 1 || lcall.Ellipsis.IsValid() {
			continue
		}
		lid, ok := unwrapParens(lcall.Fun).(*ast.Ident)
		if !ok {
			continue
		}
		if bi, ok := info.Uses[lid].(*types.Builtin); !ok || bi.Name() != "len" {
			continue
		}
		argID, ok := unwrapParens(lcall.Args[0]).(*ast.Ident)
		if !ok || info.Uses[argID] != scopeObj {
			continue
		}
		zlit, ok := unwrapParens(be.Y).(*ast.BasicLit)
		if !ok || zlit.Kind != token.INT || (zlit.Value != "0" && zlit.Value != "1") {
			continue
		}
		as, ok := ifSt.Body.List[0].(*ast.AssignStmt)
		if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			continue
		}
		lhsID, ok := as.Lhs[0].(*ast.Ident)
		ix, ok2 := unwrapParens(as.Rhs[0]).(*ast.IndexExpr)
		if !ok || !ok2 {
			continue
		}
		baseID, ok := unwrapParens(ix.X).(*ast.Ident)
		idxLit, ok2 := unwrapParens(ix.Index).(*ast.BasicLit)
		if !ok || !ok2 || info.Uses[baseID] != scopeObj || idxLit.Kind != token.INT || idxLit.Value != zlit.Value {
			continue
		}
		if zlit.Value == "0" {
			if ifIdx != -1 {
				return false
			}
			ifIdx = i
			approvedAssign = as
			scopeLenArg = argID
			scopeIdxBase = baseID
			scObj = info.Uses[lhsID]
		} else {
			if widObj != nil {
				return false
			}
			approvedWidAssign = as
			widLenArg = argID
			widIdxBase = baseID
			widObj = info.Uses[lhsID]
		}
	}
	if ifIdx < 0 || scObj == nil {
		return false
	}

	// Require scObj to be declared at top level strictly before ifIdx as an uninitialized `var sc string`.
	scIdx := -1
	var scDeclIdent *ast.Ident
	for i, st := range d.Body.List[:ifIdx] {
		ds, ok := st.(*ast.DeclStmt)
		if !ok {
			continue
		}
		gd, ok := ds.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
			continue
		}
		vs, ok := gd.Specs[0].(*ast.ValueSpec)
		if !ok || len(vs.Names) != 1 || len(vs.Values) != 0 {
			continue
		}
		if info.Defs[vs.Names[0]] == scObj {
			sb, ok := types.Unalias(scObj.Type()).(*types.Basic)
			if !ok || sb.Kind() != types.String {
				return false
			}
			scIdx = i
			scDeclIdent = vs.Names[0]
		}
	}
	if scIdx < 0 {
		return false
	}

	protected := []types.Object{tokObj, scopeObj, scObj}
	if boundObj != nil {
		protected = append(protected, boundObj)
	}
	valid := true
	ast.Inspect(d.Body, func(n ast.Node) bool {
		if !valid || n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.ReturnStmt:
			if x != ret {
				valid = false
				return false
			}
		case *ast.AssignStmt:
			if x == approvedAssign || x == approvedWidAssign {
				return false
			}
			for _, lhs := range x.Lhs {
				if id := lhsRootIdent(lhs); id != nil && matchesProtectedObj(id, info, protected...) {
					valid = false
					return false
				}
			}
		case *ast.IncDecStmt:
			if id := lhsRootIdent(x.X); id != nil && matchesProtectedObj(id, info, protected...) {
				valid = false
				return false
			}
		case *ast.RangeStmt:
			for _, ke := range []ast.Expr{x.Key, x.Value} {
				if id := lhsRootIdent(ke); id != nil && matchesProtectedObj(id, info, protected...) {
					valid = false
					return false
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id := lhsRootIdent(x.X); id != nil && matchesProtectedObj(id, info, protected...) {
					valid = false
					return false
				}
			}
		case *ast.Ident:
			if x != scDeclIdent && info.Defs[x] != nil && matchesProtectedObj(x, info, protected...) {
				valid = false
				return false
			}
			// Ensure scope is never aliased, sliced, or passed to copy/clear/helpers.
			if info.Uses[x] == scopeObj && x != scopeLenArg && x != scopeIdxBase && x != widLenArg && x != widIdxBase {
				valid = false
				return false
			}
		}
		return true
	})
	if !valid {
		return false
	}

	cl, ok := unwrapParens(ret.Results[0]).(*ast.CompositeLit)
	if !ok || !types.Identical(info.TypeOf(cl), retType) {
		return false
	}
	seenKeys := make(map[string]bool, len(cl.Elts))
	for _, elt := range cl.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			return false
		}
		k, ok := kv.Key.(*ast.Ident)
		if !ok || seenKeys[k.Name] {
			return false
		}
		seenKeys[k.Name] = true
		switch k.Name {
		case "ok":
			tv, has := info.Types[kv.Value]
			if !has || tv.Value == nil || tv.Value.Kind() != constant.Bool || !constant.BoolVal(tv.Value) {
				return false
			}
		case "scope":
			vid, ok := unwrapParens(kv.Value).(*ast.Ident)
			if !ok || info.Uses[vid] != scObj {
				return false
			}
		case "id":
			if widObj == nil {
				return false
			}
			vid, ok := unwrapParens(kv.Value).(*ast.Ident)
			if !ok || info.Uses[vid] != widObj {
				return false
			}
		case "hasBound":
			if !isBound {
				return false
			}
			tv, has := info.Types[kv.Value]
			if !has || tv.Value == nil || tv.Value.Kind() != constant.Bool || !constant.BoolVal(tv.Value) {
				return false
			}
		case "bound":
			if !isBound {
				return false
			}
			vid, ok := unwrapParens(kv.Value).(*ast.Ident)
			if !ok || info.Uses[vid] != boundObj {
				return false
			}
		default:
			return false
		}
	}
	if isBound {
		return seenKeys["ok"] && seenKeys["scope"] && seenKeys["hasBound"] && seenKeys["bound"]
	}
	return seenKeys["ok"] && seenKeys["scope"]
}

func transitiveManifestReadCaps(start string, flows map[string]manifestFunc) []string {
	visited := make(map[string]bool)
	caps := make(map[string]bool)
	var dfs func(string)
	dfs = func(name string) {
		if visited[name] {
			return
		}
		visited[name] = true
		f, ok := flows[name]
		if !ok {
			return
		}
		for _, r := range f.Reads {
			caps[r] = true
		}
		for _, c := range f.Calls {
			dfs(c)
		}
	}
	dfs(start)
	out := make([]string, 0, len(caps))
	for c := range caps {
		out = append(out, c)
	}
	sort.Strings(out)
	return out
}

func (v *verifier) verifyCapCheckFresh(cp *checkedPkg, d *ast.FuncDecl, flowName, rtImport string) {
	loc := v.locOf(d.Pos())
	if d.Recv == nil || len(d.Recv.List) != 1 || len(d.Recv.List[0].Names) != 1 || d.Body == nil || len(d.Body.List) != 1 {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must return c.tx.CheckTagScope(scope)", flowName)
		return
	}
	recvObj := cp.info.Defs[d.Recv.List[0].Names[0]]
	params := flattenParams(d.Type.Params, cp.info)
	fnObj, _ := cp.info.Defs[d.Name].(*types.Func)
	if recvObj == nil || len(params) != 1 || params[0].obj == nil || fnObj == nil {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh has invalid signature", flowName)
		return
	}
	sig := fnObj.Type().(*types.Signature)
	if sig.Variadic() || sig.Params().Len() != 1 || sig.Results().Len() != 1 ||
		sig.Params().At(0).Type().String() != "string" || sig.Results().At(0).Type().String() != "bool" {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must have signature (scope string) bool", flowName)
		return
	}
	ret, ok := d.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must directly return c.tx.CheckTagScope(scope)", flowName)
		return
	}
	call, ok := unwrapParens(ret.Results[0]).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must invoke c.tx.CheckTagScope(scope)", flowName)
		return
	}
	argID, ok := unwrapParens(call.Args[0]).(*ast.Ident)
	if !ok || cp.info.Uses[argID] != params[0].obj {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must pass its scope parameter unchanged to CheckTagScope", flowName)
		return
	}
	sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
	if !ok {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must call c.tx.CheckTagScope", flowName)
		return
	}
	callee, ok := cp.info.Uses[sel.Sel].(*types.Func)
	if !ok || callee.Pkg() == nil || callee.Pkg().Path() != rtImport || callee.Name() != "CheckTagScope" {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must delegate strictly to rt.Tx.CheckTagScope", flowName)
		return
	}
	txSel, ok := unwrapParens(sel.X).(*ast.SelectorExpr)
	if !ok || txSel.Sel.Name != "tx" {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must use receiver field c.tx", flowName)
		return
	}
	rid, ok := unwrapParens(txSel.X).(*ast.Ident)
	if !ok || cp.info.Uses[rid] != recvObj {
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.CheckFresh must use receiver c.tx", flowName)
	}
}

func (v *verifier) verifyCapMintScopeArg(call *ast.CallExpr, recvObj types.Object, isBound bool, cp *checkedPkg, flowName, mname, rtImport string, wantCaps []string) {
	if len(wantCaps) == 0 {
		return
	}
	scopeIdx := 1
	if isBound {
		scopeIdx = 2
	}
	loc := v.locOf(call.Pos())
	if call.Ellipsis.IsValid() || (len(call.Args) != scopeIdx+1 && len(call.Args) != scopeIdx+2) {
		v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s must stamp c.tx.TagScope(...) covering flow read capabilities %v", flowName, mname, wantCaps)
		return
	}
	scCall, ok := unwrapParens(call.Args[scopeIdx]).(*ast.CallExpr)
	if !ok || scCall.Ellipsis.IsValid() {
		v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s scope argument must be a direct c.tx.TagScope(...) call", flowName, mname)
		return
	}
	sel, ok := unwrapParens(scCall.Fun).(*ast.SelectorExpr)
	if !ok {
		v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s scope argument must call c.tx.TagScope", flowName, mname)
		return
	}
	fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func)
	if !ok || fnObj.Pkg() == nil || fnObj.Pkg().Path() != rtImport || fnObj.Name() != "TagScope" {
		v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s scope argument must call rt.Tx.TagScope", flowName, mname)
		return
	}
	txSel, ok := unwrapParens(sel.X).(*ast.SelectorExpr)
	if !ok || txSel.Sel.Name != "tx" {
		v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s must call TagScope on receiver c.tx", flowName, mname)
		return
	}
	rid, ok := unwrapParens(txSel.X).(*ast.Ident)
	if !ok || recvObj == nil || cp.info.Uses[rid] != recvObj {
		v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s must call TagScope on receiver c.tx", flowName, mname)
		return
	}
	gotCaps := make([]string, 0, len(scCall.Args))
	for _, a := range scCall.Args {
		s, ok := stringLit(unwrapParens(a))
		if !ok {
			v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s must pass string literal capabilities to c.tx.TagScope", flowName, mname)
			return
		}
		gotCaps = append(gotCaps, s)
	}
	if !capsSubset(wantCaps, gotCaps) {
		v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s TagScope(%v) omits required read capabilities %v", flowName, mname, gotCaps, wantCaps)
	}
}

func hasTopLevelWitnessFreshAssert(body *ast.BlockStmt, info *types.Info, witness, capObj types.Object) bool {
	if body == nil || witness == nil || capObj == nil {
		return false
	}
	protected := []types.Object{witness, capObj}
	for idx, st := range body.List {
		switch s := st.(type) {
		case *ast.AssignStmt:
			if stmtMutatesOrShadows(s, info, protected...) || nodeReferencesObj(s, info, witness) {
				return false
			}
			continue
		case *ast.DeclStmt:
			if stmtMutatesOrShadows(s, info, protected...) || nodeReferencesObj(s, info, witness) {
				return false
			}
			continue
		case *ast.ExprStmt:
			call, ok := s.X.(*ast.CallExpr)
			if !ok {
				return false
			}
			sel, ok := call.Fun.(*ast.SelectorExpr)
			if !ok {
				return false
			}
			if id, ok := sel.X.(*ast.Ident); ok && info.Uses[id] == witness && sel.Sel.Name == "AssertFresh" {
				if call.Ellipsis.IsValid() || len(call.Args) != 1 {
					return false
				}
				argSel, ok := unwrapParens(call.Args[0]).(*ast.SelectorExpr)
				if !ok || argSel.Sel.Name != "CheckFresh" {
					return false
				}
				cid, ok := unwrapParens(argSel.X).(*ast.Ident)
				if !ok || info.Uses[cid] != capObj {
					return false
				}
				return !stmtsMutateOrShadow(body.List[idx+1:], info, protected...)
			}
			if sel.Sel.Name == "AssertValid" || sel.Sel.Name == "AssertBound" {
				if !stmtsMutateOrShadow([]ast.Stmt{s}, info, protected...) {
					continue
				}
			}
			if sel.Sel.Name == "AssertFresh" && !nodeReferencesObj(s, info, witness) {
				continue
			}
			return false
		default:
			return false
		}
	}
	return false
}

func typeContainsPrivileged(t types.Type, sealedImport, capsImport string) bool {
	if t == nil {
		return false
	}
	return typeContainsNamedPrefixOrAny(t, sealedImport, "Tag_", make(map[types.Type]bool)) ||
		typeContainsNamedPrefixOrAny(t, capsImport, "Cap_", make(map[types.Type]bool))
}

func (v *verifier) checkNoGlobalConstMutation(cp *checkedPkg, root ast.Node, fspec manifestFunc, globalConsts map[types.Object]bool) {
	if root == nil || len(globalConsts) == 0 {
		return
	}
	isGlobalConstExpr := func(e ast.Expr) (string, bool) {
		id := lhsRootIdent(e)
		if id == nil {
			return "", false
		}
		obj := cp.info.Uses[id]
		if obj != nil && globalConsts[obj] {
			return obj.Name(), true
		}
		return "", false
	}
	ast.Inspect(root, func(n ast.Node) bool {
		switch node := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range node.Lhs {
				if name, hit := isGlobalConstExpr(lhs); hit {
					if node.Tok == token.DEFINE {
						if id, ok := lhs.(*ast.Ident); ok && cp.info.Defs[id] != nil {
							continue
						}
					}
					v.addFail("MUTATED_GLOBAL_CONST", v.locOf(lhs.Pos()), "%s must not mutate immutable global constant %s", fspec.Name, name)
				}
			}
		case *ast.IncDecStmt:
			if name, hit := isGlobalConstExpr(node.X); hit {
				v.addFail("MUTATED_GLOBAL_CONST", v.locOf(node.Pos()), "%s must not mutate immutable global constant %s", fspec.Name, name)
			}
		case *ast.UnaryExpr:
			if node.Op == token.AND {
				if name, hit := isGlobalConstExpr(node.X); hit {
					v.addFail("MUTATED_GLOBAL_CONST", v.locOf(node.Pos()), "%s must not take address of immutable global constant %s", fspec.Name, name)
				}
			}
		case *ast.CallExpr:
			if id, ok := unwrapParens(node.Fun).(*ast.Ident); ok {
				if bi, ok := cp.info.Uses[id].(*types.Builtin); ok && (bi.Name() == "delete" || bi.Name() == "clear" || bi.Name() == "copy") && len(node.Args) >= 1 {
					if name, hit := isGlobalConstExpr(node.Args[0]); hit {
						v.addFail("MUTATED_GLOBAL_CONST", v.locOf(node.Pos()), "%s must not mutate immutable global constant %s via %s", fspec.Name, name, bi.Name())
					}
				}
			}
		}
		return true
	})
}
