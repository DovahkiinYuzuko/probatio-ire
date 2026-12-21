package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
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

var (
	exportCacheMu sync.RWMutex
	exportCache   = make(map[string]map[string]string) // envKey -> importPath -> exportArchive
)

func verifyEnvCacheKey() string {
	goroot := os.Getenv("GOROOT")
	if goroot == "" {
		goroot = runtime.GOROOT()
	}
	goos := os.Getenv("GOOS")
	if goos == "" {
		goos = runtime.GOOS
	}
	goarch := os.Getenv("GOARCH")
	if goarch == "" {
		goarch = runtime.GOARCH
	}
	gocache := os.Getenv("GOCACHE")
	return strings.Join([]string{goroot, goos, goarch, gocache, "GOWORK=off", "GOTOOLCHAIN=local"}, "|")
}

func isPathUnderDir(target, dir string) bool {
	if target == "" || dir == "" {
		return false
	}
	absT, err1 := filepath.Abs(target)
	absD, err2 := filepath.Abs(dir)
	if err1 != nil || err2 != nil {
		return false
	}
	rel, err := filepath.Rel(absD, absT)
	if err != nil {
		return false
	}
	return rel == "." || (!strings.HasPrefix(rel, ".."+string(filepath.Separator)) && rel != "..")
}

func lookupCachedExport(envKey, importPath string) (string, bool) {
	exportCacheMu.RLock()
	m := exportCache[envKey]
	exp := m[importPath]
	exportCacheMu.RUnlock()
	if exp == "" {
		return "", false
	}
	if _, err := os.Stat(exp); err != nil {
		exportCacheMu.Lock()
		if cur := exportCache[envKey]; cur != nil && cur[importPath] == exp {
			delete(cur, importPath)
		}
		exportCacheMu.Unlock()
		return "", false
	}
	return exp, true
}

func storeCachedExport(envKey, importPath, exp, modDir string) {
	if importPath == "" || exp == "" || isPathUnderDir(exp, modDir) {
		return
	}
	exportCacheMu.Lock()
	m := exportCache[envKey]
	if m == nil {
		m = make(map[string]string)
		exportCache[envKey] = m
	}
	m[importPath] = exp
	exportCacheMu.Unlock()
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

// --- Independent big.Int interval audit for raw unchecked int64 arithmetic ---

var (
	bigMinInt64  = big.NewInt(math.MinInt64)
	bigMaxInt64  = big.NewInt(math.MaxInt64)
	bigMaxUint64 = new(big.Int).SetUint64(math.MaxUint64)
	bigZero      = big.NewInt(0)
	bigOne       = big.NewInt(1)
	bigNegOne    = big.NewInt(-1)
)

func intTypeBounds(t types.Type) (bigInterval, bool) {
	if t == nil {
		return bigInterval{}, false
	}
	b, ok := types.Unalias(t).(*types.Basic)
	if !ok {
		return bigInterval{}, false
	}
	switch b.Kind() {
	case types.Int8:
		return bigInterval{lo: big.NewInt(math.MinInt8), hi: big.NewInt(math.MaxInt8)}, true
	case types.Int16:
		return bigInterval{lo: big.NewInt(math.MinInt16), hi: big.NewInt(math.MaxInt16)}, true
	case types.Int32:
		return bigInterval{lo: big.NewInt(math.MinInt32), hi: big.NewInt(math.MaxInt32)}, true
	case types.Int64, types.Int:
		return fullInt64Interval(), true
	case types.Uint8:
		return bigInterval{lo: big.NewInt(0), hi: big.NewInt(math.MaxUint8)}, true
	case types.Uint16:
		return bigInterval{lo: big.NewInt(0), hi: big.NewInt(math.MaxUint16)}, true
	case types.Uint32:
		return bigInterval{lo: big.NewInt(0), hi: big.NewInt(math.MaxUint32)}, true
	case types.Uint64, types.Uint, types.Uintptr:
		return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxUint64)}, true
	default:
		return bigInterval{}, false
	}
}

func isAnyIntType(t types.Type) bool {
	_, ok := intTypeBounds(t)
	return ok
}

func fitsInterval(iv, bound bigInterval) bool {
	return !iv.empty() && iv.lo.Cmp(bound.lo) >= 0 && iv.hi.Cmp(bound.hi) <= 0
}

type bigInterval struct {
	lo *big.Int
	hi *big.Int
}

func fullInt64Interval() bigInterval {
	return bigInterval{lo: new(big.Int).Set(bigMinInt64), hi: new(big.Int).Set(bigMaxInt64)}
}

func pointInterval(v *big.Int) bigInterval {
	return bigInterval{lo: new(big.Int).Set(v), hi: new(big.Int).Set(v)}
}

func (iv bigInterval) empty() bool {
	return iv.lo.Cmp(iv.hi) > 0
}

func (iv bigInterval) fitsInt64() bool {
	return !iv.empty() && iv.lo.Cmp(bigMinInt64) >= 0 && iv.hi.Cmp(bigMaxInt64) <= 0
}

func (iv bigInterval) contains(v *big.Int) bool {
	return iv.lo.Cmp(v) <= 0 && v.Cmp(iv.hi) <= 0
}

func (iv bigInterval) intersect(other bigInterval) bigInterval {
	lo := new(big.Int).Set(iv.lo)
	if other.lo.Cmp(lo) > 0 {
		lo.Set(other.lo)
	}
	hi := new(big.Int).Set(iv.hi)
	if other.hi.Cmp(hi) < 0 {
		hi.Set(other.hi)
	}
	return bigInterval{lo: lo, hi: hi}
}

func (iv bigInterval) add(other bigInterval) bigInterval {
	return bigInterval{
		lo: new(big.Int).Add(iv.lo, other.lo),
		hi: new(big.Int).Add(iv.hi, other.hi),
	}
}

func (iv bigInterval) sub(other bigInterval) bigInterval {
	return bigInterval{
		lo: new(big.Int).Sub(iv.lo, other.hi),
		hi: new(big.Int).Sub(iv.hi, other.lo),
	}
}

func (iv bigInterval) neg() bigInterval {
	return bigInterval{
		lo: new(big.Int).Neg(iv.hi),
		hi: new(big.Int).Neg(iv.lo),
	}
}

func (iv bigInterval) mul(other bigInterval) bigInterval {
	prods := []*big.Int{
		new(big.Int).Mul(iv.lo, other.lo),
		new(big.Int).Mul(iv.lo, other.hi),
		new(big.Int).Mul(iv.hi, other.lo),
		new(big.Int).Mul(iv.hi, other.hi),
	}
	lo, hi := prods[0], prods[0]
	for _, p := range prods[1:] {
		if p.Cmp(lo) < 0 {
			lo = p
		}
		if p.Cmp(hi) > 0 {
			hi = p
		}
	}
	return bigInterval{lo: new(big.Int).Set(lo), hi: new(big.Int).Set(hi)}
}

type ivKey struct {
	obj   types.Object
	value bool // true for obj.Value()
}

type diffPair struct {
	x ivKey
	y ivKey
}

type boolCondEntry struct {
	expr ast.Expr
	deps map[types.Object]bool
}

type arithEnv struct {
	bounds    map[ivKey]bigInterval
	neqZero   map[ivKey]bool
	neqNegOne map[ivKey]bool
	diffs     map[diffPair]*big.Int // x - y <= c
	boolConds map[types.Object]boolCondEntry
	unreach   bool
}

func newArithEnv() *arithEnv {
	return &arithEnv{
		bounds:    make(map[ivKey]bigInterval),
		neqZero:   make(map[ivKey]bool),
		neqNegOne: make(map[ivKey]bool),
		diffs:     make(map[diffPair]*big.Int),
		boolConds: make(map[types.Object]boolCondEntry),
	}
}

func (e *arithEnv) clone() *arithEnv {
	cp := &arithEnv{
		bounds:    make(map[ivKey]bigInterval, len(e.bounds)),
		neqZero:   make(map[ivKey]bool, len(e.neqZero)),
		neqNegOne: make(map[ivKey]bool, len(e.neqNegOne)),
		diffs:     make(map[diffPair]*big.Int, len(e.diffs)),
		boolConds: make(map[types.Object]boolCondEntry, len(e.boolConds)),
		unreach:   e.unreach,
	}
	for k, v := range e.bounds {
		cp.bounds[k] = bigInterval{lo: new(big.Int).Set(v.lo), hi: new(big.Int).Set(v.hi)}
	}
	for k, v := range e.neqZero {
		cp.neqZero[k] = v
	}
	for k, v := range e.neqNegOne {
		cp.neqNegOne[k] = v
	}
	for k, v := range e.diffs {
		cp.diffs[k] = new(big.Int).Set(v)
	}
	for k, v := range e.boolConds {
		deps := make(map[types.Object]bool, len(v.deps))
		for d := range v.deps {
			deps[d] = true
		}
		cp.boolConds[k] = boolCondEntry{expr: v.expr, deps: deps}
	}
	return cp
}

func (e *arithEnv) get(k ivKey) bigInterval {
	if iv, ok := e.bounds[k]; ok {
		return iv
	}
	return fullInt64Interval()
}

func (e *arithEnv) killBoolCondsFor(obj types.Object) {
	if obj == nil {
		return
	}
	delete(e.boolConds, obj)
	for k, entry := range e.boolConds {
		if entry.deps[obj] {
			delete(e.boolConds, k)
		}
	}
}

func (e *arithEnv) killObj(obj types.Object) {
	if obj == nil {
		return
	}
	e.killBoolCondsFor(obj)
	delete(e.bounds, ivKey{obj: obj, value: false})
	delete(e.bounds, ivKey{obj: obj, value: true})
	delete(e.neqZero, ivKey{obj: obj, value: false})
	delete(e.neqZero, ivKey{obj: obj, value: true})
	delete(e.neqNegOne, ivKey{obj: obj, value: false})
	delete(e.neqNegOne, ivKey{obj: obj, value: true})
	for dp := range e.diffs {
		if dp.x.obj == obj || dp.y.obj == obj {
			delete(e.diffs, dp)
		}
	}
}

func (e *arithEnv) setBound(k ivKey, iv bigInterval) {
	e.killObj(k.obj)
	if iv.empty() {
		e.unreach = true
		return
	}
	e.bounds[k] = bigInterval{lo: new(big.Int).Set(iv.lo), hi: new(big.Int).Set(iv.hi)}
}

func joinBigInterval(a, b bigInterval) bigInterval {
	lo := new(big.Int).Set(a.lo)
	if b.lo.Cmp(lo) < 0 {
		lo.Set(b.lo)
	}
	hi := new(big.Int).Set(a.hi)
	if b.hi.Cmp(hi) > 0 {
		hi.Set(b.hi)
	}
	return bigInterval{lo: lo, hi: hi}
}

func widenBigInterval(prev, next bigInterval) bigInterval {
	lo := new(big.Int).Set(prev.lo)
	if next.lo.Cmp(prev.lo) < 0 {
		lo.Set(bigMinInt64)
	}
	hi := new(big.Int).Set(prev.hi)
	if next.hi.Cmp(prev.hi) > 0 {
		hi.Set(bigMaxInt64)
	}
	return bigInterval{lo: lo, hi: hi}
}

func joinArithEnv(a, b *arithEnv, widen bool) *arithEnv {
	if a.unreach {
		return b.clone()
	}
	if b.unreach {
		return a.clone()
	}
	out := newArithEnv()
	keys := make(map[ivKey]bool)
	for k := range a.bounds {
		keys[k] = true
	}
	for k := range b.bounds {
		keys[k] = true
	}
	for k := range keys {
		ia, ha := a.bounds[k]
		ib, hb := b.bounds[k]
		if !ha || !hb {
			continue
		}
		var joined bigInterval
		if widen {
			joined = widenBigInterval(ia, ib)
		} else {
			joined = joinBigInterval(ia, ib)
		}
		if joined.lo.Cmp(bigMinInt64) > 0 || joined.hi.Cmp(bigMaxInt64) < 0 {
			out.bounds[k] = joined
		}
	}
	for k, v := range a.neqZero {
		if v && b.neqZero[k] {
			out.neqZero[k] = true
		}
	}
	for k, v := range a.neqNegOne {
		if v && b.neqNegOne[k] {
			out.neqNegOne[k] = true
		}
	}
	for dp, ca := range a.diffs {
		if cb, ok := b.diffs[dp]; ok {
			if widen && cb.Cmp(ca) > 0 {
				continue
			}
			m := new(big.Int).Set(ca)
			if cb.Cmp(m) > 0 {
				m.Set(cb)
			}
			out.diffs[dp] = m
		}
	}
	for k, ea := range a.boolConds {
		if eb, ok := b.boolConds[k]; ok && ea.expr == eb.expr {
			deps := make(map[types.Object]bool, len(ea.deps))
			for d := range ea.deps {
				deps[d] = true
			}
			out.boolConds[k] = boolCondEntry{expr: ea.expr, deps: deps}
		}
	}
	return out
}

func arithEnvEqual(a, b *arithEnv) bool {
	if a.unreach != b.unreach || len(a.bounds) != len(b.bounds) || len(a.neqZero) != len(b.neqZero) || len(a.neqNegOne) != len(b.neqNegOne) || len(a.diffs) != len(b.diffs) {
		return false
	}
	for k, va := range a.bounds {
		vb, ok := b.bounds[k]
		if !ok || va.lo.Cmp(vb.lo) != 0 || va.hi.Cmp(vb.hi) != 0 {
			return false
		}
	}
	for k := range a.neqZero {
		if !b.neqZero[k] {
			return false
		}
	}
	for k := range a.neqNegOne {
		if !b.neqNegOne[k] {
			return false
		}
	}
	for k, va := range a.diffs {
		vb, ok := b.diffs[k]
		if !ok || va.Cmp(vb) != 0 {
			return false
		}
	}
	return true
}

func collectAddressedObjects(root ast.Node, info *types.Info) map[types.Object]bool {
	addr := make(map[types.Object]bool)
	if root == nil {
		return addr
	}
	ast.Inspect(root, func(n ast.Node) bool {
		if un, ok := n.(*ast.UnaryExpr); ok && un.Op == token.AND {
			if id := lhsRootIdent(un.X); id != nil {
				if obj := info.Uses[id]; obj != nil {
					addr[obj] = true
				}
			}
		}
		return true
	})
	return addr
}

func (e *arithEnv) tighten(k ivKey, iv bigInterval) {
	cur := e.get(k).intersect(iv)
	if cur.empty() {
		e.unreach = true
		return
	}
	e.bounds[k] = cur
}

func (e *arithEnv) addDiff(x, y ivKey, c *big.Int) {
	if x == y {
		if c.Sign() < 0 {
			e.unreach = true
		}
		return
	}
	p := diffPair{x: x, y: y}
	if old, ok := e.diffs[p]; ok && old.Cmp(c) <= 0 {
		return
	}
	e.diffs[p] = new(big.Int).Set(c)
	// Derive single-step closure deterministically via interval propagation and short chain.
	bx := e.get(x)
	by := e.get(y)
	e.tighten(x, bigInterval{lo: bx.lo, hi: new(big.Int).Add(by.hi, c)})
	e.tighten(y, bigInterval{lo: new(big.Int).Sub(bx.lo, c), hi: by.hi})
	if rev, ok := e.diffs[diffPair{x: y, y: x}]; ok {
		if new(big.Int).Add(rev, c).Sign() < 0 {
			e.unreach = true
			return
		}
	}
	// Transitive bridge (bounded size for speed/safety).
	if len(e.diffs) < 128 {
		type edge struct {
			k ivKey
			c *big.Int
		}
		var ins, outs []edge
		for dp, dc := range e.diffs {
			if dp.y == x && dp.x != x {
				ins = append(ins, edge{k: dp.x, c: new(big.Int).Set(dc)})
			}
			if dp.x == y && dp.y != y {
				outs = append(outs, edge{k: dp.y, c: new(big.Int).Set(dc)})
			}
		}
		put := func(a, b ivKey, val *big.Int) {
			if a == b {
				if val.Sign() < 0 {
					e.unreach = true
				}
				return
			}
			dp := diffPair{x: a, y: b}
			if old, ok := e.diffs[dp]; ok {
				if val.Cmp(old) < 0 {
					e.diffs[dp] = val
				}
				return
			}
			if len(e.diffs) < 128 {
				e.diffs[dp] = val
			}
		}
		for _, in := range ins {
			put(in.k, y, new(big.Int).Add(in.c, c))
		}
		for _, out := range outs {
			put(x, out.k, new(big.Int).Add(c, out.c))
		}
		for _, in := range ins {
			for _, out := range outs {
				sum := new(big.Int).Add(in.c, c)
				sum.Add(sum, out.c)
				put(in.k, out.k, sum)
			}
		}
	}
}

func buildManifestIntTypeBounds(doc *manifestDoc) map[string]bigInterval {
	out := make(map[string]bigInterval)
	if doc == nil {
		return out
	}
	for _, t := range doc.Types {
		if t.Base != "int" {
			continue
		}
		iv := fullInt64Interval()
		constrained := false
		if t.MinInt != nil {
			iv = iv.intersect(bigInterval{lo: big.NewInt(*t.MinInt), hi: bigMaxInt64})
			constrained = true
		}
		if t.MaxInt != nil {
			iv = iv.intersect(bigInterval{lo: bigMinInt64, hi: big.NewInt(*t.MaxInt)})
			constrained = true
		}
		if t.IsUnion && len(t.IntLiterals) > 0 {
			lo, hi := t.IntLiterals[0], t.IntLiterals[0]
			for _, lv := range t.IntLiterals[1:] {
				if lv < lo {
					lo = lv
				}
				if lv > hi {
					hi = lv
				}
			}
			iv = iv.intersect(bigInterval{lo: big.NewInt(lo), hi: big.NewInt(hi)})
			constrained = true
		}
		if constrained && !iv.empty() {
			out["Probatio_"+t.Name] = iv
		}
	}
	return out
}

func isInt64Type(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).(*types.Basic)
	return ok && b.Kind() == types.Int64
}

func isBoolType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).(*types.Basic)
	return ok && b.Kind() == types.Bool
}

func collectPureCondDeps(e ast.Expr, info *types.Info, mutable map[types.Object]bool) (map[types.Object]bool, bool) {
	deps := make(map[types.Object]bool)
	var walk func(ast.Expr) bool
	walk = func(n ast.Expr) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.ParenExpr:
			return walk(x.X)
		case *ast.BasicLit:
			return true
		case *ast.Ident:
			if obj := info.Uses[x]; obj != nil {
				if mutable[obj] {
					return false
				}
				deps[obj] = true
			}
			return true
		case *ast.UnaryExpr:
			if x.Op == token.NOT || x.Op == token.SUB || x.Op == token.ADD {
				return walk(x.X)
			}
			return false
		case *ast.BinaryExpr:
			switch x.Op {
			case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ,
				token.LAND, token.LOR, token.ADD, token.SUB:
				return walk(x.X) && walk(x.Y)
			}
			return false
		case *ast.CallExpr:
			if len(x.Args) == 0 {
				if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Value" {
					if rid, ok := unwrapParens(sel.X).(*ast.Ident); ok {
						if obj := info.Uses[rid]; obj != nil {
							if mutable[obj] {
								return false
							}
							deps[obj] = true
							return true
						}
					}
				}
			}
			if len(x.Args) == 1 {
				if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
					return walk(x.Args[0])
				}
			}
			return false
		}
		return false
	}
	if !walk(e) {
		return nil, false
	}
	return deps, true
}

func collectMutableObjects(root ast.Node, info *types.Info) map[types.Object]bool {
	mut := make(map[types.Object]bool)
	if root == nil {
		return mut
	}
	mark := func(e ast.Expr) {
		if id := lhsRootIdent(e); id != nil {
			if obj := info.Uses[id]; obj != nil {
				mut[obj] = true
			}
		}
	}
	ast.Inspect(root, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if x.Tok == token.DEFINE {
					if id, ok := lhs.(*ast.Ident); ok && info.Defs[id] != nil {
						continue
					}
				}
				mark(lhs)
			}
		case *ast.IncDecStmt:
			mark(x.X)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				mark(x.X)
			}
		}
		return true
	})
	return mut
}

func blockAlwaysExits(blk *ast.BlockStmt, info *types.Info) bool {
	if blk == nil || len(blk.List) == 0 {
		return false
	}
	last := blk.List[len(blk.List)-1]
	switch s := last.(type) {
	case *ast.ReturnStmt, *ast.BranchStmt:
		return true
	case *ast.IfStmt:
		elseBlk, ok := s.Else.(*ast.BlockStmt)
		return ok && blockAlwaysExits(s.Body, info) && blockAlwaysExits(elseBlk, info)
	case *ast.ExprStmt:
		return blockCallsBuiltinPanicUnconditionally(&ast.BlockStmt{List: []ast.Stmt{s}}, info)
	}
	return false
}

func (v *verifier) auditRawInt64Arith(cp *checkedPkg, root ast.Node, fspec manifestFunc, rtImport, sealedImport string, typeBounds map[string]bigInterval, globalBounds map[types.Object]bigInterval) {
	if root == nil {
		return
	}
	addressed := collectAddressedObjects(root, cp.info)
	mutable := addressed
	emitFails := true
	var loopContEnvs [][]*arithEnv
	initEnv := newArithEnv()
	for obj, iv := range globalBounds {
		initEnv.bounds[ivKey{obj: obj}] = bigInterval{lo: new(big.Int).Set(iv.lo), hi: new(big.Int).Set(iv.hi)}
	}

	exprKeyOf := func(e ast.Expr) (ivKey, bool) {
		e = unwrapParens(e)
		switch x := e.(type) {
		case *ast.Ident:
			obj := cp.info.Uses[x]
			if obj != nil && !mutable[obj] {
				return ivKey{obj: obj}, true
			}
		case *ast.CallExpr:
			if len(x.Args) == 0 {
				if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Value" {
					if rid, ok := unwrapParens(sel.X).(*ast.Ident); ok {
						obj := cp.info.Uses[rid]
						if obj != nil && !mutable[obj] {
							return ivKey{obj: obj, value: true}, true
						}
					}
				}
			}
		}
		return ivKey{}, false
	}

	constBigInt := func(e ast.Expr) (*big.Int, bool) {
		tv, ok := cp.info.Types[e]
		if !ok || tv.Value == nil {
			return nil, false
		}
		val := constant.ToInt(tv.Value)
		if val.Kind() != constant.Int {
			return nil, false
		}
		iv, ok := new(big.Int).SetString(val.ExactString(), 0)
		return iv, ok
	}

	var evalExpr func(e ast.Expr, env *arithEnv) bigInterval
	evalExpr = func(e ast.Expr, env *arithEnv) bigInterval {
		e = unwrapParens(e)
		if c, ok := constBigInt(e); ok {
			return pointInterval(c)
		}
		if k, ok := exprKeyOf(e); ok {
			if iv, has := env.bounds[k]; has {
				return iv
			}
			if k.value {
				if nm, ok := types.Unalias(k.obj.Type()).(*types.Named); ok && nm.Obj().Pkg() != nil && nm.Obj().Pkg().Path() == sealedImport {
					if tb, has := typeBounds[nm.Obj().Name()]; has {
						return tb
					}
				}
			}
		}
		switch x := e.(type) {
		case *ast.CallExpr:
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok && len(x.Args) == 0 {
				if sel.Sel.Name == "Value" {
					if tv, ok := cp.info.Types[sel.X]; ok {
						if nm, ok := types.Unalias(tv.Type).(*types.Named); ok && nm.Obj().Pkg() != nil && nm.Obj().Pkg().Path() == sealedImport {
							if tb, has := typeBounds[nm.Obj().Name()]; has {
								return tb
							}
						}
					}
				}
				if sel.Sel.Name == "Len" {
					if fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func); ok && fnObj.Pkg() != nil && fnObj.Pkg().Path() == rtImport {
						return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxInt64)}
					}
				}
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				if fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func); ok && fnObj.Pkg() != nil && fnObj.Pkg().Path() == rtImport {
					if fSig, ok := fnObj.Type().(*types.Signature); ok && fSig.Recv() == nil {
						switch sel.Sel.Name {
						case "RuneLen":
							if len(x.Args) == 1 {
								return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxInt64)}
							}
						case "SafeAdd":
							if len(x.Args) == 2 {
								return evalExpr(x.Args[0], env).add(evalExpr(x.Args[1], env)).intersect(fullInt64Interval())
							}
						case "SafeSub":
							if len(x.Args) == 2 {
								return evalExpr(x.Args[0], env).sub(evalExpr(x.Args[1], env)).intersect(fullInt64Interval())
							}
						case "SafeMul":
							if len(x.Args) == 2 {
								return evalExpr(x.Args[0], env).mul(evalExpr(x.Args[1], env)).intersect(fullInt64Interval())
							}
						case "SafeNeg":
							if len(x.Args) == 1 {
								return evalExpr(x.Args[0], env).neg().intersect(fullInt64Interval())
							}
						}
					}
				}
			}
			if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
				if bi, ok := cp.info.Uses[id].(*types.Builtin); ok && (bi.Name() == "len" || bi.Name() == "cap") {
					return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxInt64)}
				}
			}
			if len(x.Args) == 1 {
				if tv, ok := cp.info.Types[x.Fun]; ok && tv.IsType() {
					if dstRange, isInt := intTypeBounds(cp.info.Types[x].Type); isInt {
						srcIV := evalExpr(x.Args[0], env)
						if fitsInterval(srcIV, dstRange) {
							return srcIV
						}
						return dstRange
					}
				}
			}
		case *ast.UnaryExpr:
			sub := evalExpr(x.X, env)
			switch x.Op {
			case token.ADD:
				return sub
			case token.SUB:
				return sub.neg()
			}
		case *ast.BinaryExpr:
			l := evalExpr(x.X, env)
			r := evalExpr(x.Y, env)
			switch x.Op {
			case token.ADD:
				return l.add(r)
			case token.SUB:
				iv := l.sub(r)
				if lk, ok1 := exprKeyOf(x.X); ok1 {
					if rk, ok2 := exprKeyOf(x.Y); ok2 {
						if ub, ok := env.diffs[diffPair{x: lk, y: rk}]; ok {
							iv = iv.intersect(bigInterval{lo: iv.lo, hi: ub})
						}
						if lbNeg, ok := env.diffs[diffPair{x: rk, y: lk}]; ok {
							iv = iv.intersect(bigInterval{lo: new(big.Int).Neg(lbNeg), hi: iv.hi})
						}
					}
				}
				return iv
			case token.MUL:
				return l.mul(r)
			case token.QUO:
				if !r.contains(bigZero) {
					cands := []*big.Int{
						new(big.Int).Quo(l.lo, r.lo),
						new(big.Int).Quo(l.lo, r.hi),
						new(big.Int).Quo(l.hi, r.lo),
						new(big.Int).Quo(l.hi, r.hi),
					}
					lo, hi := cands[0], cands[0]
					for _, q := range cands[1:] {
						if q.Cmp(lo) < 0 {
							lo = q
						}
						if q.Cmp(hi) > 0 {
							hi = q
						}
					}
					return bigInterval{lo: lo, hi: hi}
				}
			case token.REM:
				if !r.contains(bigZero) {
					absLo := new(big.Int).Abs(r.lo)
					absHi := new(big.Int).Abs(r.hi)
					maxAbs := absLo
					if absHi.Cmp(maxAbs) > 0 {
						maxAbs = absHi
					}
					bound := new(big.Int).Sub(maxAbs, bigOne)
					if bound.Sign() < 0 {
						return pointInterval(bigZero)
					}
					return bigInterval{lo: new(big.Int).Neg(bound), hi: bound}
				}
			}
		}
		if b, isInt := intTypeBounds(cp.info.Types[e].Type); isInt {
			return b
		}
		return fullInt64Interval()
	}

	var refineCondRec func(cond ast.Expr, truth bool, env *arithEnv, depth int)
	refineCond := func(cond ast.Expr, truth bool, env *arithEnv) {
		refineCondRec(cond, truth, env, 0)
	}
	negateOp := func(op token.Token) (token.Token, bool) {
		switch op {
		case token.EQL:
			return token.NEQ, true
		case token.NEQ:
			return token.EQL, true
		case token.LSS:
			return token.GEQ, true
		case token.LEQ:
			return token.GTR, true
		case token.GTR:
			return token.LEQ, true
		case token.GEQ:
			return token.LSS, true
		}
		return token.ILLEGAL, false
	}
	flipOp := func(op token.Token) token.Token {
		switch op {
		case token.LSS:
			return token.GTR
		case token.LEQ:
			return token.GEQ
		case token.GTR:
			return token.LSS
		case token.GEQ:
			return token.LEQ
		}
		return op
	}
	refineCondRec = func(cond ast.Expr, truth bool, env *arithEnv, depth int) {
		if depth > 16 {
			return
		}
		cond = unwrapParens(cond)
		switch c := cond.(type) {
		case *ast.Ident:
			if obj := cp.info.Uses[c]; obj != nil && !mutable[obj] {
				if entry, ok := env.boolConds[obj]; ok {
					refineCondRec(entry.expr, truth, env, depth+1)
				}
			}
		case *ast.UnaryExpr:
			if c.Op == token.NOT {
				refineCondRec(c.X, !truth, env, depth+1)
			}
		case *ast.BinaryExpr:
			if c.Op == token.LAND && truth {
				refineCondRec(c.X, true, env, depth+1)
				refineCondRec(c.Y, true, env, depth+1)
				return
			}
			if c.Op == token.LOR && !truth {
				refineCondRec(c.X, false, env, depth+1)
				refineCondRec(c.Y, false, env, depth+1)
				return
			}
			op := c.Op
			if !truth {
				nop, ok := negateOp(op)
				if !ok {
					return
				}
				op = nop
			}
			applyCmp := func(k ivKey, cmpOp token.Token, val *big.Int) {
				// Seed base type bound before tightening.
				env.tighten(k, evalExpr(c.X, env))
				switch cmpOp {
				case token.EQL:
					env.tighten(k, pointInterval(val))
				case token.NEQ:
					if val.Sign() == 0 {
						env.neqZero[k] = true
						cur := env.get(k)
						if cur.lo.Sign() == 0 {
							env.tighten(k, bigInterval{lo: bigOne, hi: cur.hi})
						} else if cur.hi.Sign() == 0 {
							env.tighten(k, bigInterval{lo: cur.lo, hi: bigNegOne})
						}
					} else if val.Cmp(bigNegOne) == 0 {
						env.neqNegOne[k] = true
					}
				case token.LSS:
					env.tighten(k, bigInterval{lo: bigMinInt64, hi: new(big.Int).Sub(val, bigOne)})
				case token.LEQ:
					env.tighten(k, bigInterval{lo: bigMinInt64, hi: val})
				case token.GTR:
					env.tighten(k, bigInterval{lo: new(big.Int).Add(val, bigOne), hi: bigMaxInt64})
				case token.GEQ:
					env.tighten(k, bigInterval{lo: val, hi: bigMaxInt64})
				}
			}
			lk, hasL := exprKeyOf(c.X)
			rk, hasR := exprKeyOf(c.Y)
			lc, hasLC := constBigInt(c.X)
			rc, hasRC := constBigInt(c.Y)
			if hasL && hasRC {
				applyCmp(lk, op, rc)
				return
			}
			if hasR && hasLC {
				env.tighten(rk, evalExpr(c.Y, env))
				fop := flipOp(op)
				switch fop {
				case token.EQL:
					env.tighten(rk, pointInterval(lc))
				case token.NEQ:
					if lc.Sign() == 0 {
						env.neqZero[rk] = true
					} else if lc.Cmp(bigNegOne) == 0 {
						env.neqNegOne[rk] = true
					}
				case token.LSS:
					env.tighten(rk, bigInterval{lo: bigMinInt64, hi: new(big.Int).Sub(lc, bigOne)})
				case token.LEQ:
					env.tighten(rk, bigInterval{lo: bigMinInt64, hi: lc})
				case token.GTR:
					env.tighten(rk, bigInterval{lo: new(big.Int).Add(lc, bigOne), hi: bigMaxInt64})
				case token.GEQ:
					env.tighten(rk, bigInterval{lo: lc, hi: bigMaxInt64})
				}
				return
			}
			if hasL && hasR {
				env.tighten(lk, evalExpr(c.X, env))
				env.tighten(rk, evalExpr(c.Y, env))
				switch op {
				case token.EQL:
					env.addDiff(lk, rk, bigZero)
					env.addDiff(rk, lk, bigZero)
				case token.LEQ:
					env.addDiff(lk, rk, bigZero)
				case token.LSS:
					env.addDiff(lk, rk, bigNegOne)
				case token.GEQ:
					env.addDiff(rk, lk, bigZero)
				case token.GTR:
					env.addDiff(rk, lk, bigNegOne)
				}
			}
		}
	}

	var checkExpr func(e ast.Expr, env *arithEnv)
	var walkStmt func(st ast.Stmt, env *arithEnv)
	var walkStmts func(list []ast.Stmt, env *arithEnv)

	checkExpr = func(e ast.Expr, env *arithEnv) {
		if e == nil || env.unreach {
			return
		}
		if be, ok := e.(*ast.BinaryExpr); ok && cp.info.Types[be].Value == nil {
			if dstRange, isInt := intTypeBounds(cp.info.Types[be].Type); isInt {
				checkExpr(be.X, env)
				checkExpr(be.Y, env)
				switch be.Op {
				case token.ADD, token.SUB, token.MUL:
					res := evalExpr(be, env)
					if !fitsInterval(res, dstRange) && emitFails {
						v.addFail("UNCHECKED_INT_ARITH", v.locOf(be.Pos()), "raw integer %s (%s) in %s is not provably free of overflow without rt.Safe*", be.Op, cp.info.Types[be].Type, fspec.Name)
					}
					return
				case token.QUO, token.REM:
					l := evalExpr(be.X, env)
					r := evalExpr(be.Y, env)
					rk, hasRK := exprKeyOf(be.Y)
					nonZero := !r.contains(bigZero) || (hasRK && env.neqZero[rk])
					noMinNegOne := dstRange.lo.Sign() >= 0 || l.lo.Cmp(dstRange.lo) > 0 || !r.contains(bigNegOne) || (hasRK && env.neqNegOne[rk])
					if (!nonZero || !noMinNegOne) && emitFails {
						v.addFail("UNCHECKED_INT_ARITH", v.locOf(be.Pos()), "raw integer %s (%s) in %s is not provably safe from zero division or overflow without rt.Safe*", be.Op, cp.info.Types[be].Type, fspec.Name)
					}
					return
				}
			}
		}
		if be, ok := e.(*ast.BinaryExpr); ok && (be.Op == token.LAND || be.Op == token.LOR) {
			checkExpr(be.X, env)
			rhsEnv := env.clone()
			refineCond(be.X, be.Op == token.LAND, rhsEnv)
			checkExpr(be.Y, rhsEnv)
			return
		}
		if ue, ok := e.(*ast.UnaryExpr); ok && ue.Op == token.SUB && cp.info.Types[ue].Value == nil {
			if dstRange, isInt := intTypeBounds(cp.info.Types[ue].Type); isInt {
				checkExpr(ue.X, env)
				if !fitsInterval(evalExpr(ue, env), dstRange) && emitFails {
					v.addFail("UNCHECKED_INT_ARITH", v.locOf(ue.Pos()), "raw integer unary negation (%s) in %s is not provably free of overflow without rt.SafeNeg", cp.info.Types[ue].Type, fspec.Name)
				}
				return
			}
		}
		switch x := e.(type) {
		case *ast.ParenExpr:
			checkExpr(x.X, env)
		case *ast.BinaryExpr:
			checkExpr(x.X, env)
			checkExpr(x.Y, env)
		case *ast.UnaryExpr:
			checkExpr(x.X, env)
		case *ast.CallExpr:
			checkExpr(x.Fun, env)
			for _, a := range x.Args {
				checkExpr(a, env)
			}
		case *ast.SelectorExpr:
			checkExpr(x.X, env)
		case *ast.IndexExpr:
			checkExpr(x.X, env)
			checkExpr(x.Index, env)
		case *ast.IndexListExpr:
			checkExpr(x.X, env)
			for _, ix := range x.Indices {
				checkExpr(ix, env)
			}
		case *ast.SliceExpr:
			checkExpr(x.X, env)
			checkExpr(x.Low, env)
			checkExpr(x.High, env)
			checkExpr(x.Max, env)
		case *ast.StarExpr:
			checkExpr(x.X, env)
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				checkExpr(elt, env)
			}
		case *ast.KeyValueExpr:
			checkExpr(x.Key, env)
			checkExpr(x.Value, env)
		case *ast.TypeAssertExpr:
			checkExpr(x.X, env)
		case *ast.FuncLit:
			if x.Body != nil {
				walkStmts(x.Body.List, env.clone())
			}
		}
	}

	walkStmt = func(st ast.Stmt, env *arithEnv) {
		if st == nil || env.unreach {
			return
		}
		switch s := st.(type) {
		case *ast.BlockStmt:
			walkStmts(s.List, env)
		case *ast.ExprStmt:
			checkExpr(s.X, env)
		case *ast.ReturnStmt:
			for _, r := range s.Results {
				checkExpr(r, env)
			}
			env.unreach = true
		case *ast.BranchStmt:
			if s.Tok == token.FALLTHROUGH {
				if emitFails {
					v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "fallthrough statement in %s is outside verified subset", fspec.Name)
				}
				return
			}
			if s.Tok == token.CONTINUE {
				if s.Label != nil {
					if emitFails {
						v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "labeled continue statement in %s is outside verified subset", fspec.Name)
					}
					env.unreach = true
					return
				}
				if len(loopContEnvs) > 0 && !env.unreach {
					top := len(loopContEnvs) - 1
					loopContEnvs[top] = append(loopContEnvs[top], env.clone())
				}
			}
			env.unreach = true
		case *ast.DeclStmt:
			if gd, ok := s.Decl.(*ast.GenDecl); ok {
				for _, spec := range gd.Specs {
					if vs, ok := spec.(*ast.ValueSpec); ok {
						for i, val := range vs.Values {
							checkExpr(val, env)
							if i < len(vs.Names) {
								if obj := cp.info.Defs[vs.Names[i]]; obj != nil && !mutable[obj] {
									env.killBoolCondsFor(obj)
									if dstRange, isInt := intTypeBounds(obj.Type()); isInt {
										iv := evalExpr(val, env)
										if !fitsInterval(iv, dstRange) {
											iv = dstRange
										}
										env.setBound(ivKey{obj: obj}, iv)
									} else if isBoolType(obj.Type()) {
										if deps, ok := collectPureCondDeps(val, cp.info, mutable); ok {
											env.boolConds[obj] = boolCondEntry{expr: val, deps: deps}
										}
									}
								}
							}
						}
					}
				}
			}
		case *ast.AssignStmt:
			for _, lhs := range s.Lhs {
				checkExpr(lhs, env)
			}
			for _, rhs := range s.Rhs {
				checkExpr(rhs, env)
			}
			rhsVals := make([]bigInterval, len(s.Rhs))
			rhsKeys := make([]ivKey, len(s.Rhs))
			rhsHasKey := make([]bool, len(s.Rhs))
			for i, rhs := range s.Rhs {
				rhsVals[i] = evalExpr(rhs, env)
				rhsKeys[i], rhsHasKey[i] = exprKeyOf(rhs)
			}
			for i, lhs := range s.Lhs {
				id, isID := lhs.(*ast.Ident)
				if !isID {
					if root := lhsRootIdent(lhs); root != nil {
						env.killObj(cp.info.Uses[root])
					}
					continue
				}
				var obj types.Object
				if s.Tok == token.DEFINE {
					obj = cp.info.Defs[id]
					if obj == nil {
						obj = cp.info.Uses[id]
					}
				} else {
					obj = cp.info.Uses[id]
				}
				if obj == nil {
					continue
				}
				env.killBoolCondsFor(obj)
				if mutable[obj] {
					continue
				}
				if (s.Tok == token.DEFINE || s.Tok == token.ASSIGN) && len(s.Lhs) == len(s.Rhs) {
					if dstRange, isInt := intTypeBounds(obj.Type()); isInt {
						selfAssign := rhsHasKey[i] && rhsKeys[i].obj == obj
						iv := rhsVals[i]
						if !fitsInterval(iv, dstRange) {
							iv = dstRange
						}
						env.setBound(ivKey{obj: obj}, iv)
						if rhsHasKey[i] && !selfAssign && fitsInterval(rhsVals[i], dstRange) {
							env.addDiff(ivKey{obj: obj}, rhsKeys[i], bigZero)
							env.addDiff(rhsKeys[i], ivKey{obj: obj}, bigZero)
						}
					} else if isBoolType(obj.Type()) {
						if deps, ok := collectPureCondDeps(s.Rhs[i], cp.info, mutable); ok {
							env.boolConds[obj] = boolCondEntry{expr: s.Rhs[i], deps: deps}
						}
					}
				} else {
					env.killObj(obj)
				}
			}
			if (s.Tok == token.ADD_ASSIGN || s.Tok == token.SUB_ASSIGN || s.Tok == token.MUL_ASSIGN || s.Tok == token.QUO_ASSIGN || s.Tok == token.REM_ASSIGN) && len(s.Lhs) == 1 && isAnyIntType(cp.info.Types[s.Lhs[0]].Type) && emitFails {
				v.addFail("UNCHECKED_INT_ARITH", v.locOf(s.Pos()), "raw integer compound assignment %s in %s is forbidden without rt.Safe*", s.Tok, fspec.Name)
			}
		case *ast.IncDecStmt:
			checkExpr(s.X, env)
			if root := lhsRootIdent(s.X); root != nil {
				env.killObj(cp.info.Uses[root])
			}
			if isAnyIntType(cp.info.Types[s.X].Type) && emitFails {
				v.addFail("UNCHECKED_INT_ARITH", v.locOf(s.Pos()), "raw integer %s in %s is forbidden without rt.Safe*", s.Tok, fspec.Name)
			}
		case *ast.IfStmt:
			subEnv := env.clone()
			if s.Init != nil {
				walkStmt(s.Init, subEnv)
			}
			checkExpr(s.Cond, subEnv)
			thenEnv := subEnv.clone()
			refineCond(s.Cond, true, thenEnv)
			walkStmts(s.Body.List, thenEnv)
			elseEnv := subEnv.clone()
			refineCond(s.Cond, false, elseEnv)
			if s.Else != nil {
				walkStmt(s.Else, elseEnv)
			}
			*env = *joinArithEnv(thenEnv, elseEnv, false)
		case *ast.ForStmt:
			head := env.clone()
			if s.Init != nil {
				walkStmt(s.Init, head)
			}
			prevEmit := emitFails
			emitFails = false
			for iter := 0; iter < 8; iter++ {
				bodyEnv := head.clone()
				if s.Cond != nil {
					refineCond(s.Cond, true, bodyEnv)
				}
				loopContEnvs = append(loopContEnvs, nil)
				if s.Body != nil {
					walkStmts(s.Body.List, bodyEnv)
				}
				conts := loopContEnvs[len(loopContEnvs)-1]
				loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
				for _, ce := range conts {
					bodyEnv = joinArithEnv(bodyEnv, ce, false)
				}
				if s.Post != nil && !bodyEnv.unreach {
					walkStmt(s.Post, bodyEnv)
				}
				nextHead := joinArithEnv(head, bodyEnv, iter >= 1)
				if arithEnvEqual(head, nextHead) {
					head = nextHead
					break
				}
				head = nextHead
				if iter == 7 {
					for obj := range collectMutableObjects(s, cp.info) {
						head.killObj(obj)
					}
				}
			}
			emitFails = prevEmit
			if s.Cond != nil {
				checkExpr(s.Cond, head)
			}
			bodyEnv := head.clone()
			if s.Cond != nil {
				refineCond(s.Cond, true, bodyEnv)
			}
			loopContEnvs = append(loopContEnvs, nil)
			if s.Body != nil {
				walkStmts(s.Body.List, bodyEnv)
			}
			conts := loopContEnvs[len(loopContEnvs)-1]
			loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
			for _, ce := range conts {
				bodyEnv = joinArithEnv(bodyEnv, ce, false)
			}
			if s.Post != nil && !bodyEnv.unreach {
				walkStmt(s.Post, bodyEnv)
			}
			// Exit env conservatively drops mutated vars unless bounded by loop cond exit without break.
			exitEnv := head.clone()
			for obj := range collectMutableObjects(s, cp.info) {
				exitEnv.killObj(obj)
			}
			*env = *exitEnv
		case *ast.RangeStmt:
			checkExpr(s.X, env)
			head := env.clone()
			killRangeVars := func(e *arithEnv) {
				for _, ke := range []ast.Expr{s.Key, s.Value} {
					if id, ok := ke.(*ast.Ident); ok && id.Name != "_" {
						if obj := cp.info.Defs[id]; obj != nil {
							e.killObj(obj)
						} else if obj := cp.info.Uses[id]; obj != nil {
							e.killObj(obj)
						}
					}
				}
			}
			prevEmit := emitFails
			emitFails = false
			for iter := 0; iter < 8; iter++ {
				bodyEnv := head.clone()
				killRangeVars(bodyEnv)
				loopContEnvs = append(loopContEnvs, nil)
				if s.Body != nil {
					walkStmts(s.Body.List, bodyEnv)
				}
				conts := loopContEnvs[len(loopContEnvs)-1]
				loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
				for _, ce := range conts {
					bodyEnv = joinArithEnv(bodyEnv, ce, false)
				}
				nextHead := joinArithEnv(head, bodyEnv, iter >= 1)
				if arithEnvEqual(head, nextHead) {
					head = nextHead
					break
				}
				head = nextHead
				if iter == 7 {
					for obj := range collectMutableObjects(s, cp.info) {
						head.killObj(obj)
					}
				}
			}
			emitFails = prevEmit
			bodyEnv := head.clone()
			killRangeVars(bodyEnv)
			loopContEnvs = append(loopContEnvs, nil)
			if s.Body != nil {
				walkStmts(s.Body.List, bodyEnv)
			}
			loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
			exitEnv := head.clone()
			for obj := range collectMutableObjects(s, cp.info) {
				exitEnv.killObj(obj)
			}
			*env = *exitEnv
		case *ast.SwitchStmt:
			swEnv := env.clone()
			if s.Init != nil {
				walkStmt(s.Init, swEnv)
			}
			checkExpr(s.Tag, swEnv)
			if s.Body != nil {
				for _, item := range s.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok {
						continue
					}
					cEnv := swEnv.clone()
					for _, ce := range cc.List {
						checkExpr(ce, cEnv)
					}
					walkStmts(cc.Body, cEnv)
				}
				for obj := range collectMutableObjects(s.Body, cp.info) {
					env.killObj(obj)
				}
			}
		case *ast.LabeledStmt:
			walkStmt(s.Stmt, env)
		case *ast.DeferStmt:
			checkExpr(s.Call, env)
		case *ast.GoStmt:
			checkExpr(s.Call, env)
		case *ast.TypeSwitchStmt:
			if emitFails {
				v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "type switch statement in %s is outside verified subset", fspec.Name)
			}
			for obj := range collectMutableObjects(s, cp.info) {
				env.killObj(obj)
			}
		case *ast.SelectStmt:
			if emitFails {
				v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "select statement in %s is outside verified subset", fspec.Name)
			}
			for obj := range collectMutableObjects(s, cp.info) {
				env.killObj(obj)
			}
		case *ast.SendStmt:
			checkExpr(s.Chan, env)
			checkExpr(s.Value, env)
		}
	}

	walkStmts = func(list []ast.Stmt, env *arithEnv) {
		for _, st := range list {
			walkStmt(st, env)
			if env.unreach {
				break
			}
		}
	}

	switch r := root.(type) {
	case *ast.BlockStmt:
		walkStmts(r.List, initEnv)
	case ast.Stmt:
		walkStmt(r, initEnv)
	case ast.Expr:
		checkExpr(r, initEnv)
	}
}

func (v *verifier) evalGlobalConstBounds(cp *checkedPkg, sealedImport string, typeBounds map[string]bigInterval) (map[types.Object]bool, map[types.Object]bigInterval) {
	globals := make(map[types.Object]bool)
	bounds := make(map[types.Object]bigInterval)
	for _, f := range cp.files {
		for _, decl := range f.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || (gd.Tok != token.VAR && gd.Tok != token.CONST) {
				continue
			}
			for _, spec := range gd.Specs {
				vs := spec.(*ast.ValueSpec)
				for i, name := range vs.Names {
					if name.Name == "_" || !strings.HasPrefix(name.Name, "wc_") {
						continue
					}
					obj := cp.info.Defs[name]
					if obj == nil {
						continue
					}
					globals[obj] = true
					if i < len(vs.Values) && isInt64Type(obj.Type()) {
						tv := cp.info.Types[vs.Values[i]]
						if tv.Value != nil {
							if iv, ok := new(big.Int).SetString(constant.ToInt(tv.Value).ExactString(), 0); ok {
								bounds[obj] = pointInterval(iv)
							}
						}
					} else if nm, ok := types.Unalias(obj.Type()).(*types.Named); ok && nm.Obj().Pkg() != nil && nm.Obj().Pkg().Path() == sealedImport {
						if tb, has := typeBounds[nm.Obj().Name()]; has {
							bounds[obj] = tb
						}
					}
				}
			}
		}
	}
	return globals, bounds
}
