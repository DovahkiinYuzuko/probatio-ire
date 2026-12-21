package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
)

func extractSealedRegexpPattern(expr ast.Expr) (string, bool) {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return "", false
	}
	return stringLit(call.Args[0])
}

func manifestBaseGoType(base string) string {
	switch base {
	case "int":
		return "int64"
	case "float64":
		return "float64"
	case "string":
		return "string"
	case "bool":
		return "bool"
	case "bytes":
		return "[]byte"
	case "uint64":
		return "uint64"
	default:
		return base
	}
}

func exprInt64Const(e ast.Expr, info *types.Info) (int64, bool) {
	if tv, ok := info.Types[e]; ok && tv.Value != nil {
		iv := constant.ToInt(tv.Value)
		if iv.Kind() == constant.Int {
			if v, exact := constant.Int64Val(iv); exact {
				return v, true
			}
		}
	}
	return 0, false
}

func exprFloat64Const(e ast.Expr, info *types.Info) (float64, bool) {
	if tv, ok := info.Types[e]; ok && tv.Value != nil {
		fv := constant.ToFloat(tv.Value)
		if fv.Kind() == constant.Float {
			v, _ := constant.Float64Val(fv)
			if !math.IsNaN(v) && !math.IsInf(v, 0) {
				return v, true
			}
		}
	}
	return 0, false
}

func exprBoolConst(e ast.Expr, info *types.Info) (bool, bool) {
	if tv, ok := info.Types[e]; ok && tv.Value != nil && tv.Value.Kind() == constant.Bool {
		return constant.BoolVal(tv.Value), true
	}
	return false, false
}

func exprStringConst(e ast.Expr, info *types.Info) (string, bool) {
	if s, ok := stringLit(e); ok {
		return s, true
	}
	if tv, ok := info.Types[e]; ok && tv.Value != nil && tv.Value.Kind() == constant.String {
		return constant.StringVal(tv.Value), true
	}
	return "", false
}

func isReturnRTErrBlock(blk *ast.BlockStmt, info *types.Info, rtImport, sealedImport, wrapName string) bool {
	if blk == nil || len(blk.List) != 1 {
		return false
	}
	ret, ok := blk.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	call, ok := unwrapParens(ret.Results[0]).(*ast.CallExpr)
	if !ok || !isDirectRTFuncCall(call, info, rtImport, "Err") || len(call.Args) != 1 {
		return false
	}
	tv, ok := info.Types[call]
	if !ok || !isNamedType(tv.Type, rtImport, "Result") {
		return false
	}
	if nm, ok := types.Unalias(tv.Type).(*types.Named); ok && nm.TypeArgs() != nil && nm.TypeArgs().Len() == 1 {
		return isNamedType(nm.TypeArgs().At(0), sealedImport, wrapName)
	}
	return false
}

func isReturnRTOkWrapper(st ast.Stmt, info *types.Info, rtImport, sealedImport, wrapName string, valParam types.Object) bool {
	ret, ok := st.(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	call, ok := unwrapParens(ret.Results[0]).(*ast.CallExpr)
	if !ok || !isDirectRTFuncCall(call, info, rtImport, "Ok") || len(call.Args) != 1 {
		return false
	}
	cl, ok := unwrapParens(call.Args[0]).(*ast.CompositeLit)
	if !ok || len(cl.Elts) != 2 {
		return false
	}
	if !isNamedType(info.TypeOf(cl), sealedImport, wrapName) {
		return false
	}
	seenV, seenOk := false, false
	for _, elt := range cl.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			return false
		}
		k, ok := kv.Key.(*ast.Ident)
		if !ok {
			return false
		}
		switch k.Name {
		case "v":
			id, ok := unwrapParens(kv.Value).(*ast.Ident)
			if !ok || info.Uses[id] != valParam {
				return false
			}
			seenV = true
		case "ok":
			bv, ok := exprBoolConst(kv.Value, info)
			if !ok || !bv {
				return false
			}
			seenOk = true
		default:
			return false
		}
	}
	return seenV && seenOk
}

func (v *verifier) verifySealedValueMethod(cp *checkedPkg, d *ast.FuncDecl, t manifestType) {
	gn := "Probatio_" + t.Name
	if d == nil || d.Recv == nil || len(d.Recv.List) != 1 || len(d.Recv.List[0].Names) != 1 || d.Body == nil {
		v.addFail("INVALID_SEALED_BODY", cp.relDir, "sealed.%s.Value() is missing or malformed", gn)
		return
	}
	loc := v.locOf(d.Pos())
	recvObj := cp.info.Defs[d.Recv.List[0].Names[0]]
	if recvObj == nil || len(d.Body.List) != 2 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.%s.Value() must guard !w.ok with panic and return w.v", gn)
		return
	}
	ifSt, ok := d.Body.List[0].(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || !isNegatedRecvField(ifSt.Cond, cp.info, recvObj, "ok") || !blockCallsBuiltinPanicUnconditionally(ifSt.Body, cp.info) {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.%s.Value() must begin with `if !w.ok { panic(...) }`", gn)
		return
	}
	ret, ok := d.Body.List[1].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.%s.Value() must return w.v", gn)
		return
	}
	sel, ok := unwrapParens(ret.Results[0]).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "v" {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.%s.Value() must return receiver field w.v", gn)
		return
	}
	xid, ok := unwrapParens(sel.X).(*ast.Ident)
	if !ok || cp.info.Uses[xid] != recvObj {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.%s.Value() must return receiver field w.v", gn)
	}
}

func (v *verifier) verifySealedMustFunc(cp *checkedPkg, d *ast.FuncDecl, t manifestType) {
	gn := "Probatio_" + t.Name
	if d == nil || d.Recv != nil || d.Body == nil {
		v.addFail("INVALID_SEALED_BODY", cp.relDir, "sealed.Must_%s is missing or malformed", t.Name)
		return
	}
	loc := v.locOf(d.Pos())
	params := flattenParams(d.Type.Params, cp.info)
	if len(params) != 1 || params[0].obj == nil || len(d.Body.List) != 3 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must delegate strictly to Parse_%s, panic on !r.IsOk, and return r.Val", t.Name, t.Name)
		return
	}
	paramObj := params[0].obj
	as, ok := d.Body.List[0].(*ast.AssignStmt)
	if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must start with r := Parse_%s(v)", t.Name, t.Name)
		return
	}
	rid, ok := as.Lhs[0].(*ast.Ident)
	if !ok {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must bind Parse_%s result", t.Name, t.Name)
		return
	}
	rObj := cp.info.Defs[rid]
	call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must invoke Parse_%s(v)", t.Name, t.Name)
		return
	}
	fid, ok := unwrapParens(call.Fun).(*ast.Ident)
	fnObj, _ := cp.info.Uses[fid].(*types.Func)
	aid, okArg := unwrapParens(call.Args[0]).(*ast.Ident)
	if !ok || fnObj == nil || fnObj.Pkg() != cp.pkg || fnObj.Name() != "Parse_"+t.Name || !okArg || cp.info.Uses[aid] != paramObj {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must invoke Parse_%s(v) with unmodified argument", t.Name, t.Name)
		return
	}
	ifSt, ok := d.Body.List[1].(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || !isNegatedRecvField(ifSt.Cond, cp.info, rObj, "IsOk") || !blockCallsBuiltinPanicUnconditionally(ifSt.Body, cp.info) {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must guard `if !r.IsOk { panic(...) }`", t.Name)
		return
	}
	ret, ok := d.Body.List[2].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must return r.Val", t.Name)
		return
	}
	sel, ok := unwrapParens(ret.Results[0]).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Val" {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must return r.Val", t.Name)
		return
	}
	xid, ok := unwrapParens(sel.X).(*ast.Ident)
	if !ok || cp.info.Uses[xid] != rObj {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must return r.Val", t.Name)
		return
	}
	if fn, ok := cp.info.Defs[d.Name].(*types.Func); ok {
		sig := fn.Type().(*types.Signature)
		if sig.Results().Len() != 1 || !isNamedType(sig.Results().At(0).Type(), cp.importPath, gn) {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.Must_%s must return %s", t.Name, gn)
		}
	}
}

func (v *verifier) verifySealedParseFunc(cp *checkedPkg, d *ast.FuncDecl, t manifestType, regexpPats map[*types.Var]string, rtImport string) {
	if d == nil || d.Recv != nil || d.Body == nil || len(d.Body.List) == 0 {
		v.addFail("INVALID_PARSER", cp.relDir, "sealed.Parse_%s is missing or has empty body", t.Name)
		return
	}
	loc := v.locOf(d.Pos())
	gn := "Probatio_" + t.Name
	params := flattenParams(d.Type.Params, cp.info)
	if len(params) != 1 || params[0].obj == nil {
		v.addFail("INVALID_PARSER", loc, "sealed.Parse_%s must take exactly 1 parameter", t.Name)
		return
	}
	paramObj := params[0].obj
	wantBaseGo := manifestBaseGoType(t.Base)
	if paramObj.Type().String() != wantBaseGo {
		v.addFail("INVALID_PARSER", loc, "sealed.Parse_%s parameter type mismatch: got %s want %s", t.Name, paramObj.Type().String(), wantBaseGo)
		return
	}
	if stmtsMutateOrShadow(d.Body.List, cp.info, paramObj) {
		v.addFail("INVALID_PARSER", loc, "sealed.Parse_%s must not mutate or shadow its input parameter", t.Name)
		return
	}

	stmts := d.Body.List
	if !isReturnRTOkWrapper(stmts[len(stmts)-1], cp.info, rtImport, cp.importPath, gn, paramObj) {
		v.addFail("INVALID_PARSER", loc, "sealed.Parse_%s must end with `return rt.Ok(%s{v: v, ok: true})`", t.Name, gn)
		return
	}
	checks := stmts[:len(stmts)-1]

	if t.Base == "float64" {
		if len(checks) == 0 || !isFloatFiniteGuard(checks[0], cp.info, paramObj, rtImport, cp.importPath, gn) {
			v.addFail("INVALID_PARSER", loc, "sealed.Parse_%s (float64) must begin with finite NaN/Inf guard", t.Name)
			return
		}
		checks = checks[1:]
	}

	if t.IsUnion {
		if len(checks) != 1 || !matchesUnionSwitch(checks[0], cp.info, paramObj, t, rtImport, cp.importPath, gn) {
			v.addFail("INVALID_PARSER", loc, "sealed.Parse_%s union switch does not match manifest literals", t.Name)
		}
		return
	}

	if len(checks) != len(t.Constraints) {
		v.addFail("INVALID_PARSER", loc, "sealed.Parse_%s has %d constraint guard(s), expected %d from manifest", t.Name, len(checks), len(t.Constraints))
		return
	}
	matched := make([]bool, len(t.Constraints))
	for _, st := range checks {
		found := false
		for ci, c := range t.Constraints {
			if matched[ci] {
				continue
			}
			if matchesConstraintGuard(st, cp.info, paramObj, c, regexpPats, rtImport, cp.importPath, gn) {
				matched[ci] = true
				found = true
				break
			}
		}
		if !found {
			v.addFail("INVALID_PARSER", v.locOf(st.Pos()), "sealed.Parse_%s contains unexpected or mismatched constraint check", t.Name)
			return
		}
	}
}

func isStdlibFuncCall(e ast.Expr, info *types.Info, pkgPath, fnName string) (*ast.CallExpr, bool) {
	call, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || call.Ellipsis.IsValid() {
		return nil, false
	}
	sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, false
	}
	fn, ok := info.Uses[sel.Sel].(*types.Func)
	if !ok || fn.Pkg() == nil || fn.Pkg().Path() != pkgPath || fn.Name() != fnName {
		return nil, false
	}
	return call, true
}

func isFloatFiniteGuard(st ast.Stmt, info *types.Info, paramObj types.Object, rtImport, sealedImport, gn string) bool {
	ifSt, ok := st.(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || !isReturnRTErrBlock(ifSt.Body, info, rtImport, sealedImport, gn) {
		return false
	}
	terms := collectOrTerms(ifSt.Cond)
	if len(terms) != 2 {
		return false
	}
	hasNaN := false
	hasInf := false
	for _, tm := range terms {
		if call, ok := isStdlibFuncCall(tm, info, "math", "IsNaN"); ok && len(call.Args) == 1 {
			if id, ok := unwrapParens(call.Args[0]).(*ast.Ident); ok && info.Uses[id] == paramObj {
				hasNaN = true
				continue
			}
			if be, ok := unwrapParens(call.Args[0]).(*ast.BinaryExpr); ok && be.Op == token.SUB {
				lx, ok1 := unwrapParens(be.X).(*ast.Ident)
				ly, ok2 := unwrapParens(be.Y).(*ast.Ident)
				if ok1 && ok2 && info.Uses[lx] == paramObj && info.Uses[ly] == paramObj {
					hasInf = true
					continue
				}
			}
		}
		if call, ok := isStdlibFuncCall(tm, info, "math", "IsInf"); ok && len(call.Args) == 2 {
			if id, ok := unwrapParens(call.Args[0]).(*ast.Ident); ok && info.Uses[id] == paramObj {
				if iv, ok := exprInt64Const(call.Args[1], info); ok && iv == 0 {
					hasInf = true
					continue
				}
			}
		}
		return false
	}
	return hasNaN && hasInf
}

func matchesUnionSwitch(st ast.Stmt, info *types.Info, paramObj types.Object, t manifestType, rtImport, sealedImport, gn string) bool {
	sw, ok := st.(*ast.SwitchStmt)
	if !ok || sw.Init != nil || sw.Tag == nil || sw.Body == nil || len(sw.Body.List) != 2 {
		return false
	}
	tid, ok := unwrapParens(sw.Tag).(*ast.Ident)
	if !ok || info.Uses[tid] != paramObj {
		return false
	}
	var allowedClause, defaultClause *ast.CaseClause
	for _, item := range sw.Body.List {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			return false
		}
		if len(cc.List) == 0 {
			defaultClause = cc
		} else {
			allowedClause = cc
		}
	}
	if allowedClause == nil || defaultClause == nil || len(allowedClause.Body) != 0 {
		return false
	}
	if !isReturnRTErrBlock(&ast.BlockStmt{List: defaultClause.Body}, info, rtImport, sealedImport, gn) {
		return false
	}
	switch t.Base {
	case "string":
		if len(allowedClause.List) != len(t.StringLiterals) {
			return false
		}
		want := make(map[string]int, len(t.StringLiterals))
		for _, s := range t.StringLiterals {
			want[s]++
		}
		for _, expr := range allowedClause.List {
			sv, ok := exprStringConst(expr, info)
			if !ok || want[sv] == 0 {
				return false
			}
			want[sv]--
		}
		return true
	case "int":
		if len(allowedClause.List) != len(t.IntLiterals) {
			return false
		}
		want := make(map[int64]int, len(t.IntLiterals))
		for _, iv := range t.IntLiterals {
			want[iv]++
		}
		for _, expr := range allowedClause.List {
			iv, ok := exprInt64Const(expr, info)
			if !ok || want[iv] == 0 {
				return false
			}
			want[iv]--
		}
		return true
	case "float64":
		if len(allowedClause.List) != len(t.FloatLiterals) {
			return false
		}
		used := make([]bool, len(t.FloatLiterals))
		for _, expr := range allowedClause.List {
			fv, ok := exprFloat64Const(expr, info)
			if !ok {
				return false
			}
			matched := false
			for i, wf := range t.FloatLiterals {
				if !used[i] && wf == fv {
					used[i] = true
					matched = true
					break
				}
			}
			if !matched {
				return false
			}
		}
		return true
	case "bool":
		if len(allowedClause.List) != len(t.BoolLiterals) {
			return false
		}
		want := make(map[bool]int, len(t.BoolLiterals))
		for _, bv := range t.BoolLiterals {
			want[bv]++
		}
		for _, expr := range allowedClause.List {
			bv, ok := exprBoolConst(expr, info)
			if !ok || want[bv] == 0 {
				return false
			}
			want[bv]--
		}
		return true
	default:
		return false
	}
}

func isIdentObj(e ast.Expr, info *types.Info, obj types.Object) bool {
	id, ok := unwrapParens(e).(*ast.Ident)
	return ok && info.Uses[id] == obj
}

func matchesIntBoundCmp(e ast.Expr, info *types.Info, target types.Object, op token.Token, want int64) bool {
	be, ok := unwrapParens(e).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if be.Op == op && isIdentObj(be.X, info, target) {
		if iv, ok := exprInt64Const(be.Y, info); ok && iv == want {
			return true
		}
	}
	var flipped token.Token
	switch op {
	case token.LSS:
		flipped = token.GTR
	case token.GTR:
		flipped = token.LSS
	default:
		return false
	}
	if be.Op == flipped && isIdentObj(be.Y, info, target) {
		if iv, ok := exprInt64Const(be.X, info); ok && iv == want {
			return true
		}
	}
	return false
}

func matchesFloatBoundCmp(e ast.Expr, info *types.Info, target types.Object, op token.Token, want float64) bool {
	be, ok := unwrapParens(e).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if be.Op == op && isIdentObj(be.X, info, target) {
		if fv, ok := exprFloat64Const(be.Y, info); ok && fv == want {
			return true
		}
	}
	var flipped token.Token
	switch op {
	case token.LSS:
		flipped = token.GTR
	case token.GTR:
		flipped = token.LSS
	default:
		return false
	}
	if be.Op == flipped && isIdentObj(be.Y, info, target) {
		if fv, ok := exprFloat64Const(be.X, info); ok && fv == want {
			return true
		}
	}
	return false
}

func matchesConstraintGuard(st ast.Stmt, info *types.Info, paramObj types.Object, c manifestConstraint, regexpPats map[*types.Var]string, rtImport, sealedImport, gn string) bool {
	ifSt, ok := st.(*ast.IfStmt)
	if !ok || ifSt.Else != nil || !isReturnRTErrBlock(ifSt.Body, info, rtImport, sealedImport, gn) {
		return false
	}
	switch c.Kind {
	case "nonempty":
		if ifSt.Init != nil {
			return false
		}
		be, ok := unwrapParens(ifSt.Cond).(*ast.BinaryExpr)
		if !ok || be.Op != token.EQL {
			return false
		}
		if isIdentObj(be.X, info, paramObj) {
			s, ok := exprStringConst(be.Y, info)
			return ok && s == ""
		}
		if isIdentObj(be.Y, info, paramObj) {
			s, ok := exprStringConst(be.X, info)
			return ok && s == ""
		}
		return false
	case "len":
		if c.MinInt == nil || c.MaxInt == nil {
			return false
		}
		as, ok := ifSt.Init.(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return false
		}
		nid, ok := as.Lhs[0].(*ast.Ident)
		if !ok {
			return false
		}
		nObj := info.Defs[nid]
		call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr)
		if !ok || !isDirectRTFuncCall(call, info, rtImport, "RuneLen") || len(call.Args) != 1 || !isIdentObj(call.Args[0], info, paramObj) {
			return false
		}
		terms := collectOrTerms(ifSt.Cond)
		if len(terms) != 2 {
			return false
		}
		return (matchesIntBoundCmp(terms[0], info, nObj, token.LSS, *c.MinInt) && matchesIntBoundCmp(terms[1], info, nObj, token.GTR, *c.MaxInt)) ||
			(matchesIntBoundCmp(terms[1], info, nObj, token.LSS, *c.MinInt) && matchesIntBoundCmp(terms[0], info, nObj, token.GTR, *c.MaxInt))
	case "min_len":
		if c.MinInt == nil {
			return false
		}
		as, ok := ifSt.Init.(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return false
		}
		nid, ok := as.Lhs[0].(*ast.Ident)
		if !ok {
			return false
		}
		nObj := info.Defs[nid]
		call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr)
		if !ok || !isDirectRTFuncCall(call, info, rtImport, "RuneLen") || len(call.Args) != 1 || !isIdentObj(call.Args[0], info, paramObj) {
			return false
		}
		return matchesIntBoundCmp(ifSt.Cond, info, nObj, token.LSS, *c.MinInt)
	case "max_len":
		if c.MaxInt == nil {
			return false
		}
		as, ok := ifSt.Init.(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return false
		}
		nid, ok := as.Lhs[0].(*ast.Ident)
		if !ok {
			return false
		}
		nObj := info.Defs[nid]
		call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr)
		if !ok || !isDirectRTFuncCall(call, info, rtImport, "RuneLen") || len(call.Args) != 1 || !isIdentObj(call.Args[0], info, paramObj) {
			return false
		}
		return matchesIntBoundCmp(ifSt.Cond, info, nObj, token.GTR, *c.MaxInt)
	case "range":
		if ifSt.Init != nil {
			return false
		}
		if c.IsFloat {
			if c.MinFlt == nil || c.MaxFlt == nil {
				return false
			}
			terms := collectOrTerms(ifSt.Cond)
			if len(terms) != 3 {
				return false
			}
			hasNaN, hasLo, hasHi := false, false, false
			for _, tm := range terms {
				if call, ok := isStdlibFuncCall(tm, info, "math", "IsNaN"); ok && len(call.Args) == 1 && isIdentObj(call.Args[0], info, paramObj) {
					hasNaN = true
				} else if matchesFloatBoundCmp(tm, info, paramObj, token.LSS, *c.MinFlt) {
					hasLo = true
				} else if matchesFloatBoundCmp(tm, info, paramObj, token.GTR, *c.MaxFlt) {
					hasHi = true
				} else {
					return false
				}
			}
			return hasNaN && hasLo && hasHi
		}
		if c.MinInt == nil || c.MaxInt == nil {
			return false
		}
		terms := collectOrTerms(ifSt.Cond)
		if len(terms) != 2 {
			return false
		}
		return (matchesIntBoundCmp(terms[0], info, paramObj, token.LSS, *c.MinInt) && matchesIntBoundCmp(terms[1], info, paramObj, token.GTR, *c.MaxInt)) ||
			(matchesIntBoundCmp(terms[1], info, paramObj, token.LSS, *c.MinInt) && matchesIntBoundCmp(terms[0], info, paramObj, token.GTR, *c.MaxInt))
	case "pattern":
		if ifSt.Init != nil {
			return false
		}
		un, ok := unwrapParens(ifSt.Cond).(*ast.UnaryExpr)
		if !ok || un.Op != token.NOT {
			return false
		}
		call, ok := unwrapParens(un.X).(*ast.CallExpr)
		if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() || !isIdentObj(call.Args[0], info, paramObj) {
			return false
		}
		sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "MatchString" {
			return false
		}
		reID, ok := unwrapParens(sel.X).(*ast.Ident)
		if !ok {
			return false
		}
		vr, ok := info.Uses[reID].(*types.Var)
		if !ok {
			return false
		}
		pat, hasPat := regexpPats[vr]
		return hasPat && pat == c.Arg
	case "contains", "prefix", "suffix":
		if ifSt.Init != nil {
			return false
		}
		un, ok := unwrapParens(ifSt.Cond).(*ast.UnaryExpr)
		if !ok || un.Op != token.NOT {
			return false
		}
		wantFn := "Contains"
		if c.Kind == "prefix" {
			wantFn = "HasPrefix"
		} else if c.Kind == "suffix" {
			wantFn = "HasSuffix"
		}
		call, ok := isStdlibFuncCall(un.X, info, "strings", wantFn)
		if !ok || len(call.Args) != 2 || !isIdentObj(call.Args[0], info, paramObj) {
			return false
		}
		s, ok := exprStringConst(call.Args[1], info)
		return ok && s == c.Arg
	default:
		return false
	}
}

func (v *verifier) verifySealedCloneFunc(cp *checkedPkg, d *ast.FuncDecl, ot manifestOpaqueType) {
	if d == nil || d.Recv != nil || d.Body == nil {
		v.addFail("INVALID_SEALED_BODY", cp.relDir, "sealed.clone_%s is missing or malformed", ot.Name)
		return
	}
	loc := v.locOf(d.Pos())
	params := flattenParams(d.Type.Params, cp.info)
	if len(params) != 1 || params[0].obj == nil || len(d.Body.List) != 2 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s must have exact nil guard and deep-copy return", ot.Name)
		return
	}
	paramObj := params[0].obj
	full := ot.GoPkg + "." + ot.GoType

	// Body[0]: if v == nil { return ... }
	ifSt, ok := d.Body.List[0].(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || !isIdentNilCmp(ifSt.Cond, cp.info, paramObj, token.EQL) || ifSt.Body == nil || len(ifSt.Body.List) != 1 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s must start with nil guard", ot.Name)
		return
	}
	nilRet, ok := ifSt.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(nilRet.Results) != 1 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s nil guard must return a safe value", ot.Name)
		return
	}
	ret, ok := d.Body.List[1].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s must return deep-copied value", ot.Name)
		return
	}

	switch full {
	case "math/big.Int", "math/big.Rat", "math/big.Float":
		if !isNewOfNamedType(nilRet.Results[0], cp.info, ot.GoPkg, ot.GoType) {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s nil branch must return new(%s)", ot.Name, full)
			return
		}
		call, ok := unwrapParens(ret.Results[0]).(*ast.CallExpr)
		if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() || !isIdentObj(call.Args[0], cp.info, paramObj) {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s must return new(%s).Set(v)", ot.Name, full)
			return
		}
		sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "Set" || !isNewOfNamedType(sel.X, cp.info, ot.GoPkg, ot.GoType) {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s must return new(%s).Set(v)", ot.Name, full)
		}
	case "regexp.Regexp":
		id, ok := unwrapParens(nilRet.Results[0]).(*ast.Ident)
		if !ok {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s nil branch must return nil", ot.Name)
			return
		}
		if _, isNil := cp.info.Uses[id].(*types.Nil); !isNil {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s nil branch must return nil", ot.Name)
			return
		}
		call, ok := unwrapParens(ret.Results[0]).(*ast.CallExpr)
		if !ok || len(call.Args) != 0 || call.Ellipsis.IsValid() {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s must return v.Copy()", ot.Name)
			return
		}
		sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "Copy" || !isIdentObj(sel.X, cp.info, paramObj) {
			v.addFail("INVALID_SEALED_BODY", loc, "sealed.clone_%s must return v.Copy()", ot.Name)
		}
	default:
		v.addFail("UNSAFE_OPAQUE_PTR", loc, "sealed.clone_%s lacks verified deep-copy template for %s", ot.Name, full)
	}
}

func isNewOfNamedType(e ast.Expr, info *types.Info, pkgPath, typeName string) bool {
	call, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || !isBuiltinCallNamed(call, info, "new") || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return false
	}
	tv, ok := info.Types[call.Args[0]]
	return ok && tv.IsType() && isNamedType(tv.Type, pkgPath, typeName)
}
