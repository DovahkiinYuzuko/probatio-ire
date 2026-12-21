package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"strings"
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

// --- caps package SchemaSpec.Validate / SchemaSpec.Rule template verification ---

func unwrapSchemaFieldType(t string) (inner string, optional bool) {
	t = strings.TrimSpace(t)
	if strings.HasSuffix(t, "?") {
		return strings.TrimSpace(t[:len(t)-1]), true
	}
	if strings.HasPrefix(t, "Option<") && strings.HasSuffix(t, ">") {
		return strings.TrimSpace(t[len("Option<") : len(t)-1]), true
	}
	return t, false
}

func (v *verifier) verifySchemaValidateFunc(cp *checkedPkg, d *ast.FuncDecl, sc manifestSchema, typesByName map[string]manifestType, rtImport, sealedImport string) {
	if d == nil || d.Recv != nil || d.Body == nil {
		v.addFail("SCHEMA_FILE_MISMATCH", cp.relDir, "caps.validateSchema_%s is missing or malformed", sc.Name)
		return
	}
	loc := v.locOf(d.Pos())
	params := flattenParams(d.Type.Params, cp.info)
	if len(params) != 1 || params[0].obj == nil || !isNamedOrPtrType(params[0].typ, rtImport, "JsonNode") {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must take (root *rt.JsonNode)", sc.Name)
		return
	}
	rootObj := params[0].obj
	stmts := d.Body.List
	wantLen := 3 + len(sc.Fields)
	if len(stmts) != wantLen {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s has %d statements, expected %d for %d manifest field(s)", sc.Name, len(stmts), wantLen, len(sc.Fields))
		return
	}
	// Body[0]: var errs []string
	ds, ok := stmts[0].(*ast.DeclStmt)
	if !ok {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must start with `var errs []string`", sc.Name)
		return
	}
	gd, ok := ds.Decl.(*ast.GenDecl)
	if !ok || gd.Tok != token.VAR || len(gd.Specs) != 1 {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must start with `var errs []string`", sc.Name)
		return
	}
	vs, ok := gd.Specs[0].(*ast.ValueSpec)
	if !ok || len(vs.Names) != 1 || len(vs.Values) != 0 {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must start with `var errs []string`", sc.Name)
		return
	}
	errsObj := cp.info.Defs[vs.Names[0]]
	if errsObj == nil || errsObj.Type().String() != "[]string" {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s errs variable must have type []string", sc.Name)
		return
	}

	// Body[len-2]: if len(errs) > 0 { return fmt.Errorf(...) }
	if !isSchemaErrsReturnGuard(stmts[len(stmts)-2], cp.info, errsObj) {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must return an error when len(errs) > 0", sc.Name)
		return
	}
	// Body[len-1]: return nil
	ret, ok := stmts[len(stmts)-1].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must end with `return nil`", sc.Name)
		return
	}
	if nid, ok := unwrapParens(ret.Results[0]).(*ast.Ident); !ok {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must end with `return nil`", sc.Name)
		return
	} else if _, isNil := cp.info.Uses[nid].(*types.Nil); !isNil {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s must end with `return nil`", sc.Name)
		return
	}

	// Body[1..len-3]: one field validation if-chain per manifest field (order-independent).
	fieldsByPath := make(map[string]manifestField, len(sc.Fields))
	for _, f := range sc.Fields {
		fieldsByPath[f.Name] = f
	}
	seenPaths := make(map[string]bool, len(sc.Fields))
	for _, st := range stmts[1 : len(stmts)-2] {
		path, ok := verifySchemaFieldValidateStmt(st, cp, rootObj, errsObj, fieldsByPath, typesByName, rtImport, sealedImport)
		if !ok || seenPaths[path] {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(st.Pos()), "caps.validateSchema_%s contains invalid or mismatched field validator", sc.Name)
			return
		}
		seenPaths[path] = true
	}
	if len(seenPaths) != len(sc.Fields) {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "caps.validateSchema_%s does not cover all manifest fields", sc.Name)
	}
}

func isSchemaErrsReturnGuard(st ast.Stmt, info *types.Info, errsObj types.Object) bool {
	ifSt, ok := st.(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || ifSt.Body == nil || len(ifSt.Body.List) != 1 {
		return false
	}
	be, ok := unwrapParens(ifSt.Cond).(*ast.BinaryExpr)
	if !ok || be.Op != token.GTR {
		return false
	}
	lcall, ok := unwrapParens(be.X).(*ast.CallExpr)
	if !ok || !isBuiltinCallNamed(lcall, info, "len") || len(lcall.Args) != 1 || !isIdentObj(lcall.Args[0], info, errsObj) {
		return false
	}
	if iv, ok := exprInt64Const(be.Y, info); !ok || iv != 0 {
		return false
	}
	ret, ok := ifSt.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	_, isFmtErr := isStdlibFuncCall(ret.Results[0], info, "fmt", "Errorf")
	return isFmtErr
}

func isErrsAppendStmt(st ast.Stmt, info *types.Info, errsObj types.Object) bool {
	as, ok := st.(*ast.AssignStmt)
	if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return false
	}
	if !isIdentObj(as.Lhs[0], info, errsObj) {
		return false
	}
	call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr)
	if !ok || !isBuiltinCallNamed(call, info, "append") || len(call.Args) != 2 || call.Ellipsis.IsValid() {
		return false
	}
	return isIdentObj(call.Args[0], info, errsObj)
}

func verifySchemaFieldValidateStmt(st ast.Stmt, cp *checkedPkg, rootObj, errsObj types.Object, fieldsByPath map[string]manifestField, typesByName map[string]manifestType, rtImport, sealedImport string) (string, bool) {
	ifSt, ok := st.(*ast.IfStmt)
	if !ok || ifSt.Init == nil || ifSt.Else == nil || ifSt.Body == nil {
		return "", false
	}
	// Init: node, ok := root.GetPath("<path>")
	as, ok := ifSt.Init.(*ast.AssignStmt)
	if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 2 || len(as.Rhs) != 1 {
		return "", false
	}
	nodeID, ok1 := as.Lhs[0].(*ast.Ident)
	okID, ok2 := as.Lhs[1].(*ast.Ident)
	if !ok1 || !ok2 {
		return "", false
	}
	nodeObj := cp.info.Defs[nodeID]
	okObj := cp.info.Defs[okID]
	call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return "", false
	}
	sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "GetPath" || !isIdentObj(sel.X, cp.info, rootObj) {
		return "", false
	}
	path, ok := stringLit(call.Args[0])
	if !ok {
		return "", false
	}
	mf, exists := fieldsByPath[path]
	if !exists {
		return "", false
	}
	// Cond: !ok
	un, ok := unwrapParens(ifSt.Cond).(*ast.UnaryExpr)
	if !ok || un.Op != token.NOT || !isIdentObj(un.X, cp.info, okObj) {
		return "", false
	}
	if !mf.Optional {
		if len(ifSt.Body.List) != 1 || !isErrsAppendStmt(ifSt.Body.List[0], cp.info, errsObj) {
			return "", false
		}
	} else if len(ifSt.Body.List) != 0 {
		return "", false
	}
	// Else: else if node.Kind == rt.JSONNull { ... } else { ... }
	nullIf, ok := ifSt.Else.(*ast.IfStmt)
	if !ok || nullIf.Init != nil || nullIf.Body == nil || nullIf.Else == nil {
		return "", false
	}
	be, ok := unwrapParens(nullIf.Cond).(*ast.BinaryExpr)
	if !ok || be.Op != token.EQL {
		return "", false
	}
	kindSel, ok := unwrapParens(be.X).(*ast.SelectorExpr)
	nullSel, ok2 := unwrapParens(be.Y).(*ast.SelectorExpr)
	if !ok || !ok2 || kindSel.Sel.Name != "Kind" || !isIdentObj(kindSel.X, cp.info, nodeObj) {
		return "", false
	}
	nullObj := cp.info.Uses[nullSel.Sel]
	if nullObj == nil || nullObj.Pkg() == nil || nullObj.Pkg().Path() != rtImport || nullObj.Name() != "JSONNull" {
		return "", false
	}
	if !mf.Optional {
		if len(nullIf.Body.List) != 1 || !isErrsAppendStmt(nullIf.Body.List[0], cp.info, errsObj) {
			return "", false
		}
	} else if len(nullIf.Body.List) != 0 {
		return "", false
	}
	elseBlk, ok := nullIf.Else.(*ast.BlockStmt)
	if !ok || len(elseBlk.List) != 1 {
		return "", false
	}
	decIf, ok := elseBlk.List[0].(*ast.IfStmt)
	if !ok || decIf.Init == nil || decIf.Else != nil || decIf.Body == nil || len(decIf.Body.List) != 1 {
		return "", false
	}
	decAs, ok := decIf.Init.(*ast.AssignStmt)
	if !ok || decAs.Tok != token.DEFINE || len(decAs.Lhs) != 1 || len(decAs.Rhs) != 1 {
		return "", false
	}
	rid, ok := decAs.Lhs[0].(*ast.Ident)
	if !ok {
		return "", false
	}
	rObj := cp.info.Defs[rid]
	if !isNegatedRecvField(decIf.Cond, cp.info, rObj, "IsOk") || !isErrsAppendStmt(decIf.Body.List[0], cp.info, errsObj) {
		return "", false
	}
	innerType, _ := unwrapSchemaFieldType(mf.Type)
	if !matchesSchemaDecodeExpr(decAs.Rhs[0], cp, nodeObj, innerType, typesByName, sealedImport) {
		return "", false
	}
	return path, true
}

func matchesSchemaDecodeExpr(e ast.Expr, cp *checkedPkg, nodeObj types.Object, innerType string, typesByName map[string]manifestType, sealedImport string) bool {
	if mt, isNamed := typesByName[innerType]; isNamed {
		// Expected IIFE: func() rt.Result[sealed.Probatio_<T>] { b := decode<Base>(node, ...); if !b.IsOk { return rt.Err... }; r := sealed.Parse_<T>(b.Val); if !r.IsOk { return rt.Err... }; return r }()
		call, ok := unwrapParens(e).(*ast.CallExpr)
		if !ok || len(call.Args) != 0 {
			return false
		}
		fl, ok := unwrapParens(call.Fun).(*ast.FuncLit)
		if !ok || fl.Body == nil || len(fl.Body.List) != 5 {
			return false
		}
		// Stmt 0: b := decode<Base>(node, ...)
		bAs, ok := fl.Body.List[0].(*ast.AssignStmt)
		if !ok || bAs.Tok != token.DEFINE || len(bAs.Lhs) != 1 || len(bAs.Rhs) != 1 {
			return false
		}
		bid, ok := bAs.Lhs[0].(*ast.Ident)
		if !ok || !matchesBaseDecodeCall(bAs.Rhs[0], cp, nodeObj, mt.Base) {
			return false
		}
		bObj := cp.info.Defs[bid]
		// Stmt 1: if !b.IsOk { return rt.Err... }
		bIf, ok := fl.Body.List[1].(*ast.IfStmt)
		if !ok || bIf.Init != nil || bIf.Else != nil || !isNegatedRecvField(bIf.Cond, cp.info, bObj, "IsOk") {
			return false
		}
		// Stmt 2: r := sealed.Parse_<T>(b.Val)
		rAs, ok := fl.Body.List[2].(*ast.AssignStmt)
		if !ok || rAs.Tok != token.DEFINE || len(rAs.Lhs) != 1 || len(rAs.Rhs) != 1 {
			return false
		}
		rid, ok := rAs.Lhs[0].(*ast.Ident)
		if !ok {
			return false
		}
		rObj := cp.info.Defs[rid]
		pCall, ok := unwrapParens(rAs.Rhs[0]).(*ast.CallExpr)
		if !ok || len(pCall.Args) != 1 {
			return false
		}
		pSel, ok := unwrapParens(pCall.Fun).(*ast.SelectorExpr)
		if !ok {
			return false
		}
		pFn, ok := cp.info.Uses[pSel.Sel].(*types.Func)
		if !ok || pFn.Pkg() == nil || pFn.Pkg().Path() != sealedImport || pFn.Name() != "Parse_"+mt.Name {
			return false
		}
		argSel, ok := unwrapParens(pCall.Args[0]).(*ast.SelectorExpr)
		if !ok || argSel.Sel.Name != "Val" || !isIdentObj(argSel.X, cp.info, bObj) {
			return false
		}
		// Stmt 3: if !r.IsOk { return rt.Err... }
		rIf, ok := fl.Body.List[3].(*ast.IfStmt)
		if !ok || rIf.Init != nil || rIf.Else != nil || !isNegatedRecvField(rIf.Cond, cp.info, rObj, "IsOk") {
			return false
		}
		// Stmt 4: return r
		ret, ok := fl.Body.List[4].(*ast.ReturnStmt)
		return ok && len(ret.Results) == 1 && isIdentObj(ret.Results[0], cp.info, rObj)
	}
	return matchesBaseDecodeCall(e, cp, nodeObj, innerType)
}

func matchesBaseDecodeCall(e ast.Expr, cp *checkedPkg, nodeObj types.Object, base string) bool {
	call, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || len(call.Args) != 2 || call.Ellipsis.IsValid() || !isIdentObj(call.Args[0], cp.info, nodeObj) {
		return false
	}
	fid, ok := unwrapParens(call.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	fn, ok := cp.info.Uses[fid].(*types.Func)
	if !ok || fn.Pkg() != cp.pkg {
		return false
	}
	switch base {
	case "string":
		return fn.Name() == "decodeString"
	case "int":
		return fn.Name() == "decodeInt"
	case "float64":
		return fn.Name() == "decodeFloat"
	case "bool":
		return fn.Name() == "decodeBool"
	default:
		return false
	}
}

func (v *verifier) verifySchemaRuleExpr(cp *checkedPkg, expr ast.Expr, sc manifestSchema, typesByName map[string]manifestType, rtImport string) {
	loc := v.locOf(expr.Pos())
	un, ok := unwrapParens(expr).(*ast.UnaryExpr)
	if !ok || un.Op != token.AND {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "SchemaSpec.Rule for %q must be &rt.SchemaRule{...}", sc.Name)
		return
	}
	cl, ok := unwrapParens(un.X).(*ast.CompositeLit)
	if !ok || !isNamedType(cp.info.TypeOf(cl), rtImport, "SchemaRule") {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "SchemaSpec.Rule for %q must be &rt.SchemaRule{...}", sc.Name)
		return
	}
	var gotFile string
	var hasFile bool
	var fieldsLit *ast.CompositeLit
	for _, elt := range cl.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(elt.Pos()), "SchemaRule for %q must use keyed fields", sc.Name)
			return
		}
		k, ok := kv.Key.(*ast.Ident)
		if !ok {
			continue
		}
		switch k.Name {
		case "File":
			s, ok := stringLit(kv.Value)
			if !ok {
				v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(kv.Value.Pos()), "SchemaRule.File for %q must be string literal", sc.Name)
				return
			}
			gotFile = s
			hasFile = true
		case "Fields":
			fl, ok := unwrapParens(kv.Value).(*ast.CompositeLit)
			if !ok {
				v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(kv.Value.Pos()), "SchemaRule.Fields for %q must be a slice literal", sc.Name)
				return
			}
			fieldsLit = fl
		default:
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(kv.Pos()), "unexpected field %q in SchemaRule for %q", k.Name, sc.Name)
			return
		}
	}
	if !hasFile || gotFile != sc.File {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "SchemaRule.File mismatch for %q: got %q want %q", sc.Name, gotFile, sc.File)
		return
	}
	if fieldsLit == nil {
		if len(sc.Fields) > 0 {
			v.addFail("SCHEMA_FILE_MISMATCH", loc, "SchemaRule.Fields missing for %q", sc.Name)
		}
		return
	}
	if len(fieldsLit.Elts) != len(sc.Fields) {
		v.addFail("SCHEMA_FILE_MISMATCH", loc, "SchemaRule.Fields count mismatch for %q: got %d want %d", sc.Name, len(fieldsLit.Elts), len(sc.Fields))
		return
	}
	byPath := make(map[string]manifestField, len(sc.Fields))
	for _, f := range sc.Fields {
		byPath[f.Name] = f
	}
	seen := make(map[string]bool, len(sc.Fields))
	for _, elt := range fieldsLit.Elts {
		fcl, ok := unwrapParens(elt).(*ast.CompositeLit)
		if !ok {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(elt.Pos()), "SchemaFieldRule in %q must be a composite literal", sc.Name)
			return
		}
		path, errMsg := matchSchemaFieldRuleLit(fcl, cp.info, byPath, typesByName, rtImport)
		if errMsg != "" {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(fcl.Pos()), "SchemaRule %q: %s", sc.Name, errMsg)
			return
		}
		if seen[path] {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(fcl.Pos()), "SchemaRule %q duplicates field %q", sc.Name, path)
			return
		}
		seen[path] = true
	}
}

func matchSchemaFieldRuleLit(cl *ast.CompositeLit, info *types.Info, byPath map[string]manifestField, typesByName map[string]manifestType, rtImport string) (string, string) {
	var path, base string
	var optional, isUnion bool
	var strLits []string
	var intLits []int64
	var fltLits []float64
	var boolLits []bool
	var constraints []manifestConstraint
	for _, elt := range cl.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			return "", "SchemaFieldRule must use keyed fields"
		}
		k, ok := kv.Key.(*ast.Ident)
		if !ok {
			return "", "invalid SchemaFieldRule key"
		}
		switch k.Name {
		case "Path":
			s, ok := stringLit(kv.Value)
			if !ok {
				return "", "SchemaFieldRule.Path must be string literal"
			}
			path = s
		case "Base":
			s, ok := stringLit(kv.Value)
			if !ok {
				return "", "SchemaFieldRule.Base must be string literal"
			}
			base = s
		case "Optional":
			b, ok := exprBoolConst(kv.Value, info)
			if !ok {
				return "", "SchemaFieldRule.Optional must be bool literal"
			}
			optional = b
		case "IsUnion":
			b, ok := exprBoolConst(kv.Value, info)
			if !ok {
				return "", "SchemaFieldRule.IsUnion must be bool literal"
			}
			isUnion = b
		case "StringLiterals":
			sl, ok := stringSliceLit(kv.Value)
			if !ok {
				return "", "SchemaFieldRule.StringLiterals must be []string literal"
			}
			strLits = sl
		case "IntLiterals":
			il, ok := int64SliceLit(kv.Value, info)
			if !ok {
				return "", "SchemaFieldRule.IntLiterals must be []int64 literal"
			}
			intLits = il
		case "FloatLiterals":
			fl, ok := float64SliceLit(kv.Value, info)
			if !ok {
				return "", "SchemaFieldRule.FloatLiterals must be []float64 literal"
			}
			fltLits = fl
		case "BoolLiterals":
			bl, ok := boolSliceLit(kv.Value, info)
			if !ok {
				return "", "SchemaFieldRule.BoolLiterals must be []bool literal"
			}
			boolLits = bl
		case "Constraints":
			cs, errMsg := parseConstraintRuleSliceLit(kv.Value, info, rtImport)
			if errMsg != "" {
				return "", errMsg
			}
			constraints = cs
		default:
			return "", fmt.Sprintf("unexpected SchemaFieldRule key %q", k.Name)
		}
	}
	mf, exists := byPath[path]
	if !exists {
		return "", fmt.Sprintf("unknown field path %q", path)
	}
	if optional != mf.Optional {
		return "", fmt.Sprintf("field %q optional mismatch: got %v want %v", path, optional, mf.Optional)
	}
	inner, _ := unwrapSchemaFieldType(mf.Type)
	wantBase := inner
	var wantType *manifestType
	if mt, ok := typesByName[inner]; ok {
		wantBase = mt.Base
		mtCopy := mt
		wantType = &mtCopy
	}
	if base != wantBase {
		return "", fmt.Sprintf("field %q base mismatch: got %q want %q", path, base, wantBase)
	}
	if wantType == nil {
		if isUnion || len(strLits) > 0 || len(intLits) > 0 || len(fltLits) > 0 || len(boolLits) > 0 || len(constraints) > 0 {
			return "", fmt.Sprintf("field %q declares unexpected union/constraints for primitive type %q", path, inner)
		}
		return path, ""
	}
	if isUnion != wantType.IsUnion {
		return "", fmt.Sprintf("field %q IsUnion mismatch: got %v want %v", path, isUnion, wantType.IsUnion)
	}
	if !stringMultisetEqual(strLits, wantType.StringLiterals) ||
		!int64MultisetEqual(intLits, wantType.IntLiterals) ||
		!float64MultisetEqual(fltLits, wantType.FloatLiterals) ||
		!boolMultisetEqual(boolLits, wantType.BoolLiterals) {
		return "", fmt.Sprintf("field %q union literals mismatch manifest", path)
	}
	if !constraintsMultisetEqual(constraints, wantType.Constraints) {
		return "", fmt.Sprintf("field %q constraints mismatch manifest", path)
	}
	return path, ""
}

func int64SliceLit(e ast.Expr, info *types.Info) ([]int64, bool) {
	cl, ok := unwrapParens(e).(*ast.CompositeLit)
	if !ok {
		return nil, false
	}
	out := make([]int64, 0, len(cl.Elts))
	for _, elt := range cl.Elts {
		iv, ok := exprInt64Const(elt, info)
		if !ok {
			return nil, false
		}
		out = append(out, iv)
	}
	return out, true
}

func float64SliceLit(e ast.Expr, info *types.Info) ([]float64, bool) {
	cl, ok := unwrapParens(e).(*ast.CompositeLit)
	if !ok {
		return nil, false
	}
	out := make([]float64, 0, len(cl.Elts))
	for _, elt := range cl.Elts {
		fv, ok := exprFloat64Const(elt, info)
		if !ok {
			return nil, false
		}
		out = append(out, fv)
	}
	return out, true
}

func boolSliceLit(e ast.Expr, info *types.Info) ([]bool, bool) {
	cl, ok := unwrapParens(e).(*ast.CompositeLit)
	if !ok {
		return nil, false
	}
	out := make([]bool, 0, len(cl.Elts))
	for _, elt := range cl.Elts {
		bv, ok := exprBoolConst(elt, info)
		if !ok {
			return nil, false
		}
		out = append(out, bv)
	}
	return out, true
}

func parseConstraintRuleSliceLit(e ast.Expr, info *types.Info, rtImport string) ([]manifestConstraint, string) {
	cl, ok := unwrapParens(e).(*ast.CompositeLit)
	if !ok {
		return nil, "Constraints must be slice literal"
	}
	out := make([]manifestConstraint, 0, len(cl.Elts))
	for _, elt := range cl.Elts {
		ccl, ok := unwrapParens(elt).(*ast.CompositeLit)
		if !ok {
			return nil, "ConstraintRule must be composite literal"
		}
		var mc manifestConstraint
		for _, ce := range ccl.Elts {
			kv, ok := ce.(*ast.KeyValueExpr)
			if !ok {
				return nil, "ConstraintRule must use keyed fields"
			}
			k, ok := kv.Key.(*ast.Ident)
			if !ok {
				return nil, "invalid ConstraintRule key"
			}
			switch k.Name {
			case "Kind":
				s, ok := stringLit(kv.Value)
				if !ok {
					return nil, "ConstraintRule.Kind must be string literal"
				}
				mc.Kind = s
			case "Arg":
				s, ok := stringLit(kv.Value)
				if !ok {
					return nil, "ConstraintRule.Arg must be string literal"
				}
				mc.Arg = s
			case "IsFloat":
				b, ok := exprBoolConst(kv.Value, info)
				if !ok {
					return nil, "ConstraintRule.IsFloat must be bool literal"
				}
				mc.IsFloat = b
			case "MinInt":
				iv, ok := extractRTPtrInt64(kv.Value, info, rtImport)
				if !ok {
					return nil, "ConstraintRule.MinInt must be rt.Int64Ptr(<const>)"
				}
				mc.MinInt = &iv
			case "MaxInt":
				iv, ok := extractRTPtrInt64(kv.Value, info, rtImport)
				if !ok {
					return nil, "ConstraintRule.MaxInt must be rt.Int64Ptr(<const>)"
				}
				mc.MaxInt = &iv
			case "MinFlt":
				fv, ok := extractRTPtrFloat64(kv.Value, info, rtImport)
				if !ok {
					return nil, "ConstraintRule.MinFlt must be rt.Float64Ptr(<const>)"
				}
				mc.MinFlt = &fv
			case "MaxFlt":
				fv, ok := extractRTPtrFloat64(kv.Value, info, rtImport)
				if !ok {
					return nil, "ConstraintRule.MaxFlt must be rt.Float64Ptr(<const>)"
				}
				mc.MaxFlt = &fv
			default:
				return nil, fmt.Sprintf("unexpected ConstraintRule field %q", k.Name)
			}
		}
		out = append(out, mc)
	}
	return out, ""
}

func extractRTPtrInt64(e ast.Expr, info *types.Info, rtImport string) (int64, bool) {
	call, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || !isDirectRTFuncCall(call, info, rtImport, "Int64Ptr") || len(call.Args) != 1 {
		return 0, false
	}
	return exprInt64Const(call.Args[0], info)
}

func extractRTPtrFloat64(e ast.Expr, info *types.Info, rtImport string) (float64, bool) {
	call, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || !isDirectRTFuncCall(call, info, rtImport, "Float64Ptr") || len(call.Args) != 1 {
		return 0, false
	}
	return exprFloat64Const(call.Args[0], info)
}

func stringMultisetEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	m := make(map[string]int, len(a))
	for _, x := range a {
		m[x]++
	}
	for _, x := range b {
		if m[x] == 0 {
			return false
		}
		m[x]--
	}
	return true
}

func int64MultisetEqual(a, b []int64) bool {
	if len(a) != len(b) {
		return false
	}
	m := make(map[int64]int, len(a))
	for _, x := range a {
		m[x]++
	}
	for _, x := range b {
		if m[x] == 0 {
			return false
		}
		m[x]--
	}
	return true
}

func float64MultisetEqual(a, b []float64) bool {
	if len(a) != len(b) {
		return false
	}
	used := make([]bool, len(b))
	for _, x := range a {
		found := false
		for i, y := range b {
			if !used[i] && x == y {
				used[i] = true
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	return true
}

func boolMultisetEqual(a, b []bool) bool {
	if len(a) != len(b) {
		return false
	}
	m := make(map[bool]int, len(a))
	for _, x := range a {
		m[x]++
	}
	for _, x := range b {
		if m[x] == 0 {
			return false
		}
		m[x]--
	}
	return true
}

func ptrInt64Eq(a, b *int64) bool {
	if a == nil && b == nil {
		return true
	}
	return a != nil && b != nil && *a == *b
}

func ptrFloat64Eq(a, b *float64) bool {
	if a == nil && b == nil {
		return true
	}
	return a != nil && b != nil && *a == *b
}

func constraintsMultisetEqual(a, b []manifestConstraint) bool {
	if len(a) != len(b) {
		return false
	}
	used := make([]bool, len(b))
	for _, ca := range a {
		found := false
		for i, cb := range b {
			if used[i] {
				continue
			}
			if ca.Kind == cb.Kind && ca.Arg == cb.Arg && ca.IsFloat == cb.IsFloat &&
				ptrInt64Eq(ca.MinInt, cb.MinInt) && ptrInt64Eq(ca.MaxInt, cb.MaxInt) &&
				ptrFloat64Eq(ca.MinFlt, cb.MinFlt) && ptrFloat64Eq(ca.MaxFlt, cb.MaxFlt) {
				used[i] = true
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	return true
}
