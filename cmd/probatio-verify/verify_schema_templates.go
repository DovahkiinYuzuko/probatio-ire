package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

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
