package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

type paramBinding struct {
	name string
	obj  types.Object
	typ  types.Type
}

func flattenParams(fl *ast.FieldList, info *types.Info) []paramBinding {
	if fl == nil {
		return nil
	}
	var out []paramBinding
	for _, field := range fl.List {
		tv := info.Types[field.Type]
		if len(field.Names) == 0 {
			out = append(out, paramBinding{typ: tv.Type})
			continue
		}
		for _, id := range field.Names {
			out = append(out, paramBinding{name: id.Name, obj: info.Defs[id], typ: tv.Type})
		}
	}
	return out
}

func firstParamIdent(fl *ast.FieldList) *ast.Ident {
	if fl == nil || len(fl.List) == 0 || len(fl.List[0].Names) == 0 {
		return nil
	}
	return fl.List[0].Names[0]
}

func findFlowValueParam(goParams []paramBinding, manifestParams []string, argName string) types.Object {
	idx := -1
	for i, mp := range manifestParams {
		lhs, _, ok := strings.Cut(mp, ":")
		if ok && strings.TrimSpace(lhs) == argName {
			idx = i
			break
		}
	}
	if idx < 0 {
		return nil
	}
	offset := len(goParams) - len(manifestParams)
	if offset < 0 || offset+idx >= len(goParams) {
		return nil
	}
	return goParams[offset+idx].obj
}

func hasTopLevelWitnessAssert(body *ast.BlockStmt, info *types.Info, witness types.Object, method, rtImport string, boundParams []types.Object) bool {
	if body == nil || witness == nil {
		return false
	}
	protected := make([]types.Object, 0, 1+len(boundParams))
	protected = append(protected, witness)
	protected = append(protected, boundParams...)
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
			if id, ok := sel.X.(*ast.Ident); ok && info.Uses[id] == witness && sel.Sel.Name == method {
				matched := false
				if method == "AssertValid" {
					matched = len(call.Args) == 0
				} else if len(call.Args) == 1 && len(boundParams) > 0 {
					matched = matchesCanonicalTagKeyCall(call.Args[0], info, rtImport, boundParams)
				}
				if !matched {
					return false
				}
				return !stmtsMutateOrShadow(body.List[idx+1:], info, protected...)
			}
			// Allow preceding sibling witness AssertValid/AssertBound/AssertFresh statements in prologue.
			if (sel.Sel.Name == "AssertValid" || sel.Sel.Name == "AssertBound" || sel.Sel.Name == "AssertFresh") && !nodeReferencesObj(s, info, witness) {
				continue
			}
			return false
		default:
			return false
		}
	}
	return false
}

func matchesCanonicalTagKeyCall(arg ast.Expr, info *types.Info, rtImport string, boundParams []types.Object) bool {
	argCall, ok := unwrapParens(arg).(*ast.CallExpr)
	if !ok || argCall.Ellipsis.IsValid() || len(argCall.Args) != len(boundParams) {
		return false
	}
	argSel, ok := argCall.Fun.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fnObj, ok := info.Uses[argSel.Sel].(*types.Func)
	if !ok || fnObj.Pkg() == nil || fnObj.Pkg().Path() != rtImport || fnObj.Name() != "CanonicalTagKey" {
		return false
	}
	for i, bp := range boundParams {
		pid, ok := unwrapParens(argCall.Args[i]).(*ast.Ident)
		if !ok || info.Uses[pid] != bp {
			return false
		}
	}
	return true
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

func lhsRootIdent(e ast.Expr) *ast.Ident {
	for {
		switch x := unwrapParens(e).(type) {
		case *ast.Ident:
			return x
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		default:
			return nil
		}
	}
}

func nodeReferencesObj(root ast.Node, info *types.Info, targets ...types.Object) bool {
	found := false
	ast.Inspect(root, func(n ast.Node) bool {
		if found || n == nil {
			return false
		}
		if id, ok := n.(*ast.Ident); ok && matchesProtectedObj(id, info, targets...) {
			found = true
			return false
		}
		return true
	})
	return found
}

func stmtsMutateOrShadow(stmts []ast.Stmt, info *types.Info, targets ...types.Object) bool {
	unsafe := false
	for _, st := range stmts {
		if unsafe {
			return true
		}
		ast.Inspect(st, func(n ast.Node) bool {
			if unsafe || n == nil {
				return false
			}
			switch x := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range x.Lhs {
					if id := lhsRootIdent(lhs); id != nil && matchesProtectedObj(id, info, targets...) {
						unsafe = true
						return false
					}
				}
			case *ast.IncDecStmt:
				if id := lhsRootIdent(x.X); id != nil && matchesProtectedObj(id, info, targets...) {
					unsafe = true
					return false
				}
			case *ast.RangeStmt:
				if id := lhsRootIdent(x.Key); id != nil && matchesProtectedObj(id, info, targets...) {
					unsafe = true
					return false
				}
				if id := lhsRootIdent(x.Value); id != nil && matchesProtectedObj(id, info, targets...) {
					unsafe = true
					return false
				}
			case *ast.ValueSpec:
				for _, id := range x.Names {
					if matchesProtectedObj(id, info, targets...) {
						unsafe = true
						return false
					}
				}
			case *ast.TypeSpec:
				if matchesProtectedObj(x.Name, info, targets...) {
					unsafe = true
					return false
				}
			case *ast.UnaryExpr:
				if x.Op == token.AND {
					if id := lhsRootIdent(x.X); id != nil && matchesProtectedObj(id, info, targets...) {
						unsafe = true
						return false
					}
				}
			}
			return true
		})
	}
	return unsafe
}

func findParamOfType(params []paramBinding, pkgPath, name string) types.Object {
	for _, p := range params {
		if isNamedType(p.typ, pkgPath, name) {
			return p.obj
		}
	}
	return nil
}

func callsMethodOnObj(body *ast.BlockStmt, info *types.Info, target types.Object, method string) bool {
	if body == nil || target == nil {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if found {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		sel, ok := call.Fun.(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != method {
			return true
		}
		if id, ok := sel.X.(*ast.Ident); ok && info.Uses[id] == target {
			found = true
			return false
		}
		return true
	})
	return found
}

func countUnexportedFields(st *ast.StructType) int {
	if st == nil || st.Fields == nil {
		return 0
	}
	count := 0
	for _, f := range st.Fields.List {
		for _, id := range f.Names {
			if !id.IsExported() {
				count++
			}
		}
	}
	return count
}

func hasLeadingMintTokenGuard(body *ast.BlockStmt, info *types.Info, tokObj types.Object) bool {
	if body == nil || tokObj == nil || len(body.List) < 2 {
		return false
	}
	ifSt, ok := body.List[0].(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || ifSt.Body == nil || len(ifSt.Body.List) != 1 {
		return false
	}
	un, ok := unwrapParens(ifSt.Cond).(*ast.UnaryExpr)
	if !ok || un.Op != token.NOT {
		return false
	}
	call, ok := unwrapParens(un.X).(*ast.CallExpr)
	if !ok || len(call.Args) != 0 {
		return false
	}
	sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Valid" {
		return false
	}
	id, ok := unwrapParens(sel.X).(*ast.Ident)
	if !ok || info.Uses[id] != tokObj {
		return false
	}
	return blockCallsBuiltinPanicUnconditionally(ifSt.Body, info)
}

func matchesProtectedObj(id *ast.Ident, info *types.Info, targets ...types.Object) bool {
	if id == nil || id.Name == "_" {
		return false
	}
	for _, t := range targets {
		if t == nil {
			continue
		}
		if info.Uses[id] == t || info.Defs[id] == t || id.Name == t.Name() {
			return true
		}
	}
	return false
}

func stmtMutatesOrShadows(st ast.Stmt, info *types.Info, targets ...types.Object) bool {
	unsafe := false
	switch s := st.(type) {
	case *ast.AssignStmt:
		for _, lhs := range s.Lhs {
			id, ok := lhs.(*ast.Ident)
			if !ok {
				return true
			}
			if matchesProtectedObj(id, info, targets...) {
				return true
			}
		}
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok {
			return true
		}
		for _, sp := range gd.Specs {
			switch x := sp.(type) {
			case *ast.ValueSpec:
				for _, id := range x.Names {
					if matchesProtectedObj(id, info, targets...) {
						return true
					}
				}
			case *ast.TypeSpec:
				if matchesProtectedObj(x.Name, info, targets...) {
					return true
				}
			}
		}
	default:
		return true
	}
	ast.Inspect(st, func(n ast.Node) bool {
		if unsafe {
			return false
		}
		un, ok := n.(*ast.UnaryExpr)
		if ok && un.Op == token.AND {
			if id := lhsRootIdent(un.X); id != nil && matchesProtectedObj(id, info, targets...) {
				unsafe = true
				return false
			}
		}
		return true
	})
	return unsafe
}

func returnsEmptyTagLiteral(body *ast.BlockStmt, tagBase string) bool {
	if body == nil || len(body.List) != 1 {
		return false
	}
	ret, ok := body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	cl, ok := ret.Results[0].(*ast.CompositeLit)
	if !ok || len(cl.Elts) != 0 {
		return false
	}
	id, ok := cl.Type.(*ast.Ident)
	return ok && id.Name == "Tag_"+tagBase
}

func checkNoExportedFields(v *verifier, label string, st *ast.StructType, pos token.Pos) {
	if st.Fields == nil {
		return
	}
	for _, f := range st.Fields.List {
		if len(f.Names) == 0 {
			v.addFail("EXPORTED_SEALED_FIELD", v.locOf(f.Pos()), "%s must not embed fields", label)
			continue
		}
		for _, id := range f.Names {
			if id.IsExported() {
				v.addFail("EXPORTED_SEALED_FIELD", v.locOf(id.Pos()), "%s must not expose exported field %q", label, id.Name)
			}
		}
	}
	_ = pos
}

func receiverTypeName(recv *ast.FieldList) string {
	if recv == nil || len(recv.List) == 0 {
		return ""
	}
	t := recv.List[0].Type
	if star, ok := t.(*ast.StarExpr); ok {
		t = star.X
	}
	if id, ok := t.(*ast.Ident); ok {
		return id.Name
	}
	return ""
}

func isNamedType(t types.Type, pkgPath, name string) bool {
	if t == nil {
		return false
	}
	nm, ok := types.Unalias(t).(*types.Named)
	if !ok || nm.Obj() == nil || nm.Obj().Pkg() == nil {
		return false
	}
	return nm.Obj().Pkg().Path() == pkgPath && nm.Obj().Name() == name
}

func isNamedOrPtrType(t types.Type, pkgPath, name string) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if ptr, ok := t.(*types.Pointer); ok {
		t = ptr.Elem()
	}
	return isNamedType(t, pkgPath, name)
}

func isNamedPrefix(t types.Type, pkgPath, prefix string) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if ptr, ok := t.(*types.Pointer); ok {
		t = types.Unalias(ptr.Elem())
	}
	nm, ok := t.(*types.Named)
	if !ok || nm.Obj() == nil || nm.Obj().Pkg() == nil {
		return false
	}
	return nm.Obj().Pkg().Path() == pkgPath && strings.HasPrefix(nm.Obj().Name(), prefix)
}

func typeContainsNamedPrefixOrAny(t types.Type, pkgPath, prefix string, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.(type) {
	case *types.Named:
		if u.Obj() != nil && u.Obj().Pkg() != nil && u.Obj().Pkg().Path() == pkgPath && strings.HasPrefix(u.Obj().Name(), prefix) {
			return true
		}
		if ta := u.TypeArgs(); ta != nil {
			for i := 0; i < ta.Len(); i++ {
				if typeContainsNamedPrefixOrAny(ta.At(i), pkgPath, prefix, seen) {
					return true
				}
			}
		}
		if u.Obj() != nil && u.Obj().Pkg() != nil && u.Obj().Pkg().Path() == pkgPath {
			return typeContainsNamedPrefixOrAny(u.Underlying(), pkgPath, prefix, seen)
		}
		return false
	case *types.Pointer:
		return typeContainsNamedPrefixOrAny(u.Elem(), pkgPath, prefix, seen)
	case *types.Slice:
		return typeContainsNamedPrefixOrAny(u.Elem(), pkgPath, prefix, seen)
	case *types.Array:
		return typeContainsNamedPrefixOrAny(u.Elem(), pkgPath, prefix, seen)
	case *types.Map:
		return typeContainsNamedPrefixOrAny(u.Key(), pkgPath, prefix, seen) || typeContainsNamedPrefixOrAny(u.Elem(), pkgPath, prefix, seen)
	case *types.Chan:
		return typeContainsNamedPrefixOrAny(u.Elem(), pkgPath, prefix, seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if typeContainsNamedPrefixOrAny(u.Field(i).Type(), pkgPath, prefix, seen) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if typeContainsNamedPrefixOrAny(u.At(i).Type(), pkgPath, prefix, seen) {
				return true
			}
		}
		return false
	case *types.Signature:
		return typeContainsNamedPrefixOrAny(u.Params(), pkgPath, prefix, seen) || typeContainsNamedPrefixOrAny(u.Results(), pkgPath, prefix, seen)
	case *types.Interface:
		return true
	case *types.TypeParam:
		return true
	}
	return false
}

func sigReturnsNamedPrefix(sig *types.Signature, pkgPath, prefix string) bool {
	for i := 0; i < sig.Results().Len(); i++ {
		if typeContainsNamedPrefixOrAny(sig.Results().At(i).Type(), pkgPath, prefix, make(map[types.Type]bool)) {
			return true
		}
	}
	return false
}

func sigParamsCanLeakTag(sig *types.Signature, pkgPath, prefix string) bool {
	for i := 0; i < sig.Params().Len(); i++ {
		pt := sig.Params().At(i).Type()
		if _, isDirectTag := exactTagBase(pt, pkgPath); isDirectTag {
			continue
		}
		if typeContainsNamedPrefixOrAny(pt, pkgPath, prefix, make(map[types.Type]bool)) {
			return true
		}
	}
	return false
}

func blockCallsBuiltinPanicUnconditionally(blk *ast.BlockStmt, info *types.Info) bool {
	if blk == nil || len(blk.List) != 1 {
		return false
	}
	es, ok := blk.List[0].(*ast.ExprStmt)
	if !ok {
		return false
	}
	pc, ok := unwrapParens(es.X).(*ast.CallExpr)
	if !ok {
		return false
	}
	pid, ok := unwrapParens(pc.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	b, ok := info.Uses[pid].(*types.Builtin)
	return ok && b.Name() == "panic"
}

func collectOrTerms(e ast.Expr) []ast.Expr {
	e = unwrapParens(e)
	if be, ok := e.(*ast.BinaryExpr); ok && be.Op == token.LOR {
		return append(collectOrTerms(be.X), collectOrTerms(be.Y)...)
	}
	return []ast.Expr{e}
}

func isNegatedRecvField(e ast.Expr, info *types.Info, recvObj types.Object, field string) bool {
	un, ok := unwrapParens(e).(*ast.UnaryExpr)
	if !ok || un.Op != token.NOT {
		return false
	}
	sel, ok := unwrapParens(un.X).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != field {
		return false
	}
	xid, ok := unwrapParens(sel.X).(*ast.Ident)
	return ok && info.Uses[xid] == recvObj
}

func isRecvFieldNeqParam(e ast.Expr, info *types.Info, recvObj types.Object, field string, paramObj types.Object) bool {
	be, ok := unwrapParens(e).(*ast.BinaryExpr)
	if !ok || be.Op != token.NEQ {
		return false
	}
	matchPair := func(a, b ast.Expr) bool {
		sel, ok := unwrapParens(a).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != field {
			return false
		}
		xid, ok := unwrapParens(sel.X).(*ast.Ident)
		pid, pok := unwrapParens(b).(*ast.Ident)
		return ok && pok && info.Uses[xid] == recvObj && info.Uses[pid] == paramObj
	}
	return matchPair(be.X, be.Y) || matchPair(be.Y, be.X)
}

func isValidTagAssertValid(d *ast.FuncDecl, info *types.Info) bool {
	if d == nil || d.Recv == nil || len(d.Recv.List) != 1 || len(d.Recv.List[0].Names) != 1 || d.Body == nil || len(d.Body.List) != 1 {
		return false
	}
	if _, isValRecv := d.Recv.List[0].Type.(*ast.Ident); !isValRecv {
		return false
	}
	recvObj := info.Defs[d.Recv.List[0].Names[0]]
	if recvObj == nil || (d.Type.Params != nil && d.Type.Params.NumFields() != 0) || (d.Type.Results != nil && d.Type.Results.NumFields() != 0) {
		return false
	}
	ifSt, ok := d.Body.List[0].(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || !blockCallsBuiltinPanicUnconditionally(ifSt.Body, info) {
		return false
	}
	terms := collectOrTerms(ifSt.Cond)
	return len(terms) == 1 && isNegatedRecvField(terms[0], info, recvObj, "ok")
}

func isValidTagAssertBound(d *ast.FuncDecl, info *types.Info) bool {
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
	if b, ok := types.Unalias(paramObj.Type()).(*types.Basic); !ok || b.Kind() != types.String {
		return false
	}
	ifSt, ok := d.Body.List[0].(*ast.IfStmt)
	if !ok || ifSt.Init != nil || ifSt.Else != nil || !blockCallsBuiltinPanicUnconditionally(ifSt.Body, info) {
		return false
	}
	terms := collectOrTerms(ifSt.Cond)
	if len(terms) != 3 {
		return false
	}
	hasOk := false
	hasBound := false
	hasBoundFlag := false
	for _, term := range terms {
		switch {
		case !hasOk && isNegatedRecvField(term, info, recvObj, "ok"):
			hasOk = true
		case !hasBoundFlag && isNegatedRecvField(term, info, recvObj, "hasBound"):
			hasBoundFlag = true
		case !hasBound && isRecvFieldNeqParam(term, info, recvObj, "bound", paramObj):
			hasBound = true
		default:
			return false
		}
	}
	return hasOk && hasBoundFlag && hasBound
}

func stringLit(e ast.Expr) (string, bool) {
	bl, ok := unwrapParens(e).(*ast.BasicLit)
	if !ok || bl.Kind != token.STRING {
		return "", false
	}
	s, err := strconv.Unquote(bl.Value)
	if err != nil {
		return "", false
	}
	return s, true
}

func stringSliceLit(e ast.Expr) ([]string, bool) {
	cl, ok := unwrapParens(e).(*ast.CompositeLit)
	if !ok {
		return nil, false
	}
	at, ok := unwrapParens(cl.Type).(*ast.ArrayType)
	if !ok || at.Len != nil {
		return nil, false
	}
	id, ok := unwrapParens(at.Elt).(*ast.Ident)
	if !ok || id.Name != "string" {
		return nil, false
	}
	out := make([]string, 0, len(cl.Elts))
	for _, elt := range cl.Elts {
		s, ok := stringLit(elt)
		if !ok {
			return nil, false
		}
		out = append(out, s)
	}
	return out, true
}

// collectStringSliceVars collects local variables defined once via `v := []string{"..."}`
// whose identifier appears nowhere else except as the allow-list argument of direct calls to
// rt.KeyAllowed, rt.Tx.StageSetDynamic, or rt.Tx.StageDeleteDynamic. Any reassignment,
// index store, copy/append/clear call, address-taking, slicing, or aliasing invalidates it.
func collectStringSliceVars(body *ast.BlockStmt, info *types.Info, rtImport string) map[*types.Var][]string {
	candidates := make(map[*types.Var][]string)
	allowedIdents := make(map[*ast.Ident]bool)
	invalid := make(map[*types.Var]bool)

	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			if x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
				if id, ok := unwrapParens(x.Lhs[0]).(*ast.Ident); ok {
					if vr, ok := info.Defs[id].(*types.Var); ok {
						if vals, ok := stringSliceLit(x.Rhs[0]); ok {
							if _, dup := candidates[vr]; dup {
								invalid[vr] = true
							} else {
								candidates[vr] = vals
								allowedIdents[id] = true
							}
						} else {
							invalid[vr] = true
						}
					}
				}
			}
		case *ast.CallExpr:
			sel := unwrapCallFunSelector(x.Fun)
			if sel == nil {
				return true
			}
			fn, ok := info.Uses[sel.Sel].(*types.Func)
			if !ok || fn.Pkg() == nil || fn.Pkg().Path() != rtImport {
				return true
			}
			recv := fn.Type().(*types.Signature).Recv()
			if recv == nil && fn.Name() == "KeyAllowed" && len(x.Args) == 2 && !x.Ellipsis.IsValid() {
				if id, ok := unwrapParens(x.Args[0]).(*ast.Ident); ok {
					allowedIdents[id] = true
				}
			} else if recv != nil && isNamedOrPtrType(recv.Type(), rtImport, "Tx") &&
				(fn.Name() == "StageSetDynamic" || fn.Name() == "StageDeleteDynamic") && len(x.Args) >= 3 {
				if id, ok := unwrapParens(x.Args[2]).(*ast.Ident); ok {
					allowedIdents[id] = true
				}
			}
		}
		return true
	})

	ast.Inspect(body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok || allowedIdents[id] {
			return true
		}
		if vr, ok := info.ObjectOf(id).(*types.Var); ok {
			if _, isCand := candidates[vr]; isCand {
				invalid[vr] = true
			}
		}
		return true
	})

	out := make(map[*types.Var][]string, len(candidates))
	for vr, vals := range candidates {
		if !invalid[vr] {
			out[vr] = vals
		}
	}
	return out
}

func blockReturnsOrPanics(blk *ast.BlockStmt, info *types.Info) bool {
	if blk == nil || len(blk.List) != 1 {
		return false
	}
	if _, ok := blk.List[0].(*ast.ReturnStmt); ok {
		return true
	}
	return blockCallsBuiltinPanicUnconditionally(blk, info)
}

func findValidViewKeyGuard(d *ast.FuncDecl, info *types.Info, rtImport string, allowVars map[*types.Var][]string) (*types.Var, bool) {
	if d == nil || d.Body == nil || d.Type.Params == nil {
		return nil, false
	}
	hasGoto := false
	ast.Inspect(d.Body, func(n ast.Node) bool {
		if br, ok := n.(*ast.BranchStmt); ok && br.Tok == token.GOTO {
			hasGoto = true
			return false
		}
		return true
	})
	if hasGoto {
		return nil, false
	}
	params := flattenParams(d.Type.Params, info)
	if len(params) < 2 {
		return nil, false
	}
	keysVar, ok := params[len(params)-1].obj.(*types.Var)
	if !ok || keysVar == nil {
		return nil, false
	}
	viewIdx := -1
	var viewKeysArgIdent *ast.Ident
	for i, st := range d.Body.List {
		ast.Inspect(st, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			sel := unwrapCallFunSelector(call.Fun)
			if sel == nil {
				return true
			}
			fn, ok := info.Uses[sel.Sel].(*types.Func)
			if !ok || fn.Pkg() == nil || fn.Pkg().Path() != rtImport || fn.Name() != "ViewKeys" {
				return true
			}
			recv := fn.Type().(*types.Signature).Recv()
			if recv == nil || !isNamedOrPtrType(recv.Type(), rtImport, "Tx") {
				return true
			}
			if viewIdx == -1 && len(call.Args) == 4 && call.Ellipsis.IsValid() {
				if id, ok := unwrapParens(call.Args[3]).(*ast.Ident); ok && info.Uses[id] == keysVar {
					viewIdx = i
					viewKeysArgIdent = id
				}
			}
			return true
		})
	}
	if viewIdx <= 0 || viewKeysArgIdent == nil {
		return nil, false
	}
	var matchedAllow *types.Var
	var rangeKeysIdent *ast.Ident
	for i := 0; i < viewIdx; i++ {
		rs, ok := d.Body.List[i].(*ast.RangeStmt)
		if !ok || rs.Body == nil || len(rs.Body.List) < 1 {
			continue
		}
		xid, ok := unwrapParens(rs.X).(*ast.Ident)
		if !ok || info.Uses[xid] != keysVar {
			continue
		}
		vid, ok := unwrapParens(rs.Value).(*ast.Ident)
		if !ok || vid.Name == "_" {
			continue
		}
		elemObj := info.ObjectOf(vid)
		if elemObj == nil {
			continue
		}
		ifSt, ok := rs.Body.List[0].(*ast.IfStmt)
		if !ok || ifSt.Init != nil || ifSt.Else != nil || !blockReturnsOrPanics(ifSt.Body, info) {
			continue
		}
		un, ok := unwrapParens(ifSt.Cond).(*ast.UnaryExpr)
		if !ok || un.Op != token.NOT {
			continue
		}
		call, ok := unwrapParens(un.X).(*ast.CallExpr)
		if !ok || len(call.Args) != 2 || call.Ellipsis.IsValid() {
			continue
		}
		sel := unwrapCallFunSelector(call.Fun)
		if sel == nil {
			continue
		}
		fn, ok := info.Uses[sel.Sel].(*types.Func)
		if !ok || fn.Pkg() == nil || fn.Pkg().Path() != rtImport || fn.Name() != "KeyAllowed" {
			continue
		}
		if sig, ok := fn.Type().(*types.Signature); !ok || sig.Recv() != nil {
			continue
		}
		aid, ok1 := unwrapParens(call.Args[0]).(*ast.Ident)
		kid, ok2 := unwrapParens(call.Args[1]).(*ast.Ident)
		if !ok1 || !ok2 || info.Uses[kid] != elemObj {
			continue
		}
		avr, ok := info.Uses[aid].(*types.Var)
		if !ok {
			continue
		}
		if _, exists := allowVars[avr]; !exists {
			continue
		}
		matchedAllow = avr
		rangeKeysIdent = xid
		break
	}
	if matchedAllow == nil {
		return nil, false
	}
	// Ensure keysVar is never mutated, reassigned, or aliased anywhere in the method body.
	keysSafe := true
	ast.Inspect(d.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok || id == rangeKeysIdent || id == viewKeysArgIdent {
			return true
		}
		if info.ObjectOf(id) == keysVar {
			keysSafe = false
			return false
		}
		return true
	})
	if !keysSafe {
		return nil, false
	}
	return matchedAllow, true
}

func capAllows(grants []string, schema, key string) bool {
	for _, g := range grants {
		if g == schema {
			return true
		}
		if key != "" {
			full := schema + "." + key
			if g == full || (strings.HasPrefix(g, schema+".") && strings.HasPrefix(full, g+".")) {
				return true
			}
		}
	}
	return false
}

func capsSubset(child, parent []string) bool {
	for _, c := range child {
		schema, key, hasDot := strings.Cut(c, ".")
		if !hasDot {
			if !capAllows(parent, schema, "") {
				return false
			}
		} else if !capAllows(parent, schema, key) {
			return false
		}
	}
	return true
}
