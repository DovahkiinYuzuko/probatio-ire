package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
)

func typeContainsNamedKinds(t types.Type, sealedImport, capsImport string, includeProbatio, includeTag, includeCap bool, seen map[types.Type]bool) bool {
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
		if obj := u.Obj(); obj != nil && obj.Pkg() != nil {
			pp := obj.Pkg().Path()
			nm := obj.Name()
			if pp == sealedImport {
				if includeProbatio && strings.HasPrefix(nm, "Probatio_") {
					return true
				}
				if includeTag && strings.HasPrefix(nm, "Tag_") {
					return true
				}
			}
			if pp == capsImport && includeCap && strings.HasPrefix(nm, "Cap_") {
				return true
			}
		}
		if ta := u.TypeArgs(); ta != nil {
			for i := 0; i < ta.Len(); i++ {
				if typeContainsNamedKinds(ta.At(i), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen) {
					return true
				}
			}
		}
		if obj := u.Obj(); obj != nil && obj.Pkg() != nil {
			pp := obj.Pkg().Path()
			if pp == sealedImport || pp == capsImport {
				return typeContainsNamedKinds(u.Underlying(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen)
			}
		}
		return false
	case *types.Pointer:
		return typeContainsNamedKinds(u.Elem(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen)
	case *types.Slice:
		return typeContainsNamedKinds(u.Elem(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen)
	case *types.Array:
		return typeContainsNamedKinds(u.Elem(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen)
	case *types.Map:
		return typeContainsNamedKinds(u.Key(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen) ||
			typeContainsNamedKinds(u.Elem(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen)
	case *types.Chan:
		return typeContainsNamedKinds(u.Elem(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if typeContainsNamedKinds(u.Field(i).Type(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if typeContainsNamedKinds(u.At(i).Type(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen) {
				return true
			}
		}
		return false
	case *types.Signature:
		return typeContainsNamedKinds(u.Params(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen) ||
			typeContainsNamedKinds(u.Results(), sealedImport, capsImport, includeProbatio, includeTag, includeCap, seen)
	}
	return false
}

// typeContainsSealedOrCap reports whether t recursively contains sealed.Probatio_*,
// sealed.Tag_*, or caps.Cap_*.
func typeContainsSealedOrCap(t types.Type, sealedImport, capsImport string) bool {
	return typeContainsNamedKinds(t, sealedImport, capsImport, true, true, true, make(map[types.Type]bool))
}

// typeContainsTagOrCap reports whether t recursively contains sealed.Tag_* or caps.Cap_*.
func typeContainsTagOrCap(t types.Type, sealedImport, capsImport string) bool {
	return typeContainsNamedKinds(t, sealedImport, capsImport, false, true, true, make(map[types.Type]bool))
}

// isExactTagMapType reports whether t is an unnamed map[string]sealed.Tag_*.
func isExactTagMapType(t types.Type, sealedImport string) bool {
	if t == nil {
		return false
	}
	mt, ok := types.Unalias(t).(*types.Map)
	if !ok {
		return false
	}
	kb, ok := types.Unalias(mt.Key()).(*types.Basic)
	if !ok || kb.Kind() != types.String {
		return false
	}
	_, isTag := exactTagBase(mt.Elem(), sealedImport)
	return isTag
}

func isDirectRTFuncCall(ce *ast.CallExpr, info *types.Info, rtImport, name string) bool {
	if ce == nil || ce.Ellipsis.IsValid() {
		return false
	}
	fun := unwrapParens(ce.Fun)
	switch f := fun.(type) {
	case *ast.IndexExpr:
		fun = unwrapParens(f.X)
	case *ast.IndexListExpr:
		fun = unwrapParens(f.X)
	}
	sel, ok := fun.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fnObj, ok := info.Uses[sel.Sel].(*types.Func)
	if !ok || fnObj.Pkg() == nil || fnObj.Pkg().Path() != rtImport || fnObj.Name() != name {
		return false
	}
	sig, ok := fnObj.Type().(*types.Signature)
	return ok && sig.Recv() == nil
}

func isBuiltinCallNamed(ce *ast.CallExpr, info *types.Info, name string) bool {
	if ce == nil {
		return false
	}
	id, ok := unwrapParens(ce.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	b, ok := info.Uses[id].(*types.Builtin)
	return ok && b.Name() == name
}

func isAllowedTagMapMake(rhs ast.Expr, lhsIdent *ast.Ident, lhsObj types.Object, info *types.Info, sealedImport string) *ast.CallExpr {
	if lhsIdent == nil || lhsObj == nil || !strings.HasPrefix(lhsIdent.Name, "_wtags_") {
		return nil
	}
	if !isExactTagMapType(lhsObj.Type(), sealedImport) {
		return nil
	}
	ce, ok := unwrapParens(rhs).(*ast.CallExpr)
	if !ok || !isBuiltinCallNamed(ce, info, "make") || len(ce.Args) != 1 || ce.Ellipsis.IsValid() {
		return nil
	}
	tv, ok := info.Types[ce]
	if !ok || !isExactTagMapType(tv.Type, sealedImport) {
		return nil
	}
	return ce
}

type mainAllowedInstantiations struct {
	varSpecs  map[*ast.ValueSpec]bool
	makeCalls map[*ast.CallExpr]bool
	mapLits   map[*ast.CompositeLit]bool
}

func collectAllowedMainInstantiations(root ast.Node, info *types.Info, doc *manifestDoc, rtImport, sealedImport, capsImport string) mainAllowedInstantiations {
	out := mainAllowedInstantiations{
		varSpecs:  make(map[*ast.ValueSpec]bool),
		makeCalls: make(map[*ast.CallExpr]bool),
		mapLits:   make(map[*ast.CompositeLit]bool),
	}
	if root == nil {
		return out
	}
	typesByName := make(map[string]manifestType, len(doc.Types))
	for _, t := range doc.Types {
		typesByName[t.Name] = t
	}

	checkStmtList := func(stmts []ast.Stmt) {
		for i, st := range stmts {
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
			name := vs.Names[0]
			obj := info.Defs[name]
			if obj == nil {
				continue
			}
			if strings.HasPrefix(name.Name, "_wtag_") {
				if _, isTag := exactTagBase(obj.Type(), sealedImport); isTag {
					out.varSpecs[vs] = true
				}
				continue
			}
			if strings.HasPrefix(name.Name, "_wtags_") {
				if isExactTagMapType(obj.Type(), sealedImport) {
					out.varSpecs[vs] = true
				}
				continue
			}
			if i+1 >= len(stmts) || typeContainsTagOrCap(obj.Type(), sealedImport, capsImport) {
				continue
			}
			next := stmts[i+1]
			switch {
			case strings.HasPrefix(name.Name, "_wt_mr_") || strings.HasPrefix(name.Name, "_wt_match_"):
				if sw, ok := next.(*ast.SwitchStmt); ok && switchDefinitelyAssigns(sw, info, obj, typesByName, rtImport, sealedImport) {
					out.varSpecs[vs] = true
				}
			case strings.HasPrefix(name.Name, "_wt_eres_"):
				if isNamedType(obj.Type(), rtImport, "Result") {
					if ifSt, ok := next.(*ast.IfStmt); ok && ifElseDefinitelyAssigns(ifSt, info, obj, typesByName, rtImport, sealedImport) {
						out.varSpecs[vs] = true
					}
				}
			case strings.HasPrefix(name.Name, "_wt_ores_"):
				if isNamedType(obj.Type(), rtImport, "Option") {
					if ifSt, ok := next.(*ast.IfStmt); ok && isValidOptionSomeInitIf(ifSt, info, obj, rtImport) {
						out.varSpecs[vs] = true
					}
				}
			}
		}
	}

	ast.Inspect(root, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.BlockStmt:
			checkStmtList(x.List)
		case *ast.CaseClause:
			checkStmtList(x.Body)
		case *ast.CommClause:
			checkStmtList(x.Body)
		case *ast.AssignStmt:
			if (x.Tok == token.DEFINE || x.Tok == token.ASSIGN) && len(x.Lhs) == len(x.Rhs) {
				for i, lhs := range x.Lhs {
					lid, ok := lhs.(*ast.Ident)
					if !ok {
						continue
					}
					obj := info.Defs[lid]
					if obj == nil {
						obj = info.Uses[lid]
					}
					if mc := isAllowedTagMapMake(x.Rhs[i], lid, obj, info, sealedImport); mc != nil {
						out.makeCalls[mc] = true
					}
				}
			}
		case *ast.ValueSpec:
			if len(x.Values) == 0 && len(x.Names) == 1 {
				name := x.Names[0]
				if obj := info.Defs[name]; obj != nil {
					if strings.HasPrefix(name.Name, "_wtag_") {
						if _, isTag := exactTagBase(obj.Type(), sealedImport); isTag {
							out.varSpecs[x] = true
						}
					} else if strings.HasPrefix(name.Name, "_wtags_") && isExactTagMapType(obj.Type(), sealedImport) {
						out.varSpecs[x] = true
					}
				}
			} else if len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					if obj := info.Defs[name]; obj != nil {
						if mc := isAllowedTagMapMake(x.Values[i], name, obj, info, sealedImport); mc != nil {
							out.makeCalls[mc] = true
						}
					}
				}
			}
		case *ast.CallExpr:
			if isDirectRTFuncCall(x, info, rtImport, "NewMap") && len(x.Args) == 1 {
				if cl, ok := unwrapParens(x.Args[0]).(*ast.CompositeLit); ok {
					if tv, ok := info.Types[cl]; ok {
						if mt, ok := types.Unalias(tv.Type).(*types.Map); ok {
							if kb, ok := types.Unalias(mt.Key()).(*types.Basic); ok && kb.Kind() == types.String && !typeContainsTagOrCap(mt.Elem(), sealedImport, capsImport) {
								allKeyed := true
								for _, elt := range cl.Elts {
									if _, isKV := elt.(*ast.KeyValueExpr); !isKV {
										allKeyed = false
										break
									}
								}
								if allKeyed {
									out.mapLits[cl] = true
								}
							}
						}
					}
				}
			}
		}
		return true
	})
	return out
}

func isValidOptionSomeInitIf(ifSt *ast.IfStmt, info *types.Info, tmpObj types.Object, rtImport string) bool {
	if ifSt == nil || ifSt.Init != nil || ifSt.Else != nil || ifSt.Body == nil || len(ifSt.Body.List) != 1 {
		return false
	}
	if nodeReferencesObj(ifSt.Cond, info, tmpObj) {
		return false
	}
	as, ok := ifSt.Body.List[0].(*ast.AssignStmt)
	if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return false
	}
	lid, ok := as.Lhs[0].(*ast.Ident)
	if !ok || info.Uses[lid] != tmpObj {
		return false
	}
	call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr)
	if !ok || !isDirectRTFuncCall(call, info, rtImport, "Some") || len(call.Args) != 1 {
		return false
	}
	return !nodeReferencesObj(call, info, tmpObj)
}

func ifElseDefinitelyAssigns(ifSt *ast.IfStmt, info *types.Info, tmpObj types.Object, typesByName map[string]manifestType, rtImport, sealedImport string) bool {
	if ifSt == nil || ifSt.Init != nil || ifSt.Body == nil || ifSt.Else == nil {
		return false
	}
	if nodeReferencesObj(ifSt.Cond, info, tmpObj) {
		return false
	}
	if !stmtsDefinitelyAssigns(ifSt.Body.List, info, tmpObj, typesByName, rtImport, sealedImport) {
		return false
	}
	switch el := ifSt.Else.(type) {
	case *ast.BlockStmt:
		return stmtsDefinitelyAssigns(el.List, info, tmpObj, typesByName, rtImport, sealedImport)
	case *ast.IfStmt:
		return ifElseDefinitelyAssigns(el, info, tmpObj, typesByName, rtImport, sealedImport)
	default:
		return false
	}
}

func switchDefinitelyAssigns(sw *ast.SwitchStmt, info *types.Info, tmpObj types.Object, typesByName map[string]manifestType, rtImport, sealedImport string) bool {
	if sw == nil || sw.Init != nil || sw.Tag != nil || sw.Body == nil || len(sw.Body.List) == 0 {
		return false
	}
	if !isExhaustiveTaglessSwitch(sw, info, typesByName, rtImport, sealedImport) {
		return false
	}
	for _, item := range sw.Body.List {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			return false
		}
		for _, ce := range cc.List {
			if nodeReferencesObj(ce, info, tmpObj) {
				return false
			}
		}
		if !stmtsDefinitelyAssigns(cc.Body, info, tmpObj, typesByName, rtImport, sealedImport) {
			return false
		}
	}
	return true
}

func stmtMayExitEnclosingBlock(st ast.Stmt, inInnerLoopOrSwitch bool) bool {
	exits := false
	ast.Inspect(st, func(n ast.Node) bool {
		if exits || n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
			if x != st {
				if stmtMayExitEnclosingBlock(x.(ast.Stmt), true) {
					exits = true
				}
				return false
			}
		case *ast.BranchStmt:
			switch x.Tok {
			case token.GOTO, token.FALLTHROUGH, token.CONTINUE:
				if x.Tok != token.CONTINUE || !inInnerLoopOrSwitch || x.Label != nil {
					exits = true
					return false
				}
			case token.BREAK:
				if !inInnerLoopOrSwitch || x.Label != nil {
					exits = true
					return false
				}
			}
		}
		return true
	})
	return exits
}

func stmtsDefinitelyAssigns(stmts []ast.Stmt, info *types.Info, tmpObj types.Object, typesByName map[string]manifestType, rtImport, sealedImport string) bool {
	for _, st := range stmts {
		switch s := st.(type) {
		case *ast.AssignStmt:
			if s.Tok == token.ASSIGN {
				assigned := false
				for i, lhs := range s.Lhs {
					if lid, ok := lhs.(*ast.Ident); ok && info.Uses[lid] == tmpObj {
						assigned = true
						if i < len(s.Rhs) && nodeReferencesObj(s.Rhs[i], info, tmpObj) {
							return false
						}
					} else if nodeReferencesObj(lhs, info, tmpObj) {
						return false
					}
				}
				for _, rhs := range s.Rhs {
					if nodeReferencesObj(rhs, info, tmpObj) {
						return false
					}
				}
				if assigned {
					return true
				}
				continue
			}
			if nodeReferencesObj(s, info, tmpObj) {
				return false
			}
		case *ast.ReturnStmt:
			return !nodeReferencesObj(s, info, tmpObj)
		case *ast.ExprStmt:
			if nodeReferencesObj(s, info, tmpObj) {
				return false
			}
			if ce, ok := unwrapParens(s.X).(*ast.CallExpr); ok && isBuiltinCallNamed(ce, info, "panic") {
				return true
			}
		case *ast.BlockStmt:
			if stmtMayExitEnclosingBlock(s, false) {
				return false
			}
			if stmtsDefinitelyAssigns(s.List, info, tmpObj, typesByName, rtImport, sealedImport) {
				return true
			}
			if nodeReferencesObj(s, info, tmpObj) {
				return false
			}
		case *ast.IfStmt:
			if s.Else != nil && ifElseDefinitelyAssigns(s, info, tmpObj, typesByName, rtImport, sealedImport) {
				return true
			}
			if stmtMayExitEnclosingBlock(s, false) || nodeReferencesObj(s, info, tmpObj) {
				return false
			}
		case *ast.SwitchStmt:
			if switchDefinitelyAssigns(s, info, tmpObj, typesByName, rtImport, sealedImport) {
				return true
			}
			if stmtMayExitEnclosingBlock(s, true) || nodeReferencesObj(s, info, tmpObj) {
				return false
			}
		case *ast.BranchStmt:
			return false
		default:
			if stmtMayExitEnclosingBlock(st, false) || nodeReferencesObj(st, info, tmpObj) {
				return false
			}
		}
	}
	return false
}

type switchSubjKey struct {
	obj   *types.Var
	value bool
	field string
}

func isVarMutatedInNode(root ast.Node, info *types.Info, target *types.Var) bool {
	mut := false
	ast.Inspect(root, func(n ast.Node) bool {
		if mut || n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if id := lhsRootIdent(lhs); id != nil && info.Uses[id] == target {
					mut = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if id := lhsRootIdent(x.X); id != nil && info.Uses[id] == target {
				mut = true
				return false
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id := lhsRootIdent(x.X); id != nil && info.Uses[id] == target {
					mut = true
					return false
				}
			}
		case *ast.RangeStmt:
			for _, ke := range []ast.Expr{x.Key, x.Value} {
				if id := lhsRootIdent(ke); id != nil && info.Uses[id] == target {
					mut = true
					return false
				}
			}
		}
		return true
	})
	return mut
}

func extractSealedValueSubj(e ast.Expr, info *types.Info, sealedImport string) (*types.Var, string, bool) {
	ce, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || len(ce.Args) != 0 || ce.Ellipsis.IsValid() {
		return nil, "", false
	}
	sel, ok := unwrapParens(ce.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Value" {
		return nil, "", false
	}
	id, ok := unwrapParens(sel.X).(*ast.Ident)
	if !ok {
		return nil, "", false
	}
	v, ok := info.Uses[id].(*types.Var)
	if !ok {
		return nil, "", false
	}
	nm, ok := types.Unalias(v.Type()).(*types.Named)
	if !ok || nm.Obj() == nil || nm.Obj().Pkg() == nil || nm.Obj().Pkg().Path() != sealedImport {
		return nil, "", false
	}
	if !strings.HasPrefix(nm.Obj().Name(), "Probatio_") {
		return nil, "", false
	}
	return v, strings.TrimPrefix(nm.Obj().Name(), "Probatio_"), true
}

func extractBoolSubjTerm(e ast.Expr, info *types.Info, rtImport, sealedImport string) (switchSubjKey, bool, bool) {
	e = unwrapParens(e)
	if un, ok := e.(*ast.UnaryExpr); ok && un.Op == token.NOT {
		k, val, ok := extractBoolSubjTerm(un.X, info, rtImport, sealedImport)
		return k, !val, ok
	}
	if be, ok := e.(*ast.BinaryExpr); ok && (be.Op == token.EQL || be.Op == token.NEQ) {
		match := func(lhs, rhs ast.Expr) (switchSubjKey, bool, bool) {
			tv, has := info.Types[rhs]
			if !has || tv.Value == nil || tv.Value.Kind() != constant.Bool {
				return switchSubjKey{}, false, false
			}
			k, val, ok := extractBoolSubjTerm(lhs, info, rtImport, sealedImport)
			if !ok {
				return switchSubjKey{}, false, false
			}
			bv := constant.BoolVal(tv.Value)
			if be.Op == token.NEQ {
				bv = !bv
			}
			if !bv {
				val = !val
			}
			return k, val, true
		}
		if k, val, ok := match(be.X, be.Y); ok {
			return k, val, true
		}
		return match(be.Y, be.X)
	}
	if sel, ok := e.(*ast.SelectorExpr); ok && (sel.Sel.Name == "Some" || sel.Sel.Name == "IsOk") {
		if id, ok := unwrapParens(sel.X).(*ast.Ident); ok {
			if v, ok := info.Uses[id].(*types.Var); ok {
				if sel.Sel.Name == "Some" && isNamedType(v.Type(), rtImport, "Option") {
					return switchSubjKey{obj: v, field: "Some"}, true, true
				}
				if sel.Sel.Name == "IsOk" && isNamedType(v.Type(), rtImport, "Result") {
					return switchSubjKey{obj: v, field: "IsOk"}, true, true
				}
			}
		}
	}
	if id, ok := e.(*ast.Ident); ok {
		if v, ok := info.Uses[id].(*types.Var); ok {
			if b, ok := types.Unalias(v.Type()).(*types.Basic); ok && b.Kind() == types.Bool {
				return switchSubjKey{obj: v}, true, true
			}
		}
	}
	if v, _, ok := extractSealedValueSubj(e, info, sealedImport); ok {
		if tv, has := info.Types[e]; has {
			if b, ok := types.Unalias(tv.Type).(*types.Basic); ok && b.Kind() == types.Bool {
				return switchSubjKey{obj: v, value: true}, true, true
			}
		}
	}
	return switchSubjKey{}, false, false
}

func isExhaustiveTaglessSwitch(sw *ast.SwitchStmt, info *types.Info, typesByName map[string]manifestType, rtImport, sealedImport string) bool {
	boolCov := make(map[switchSubjKey][2]bool)
	intCov := make(map[*types.Var]map[int64]bool)
	strCov := make(map[*types.Var]map[string]bool)
	varTypeName := make(map[*types.Var]string)

	for _, item := range sw.Body.List {
		cc, ok := item.(*ast.CaseClause)
		if !ok {
			return false
		}
		if len(cc.List) == 0 {
			return true
		}
		for _, ce := range cc.List {
			for _, term := range collectOrTerms(ce) {
				if k, val, ok := extractBoolSubjTerm(term, info, rtImport, sealedImport); ok {
					pair := boolCov[k]
					if val {
						pair[1] = true
					} else {
						pair[0] = true
					}
					boolCov[k] = pair
					continue
				}
				be, ok := unwrapParens(term).(*ast.BinaryExpr)
				if !ok || be.Op != token.EQL {
					continue
				}
				recordLit := func(lhs, rhs ast.Expr) {
					v, tname, ok := extractSealedValueSubj(lhs, info, sealedImport)
					if !ok {
						return
					}
					tv, has := info.Types[rhs]
					if !has || tv.Value == nil {
						return
					}
					mt, hasMT := typesByName[tname]
					if !hasMT || !mt.IsUnion {
						return
					}
					switch mt.Base {
					case "int":
						cv := constant.ToInt(tv.Value)
						if cv.Kind() != constant.Int {
							return
						}
						if iv, exact := constant.Int64Val(cv); exact {
							if intCov[v] == nil {
								intCov[v] = make(map[int64]bool)
							}
							intCov[v][iv] = true
							varTypeName[v] = tname
						}
					case "string":
						if tv.Value.Kind() != constant.String {
							return
						}
						if strCov[v] == nil {
							strCov[v] = make(map[string]bool)
						}
						strCov[v][constant.StringVal(tv.Value)] = true
						varTypeName[v] = tname
					}
				}
				recordLit(be.X, be.Y)
				recordLit(be.Y, be.X)
			}
		}
	}

	for k, pair := range boolCov {
		if pair[0] && pair[1] && !isVarMutatedInNode(sw, info, k.obj) {
			return true
		}
	}
	for v, seen := range intCov {
		if isVarMutatedInNode(sw, info, v) {
			continue
		}
		mt := typesByName[varTypeName[v]]
		if len(mt.IntLiterals) == 0 {
			continue
		}
		all := true
		for _, lit := range mt.IntLiterals {
			if !seen[lit] {
				all = false
				break
			}
		}
		if all {
			return true
		}
	}
	for v, seen := range strCov {
		if isVarMutatedInNode(sw, info, v) {
			continue
		}
		mt := typesByName[varTypeName[v]]
		if len(mt.StringLiterals) == 0 {
			continue
		}
		all := true
		for _, lit := range mt.StringLiterals {
			if !seen[lit] {
				all = false
				break
			}
		}
		if all {
			return true
		}
	}
	return false
}
