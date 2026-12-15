package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"sort"
	"strings"
)

func (v *verifier) verifyMintWitnessCalls(cp *checkedPkg, body *ast.BlockStmt, fspec manifestFunc, params []paramBinding, rtImport, capsImport string) {
	if body == nil {
		return
	}
	capTypeName := "Cap_" + fspec.Name
	type expectedMint struct {
		argNames  []string
		boundObjs []types.Object
	}
	expected := make(map[string]expectedMint, len(fspec.Produces))
	for _, prod := range fspec.Produces {
		base := tagBaseName(prod)
		argNames := tagArgNames(prod)
		em := expectedMint{argNames: argNames}
		if len(argNames) > 0 {
			em.boundObjs = make([]types.Object, 0, len(argNames))
			allFound := true
			for _, argName := range argNames {
				bo := findFlowValueParam(params, fspec.Params, argName)
				if bo == nil {
					allFound = false
					break
				}
				em.boundObjs = append(em.boundObjs, bo)
			}
			if !allFound {
				v.addFail("FLOW_BAD_MINT_WITNESS", v.locOf(body.Pos()), "flow %q is missing parameter binding(s) (%s) required to mint Tag_%s", fspec.Name, strings.Join(argNames, ", "), base)
				continue
			}
			if stmtsMutateOrShadow(body.List, cp.info, em.boundObjs...) {
				v.addFail("FLOW_BAD_MINT_WITNESS", v.locOf(body.Pos()), "flow %q mutates or shadows parameter(s) (%s) bound to produced Tag_%s", fspec.Name, strings.Join(argNames, ", "), base)
			}
		}
		expected[base] = em
	}
	ast.Inspect(body, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		sel, ok := call.Fun.(*ast.SelectorExpr)
		if !ok || !strings.HasPrefix(sel.Sel.Name, "Mint_") {
			return true
		}
		if !isNamedType(cp.info.TypeOf(sel.X), capsImport, capTypeName) {
			return true
		}
		base := strings.TrimPrefix(sel.Sel.Name, "Mint_")
		em, declared := expected[base]
		if !declared {
			v.addFail("FLOW_BAD_MINT_WITNESS", v.locOf(call.Pos()), "flow %q mints undeclared witness Tag_%s", fspec.Name, base)
			return true
		}
		if len(em.argNames) == 0 {
			if len(call.Args) != 0 || call.Ellipsis.IsValid() {
				v.addFail("FLOW_BAD_MINT_WITNESS", v.locOf(call.Pos()), "flow %q calls Mint_%s with unexpected argument(s)", fspec.Name, base)
			}
			return true
		}
		if len(call.Args) != 1 || call.Ellipsis.IsValid() || !matchesCanonicalTagKeyCall(call.Args[0], cp.info, rtImport, em.boundObjs) {
			v.addFail("FLOW_BAD_MINT_WITNESS", v.locOf(call.Pos()), "flow %q must invoke Mint_%s(rt.CanonicalTagKey(%s)) with exact parameter order", fspec.Name, base, strings.Join(em.argNames, ", "))
		}
		return true
	})
}

func exactTagBase(t types.Type, sealedImport string) (string, bool) {
	if t == nil {
		return "", false
	}
	nm, ok := types.Unalias(t).(*types.Named)
	if !ok || nm.Obj() == nil || nm.Obj().Pkg() == nil {
		return "", false
	}
	if nm.Obj().Pkg().Path() != sealedImport || !strings.HasPrefix(nm.Obj().Name(), "Tag_") {
		return "", false
	}
	return strings.TrimPrefix(nm.Obj().Name(), "Tag_"), true
}

func isExactTagType(t types.Type, sealedImport, typeName string) bool {
	if t == nil {
		return false
	}
	nm, ok := types.Unalias(t).(*types.Named)
	return ok && nm.Obj() != nil && nm.Obj().Pkg() != nil && nm.Obj().Pkg().Path() == sealedImport && nm.Obj().Name() == typeName
}

func tagBasesInType(t types.Type, sealedImport string, seen map[types.Type]bool, out map[string]bool) {
	if t == nil {
		return
	}
	t = types.Unalias(t)
	if seen[t] {
		return
	}
	seen[t] = true
	switch u := t.(type) {
	case *types.Named:
		if base, ok := exactTagBase(u, sealedImport); ok {
			out[base] = true
			return
		}
		if ta := u.TypeArgs(); ta != nil {
			for i := 0; i < ta.Len(); i++ {
				tagBasesInType(ta.At(i), sealedImport, seen, out)
			}
		}
		if u.Obj() != nil && u.Obj().Pkg() != nil && u.Obj().Pkg().Path() == sealedImport {
			tagBasesInType(u.Underlying(), sealedImport, seen, out)
		}
	case *types.Pointer:
		tagBasesInType(u.Elem(), sealedImport, seen, out)
	case *types.Slice:
		tagBasesInType(u.Elem(), sealedImport, seen, out)
	case *types.Array:
		tagBasesInType(u.Elem(), sealedImport, seen, out)
	case *types.Map:
		tagBasesInType(u.Key(), sealedImport, seen, out)
		tagBasesInType(u.Elem(), sealedImport, seen, out)
	case *types.Chan:
		tagBasesInType(u.Elem(), sealedImport, seen, out)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			tagBasesInType(u.Field(i).Type(), sealedImport, seen, out)
		}
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			tagBasesInType(u.At(i).Type(), sealedImport, seen, out)
		}
	case *types.Signature:
		tagBasesInType(u.Params(), sealedImport, seen, out)
		tagBasesInType(u.Results(), sealedImport, seen, out)
	}
}

func typeHitsConsumedTag(t types.Type, sealedImport string, consumedBases map[string]bool) (string, bool) {
	found := make(map[string]bool)
	tagBasesInType(t, sealedImport, make(map[types.Type]bool), found)
	for b := range found {
		if consumedBases[b] {
			return b, true
		}
	}
	return "", false
}

func (v *verifier) verifyAffineConsumeCalls(cp *checkedPkg, body *ast.BlockStmt, caller manifestFunc, sealedImport string, funcsByName map[string]manifestFunc) {
	if body == nil {
		return
	}
	consumedBases := make(map[string]bool)
	for _, c := range caller.Consumes {
		consumedBases[tagBaseName(c)] = true
	}
	ast.Inspect(body, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		fid, ok := unwrapParens(call.Fun).(*ast.Ident)
		if !ok || !strings.HasPrefix(fid.Name, "wf_") {
			return true
		}
		callee, exists := funcsByName[strings.TrimPrefix(fid.Name, "wf_")]
		if !exists {
			return true
		}
		for _, c := range callee.Consumes {
			consumedBases[tagBaseName(c)] = true
		}
		return true
	})
	if len(consumedBases) == 0 {
		return
	}

	callerConsumes := make(map[string]bool, len(caller.Consumes))
	for _, c := range caller.Consumes {
		callerConsumes[tagBaseName(c)] = true
	}
	reqOnly := make(map[string]bool)
	for _, r := range caller.Requires {
		b := tagBaseName(r)
		if !callerConsumes[b] {
			reqOnly[b] = true
		}
	}

	useCounts := make(map[types.Object]int)
	ast.Inspect(body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if obj := cp.info.Uses[id]; obj != nil {
				useCounts[obj]++
			}
		}
		return true
	})

	isZeroTagCall := func(e ast.Expr, base string) bool {
		call, ok := unwrapParens(e).(*ast.CallExpr)
		if !ok || len(call.Args) != 0 {
			return false
		}
		sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "ZeroTag_"+base {
			return false
		}
		fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func)
		return ok && fnObj.Pkg() != nil && fnObj.Pkg().Path() == sealedImport
	}

	isBareZeroAssign := func(st ast.Stmt, base string) (*ast.Ident, bool) {
		as, ok := st.(*ast.AssignStmt)
		if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return nil, false
		}
		lid, ok := as.Lhs[0].(*ast.Ident)
		if !ok || lid.Name != "_wtag_"+base {
			return nil, false
		}
		if !isZeroTagCall(as.Rhs[0], base) {
			return nil, false
		}
		return lid, true
	}

	isMapDeleteStmt := func(st ast.Stmt, base string) (*ast.Ident, *ast.Ident, bool) {
		es, ok := st.(*ast.ExprStmt)
		if !ok {
			return nil, nil, false
		}
		call, ok := es.X.(*ast.CallExpr)
		if !ok || len(call.Args) != 2 {
			return nil, nil, false
		}
		bid, ok := call.Fun.(*ast.Ident)
		if !ok {
			return nil, nil, false
		}
		bi, ok := cp.info.Uses[bid].(*types.Builtin)
		if !ok || bi.Name() != "delete" {
			return nil, nil, false
		}
		am, ok1 := call.Args[0].(*ast.Ident)
		if !ok1 || am.Name != "_wtags_"+base {
			return nil, nil, false
		}
		ak, _ := call.Args[1].(*ast.Ident)
		return am, ak, true
	}

	isClearedByNext := func(src ast.Expr, next ast.Stmt, base string) (*ast.Ident, bool) {
		switch s := src.(type) {
		case *ast.Ident:
			if s.Name != "_wtag_"+base {
				return nil, false
			}
			lid, ok := isBareZeroAssign(next, base)
			if !ok || cp.info.Uses[lid] != cp.info.Uses[s] {
				return nil, false
			}
			return s, true
		case *ast.IndexExpr:
			mid, ok := s.X.(*ast.Ident)
			kid, kok := s.Index.(*ast.Ident)
			if !ok || !kok || mid.Name != "_wtags_"+base {
				return nil, false
			}
			am, ak, ok := isMapDeleteStmt(next, base)
			if !ok || ak == nil || cp.info.Uses[am] != cp.info.Uses[mid] || cp.info.Uses[ak] != cp.info.Uses[kid] {
				return nil, false
			}
			return mid, true
		}
		return nil, false
	}

	isIsOkIfAssign := func(st ast.Stmt, produced map[types.Object]string) (types.Object, []string, bool) {
		ifSt, ok := st.(*ast.IfStmt)
		if !ok || ifSt.Init != nil || ifSt.Else != nil || ifSt.Body == nil || len(ifSt.Body.List) == 0 {
			return nil, nil, false
		}
		sel, ok := ifSt.Cond.(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "IsOk" {
			return nil, nil, false
		}
		rid, ok := sel.X.(*ast.Ident)
		if !ok || cp.info.Uses[rid] == nil {
			return nil, nil, false
		}
		var bases []string
		for _, bs := range ifSt.Body.List {
			as, ok := bs.(*ast.AssignStmt)
			if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
				return nil, nil, false
			}
			lid, ok := as.Lhs[0].(*ast.Ident)
			tid, tok := as.Rhs[0].(*ast.Ident)
			if !ok || !tok || !strings.HasPrefix(lid.Name, "_wtag_") {
				continue
			}
			base := strings.TrimPrefix(lid.Name, "_wtag_")
			if tobj := cp.info.Uses[tid]; tobj != nil && produced[tobj] == base && useCounts[tobj] == 1 {
				bases = append(bases, base)
			}
		}
		return cp.info.Uses[rid], bases, len(bases) > 0
	}

	isNotOkEarlyReturn := func(st ast.Stmt, resObj types.Object) bool {
		ifSt, ok := st.(*ast.IfStmt)
		if !ok || ifSt.Init != nil || ifSt.Else != nil || ifSt.Body == nil || len(ifSt.Body.List) == 0 {
			return false
		}
		un, ok := ifSt.Cond.(*ast.UnaryExpr)
		if !ok || un.Op != token.NOT {
			return false
		}
		sel, ok := un.X.(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != "IsOk" {
			return false
		}
		rid, ok := sel.X.(*ast.Ident)
		if !ok || cp.info.Uses[rid] != resObj {
			return false
		}
		_, endsRet := ifSt.Body.List[len(ifSt.Body.List)-1].(*ast.ReturnStmt)
		return endsRet
	}

	cloneBoolMap := func(m map[string]bool) map[string]bool {
		out := make(map[string]bool, len(m))
		for k, val := range m {
			out[k] = val
		}
		return out
	}

	approvedStmts := make(map[ast.Stmt]bool)
	approvedIdents := make(map[*ast.Ident]bool)
	producedObjs := make(map[types.Object]string)
	seenBareInit := make(map[string]bool)
	seenMapInit := make(map[string]bool)
	seenMapSeed := make(map[string]bool)

	initOwned := make(map[string]bool, len(consumedBases))
	for b := range consumedBases {
		initOwned[b] = !reqOnly[b]
	}
	initMapBorrowed := make(map[string]bool, len(consumedBases))

	var walkStmts func([]ast.Stmt, bool, map[string]bool, map[string]bool)
	walkStmts = func(list []ast.Stmt, isTopLevel bool, ownedBare map[string]bool, mapBorrowed map[string]bool) {
		moved := make(map[types.Object]string)
		movedIsMap := make(map[types.Object]bool)
		for i := 0; i < len(list); i++ {
			st := list[i]
			if approvedStmts[st] {
				continue
			}
			// (a) Prologue witness AssertValid / AssertBound
			if isTopLevel {
				if es, ok := st.(*ast.ExprStmt); ok {
					if call, ok := es.X.(*ast.CallExpr); ok {
						if sel, ok := call.Fun.(*ast.SelectorExpr); ok && (sel.Sel.Name == "AssertValid" || sel.Sel.Name == "AssertBound" || sel.Sel.Name == "AssertFresh") {
							if wid, ok := sel.X.(*ast.Ident); ok && strings.HasPrefix(wid.Name, "wreq_") {
								approvedIdents[wid] = true
								continue
							}
						}
					}
				}
				// (b) Prologue var _wtag_<base> sealed.Tag_<base>
				if ds, ok := st.(*ast.DeclStmt); ok {
					if gd, ok := ds.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR && len(gd.Specs) == 1 {
						if vs, ok := gd.Specs[0].(*ast.ValueSpec); ok && len(vs.Names) == 1 && len(vs.Values) == 0 {
							lid := vs.Names[0]
							if obj := cp.info.Defs[lid]; obj != nil {
								if base, isTag := exactTagBase(obj.Type(), sealedImport); isTag && lid.Name == "_wtag_"+base && !seenBareInit[base] {
									seenBareInit[base] = true
									approvedStmts[st] = true
									continue
								}
							}
						}
					}
				}
				// (c) Prologue _wtag_<base> := wreq_<base>, _wtags_<base> := make(...), _wtags_<base>[k] = wreq_<base>, _ = _wtag(s)_<base>
				if as, ok := st.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
					if as.Tok == token.DEFINE {
						if lid, ok := as.Lhs[0].(*ast.Ident); ok {
							if strings.HasPrefix(lid.Name, "_wid_") {
								if call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr); ok && len(call.Args) == 0 {
									if sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "ID" {
										if wid, ok := sel.X.(*ast.Ident); ok && strings.HasPrefix(wid.Name, "wreq_") {
											approvedIdents[wid] = true
											continue
										}
									}
								}
							}
							if rid, ok := as.Rhs[0].(*ast.Ident); ok && strings.HasPrefix(lid.Name, "_wtag_") {
								base := strings.TrimPrefix(lid.Name, "_wtag_")
								if rid.Name == "wreq_"+base && !seenBareInit[base] {
									seenBareInit[base] = true
									approvedStmts[st] = true
									continue
								}
							}
							if strings.HasPrefix(lid.Name, "_wtags_") {
								base := strings.TrimPrefix(lid.Name, "_wtags_")
								if call, ok := as.Rhs[0].(*ast.CallExpr); ok && len(call.Args) == 1 {
									if bid, ok := call.Fun.(*ast.Ident); ok {
										if bi, ok := cp.info.Uses[bid].(*types.Builtin); ok && bi.Name() == "make" && !seenMapInit[base] {
											seenMapInit[base] = true
											approvedStmts[st] = true
											continue
										}
									}
								}
							}
						}
					} else if as.Tok == token.ASSIGN {
						if lid, ok := as.Lhs[0].(*ast.Ident); ok && lid.Name == "_" {
							if rid, ok := as.Rhs[0].(*ast.Ident); ok && (strings.HasPrefix(rid.Name, "_wtag_") || strings.HasPrefix(rid.Name, "_wtags_")) {
								approvedStmts[st] = true
								continue
							}
						}
						if ix, ok := as.Lhs[0].(*ast.IndexExpr); ok {
							if mid, ok := ix.X.(*ast.Ident); ok && strings.HasPrefix(mid.Name, "_wtags_") {
								base := strings.TrimPrefix(mid.Name, "_wtags_")
								if rid, ok := as.Rhs[0].(*ast.Ident); ok && rid.Name == "wreq_"+base && !seenMapSeed[base] {
									seenMapSeed[base] = true
									if reqOnly[base] {
										mapBorrowed[base] = true
									}
									approvedIdents[mid] = true
									approvedIdents[rid] = true
									continue
								}
							}
						}
					}
				}
			}

			// (d) Bare invalidation reset: _wtag_<base> = sealed.ZeroTag_<base>()
			if as, ok := st.(*ast.AssignStmt); ok && as.Tok == token.ASSIGN && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
				if lid, ok := as.Lhs[0].(*ast.Ident); ok && strings.HasPrefix(lid.Name, "_wtag_") {
					base := strings.TrimPrefix(lid.Name, "_wtag_")
					if _, ok := isBareZeroAssign(st, base); ok {
						ownedBare[base] = false
						approvedStmts[st] = true
						continue
					}
					// Store freshly produced single-use tag var into _wtag_<base>
					if rid, ok := as.Rhs[0].(*ast.Ident); ok {
						if robj := cp.info.Uses[rid]; robj != nil && producedObjs[robj] == base && useCounts[robj] == 1 {
							ownedBare[base] = true
							approvedStmts[st] = true
							continue
						}
					}
				}
				if ix, ok := as.Lhs[0].(*ast.IndexExpr); ok {
					if mid, ok := ix.X.(*ast.Ident); ok && strings.HasPrefix(mid.Name, "_wtags_") {
						base := strings.TrimPrefix(mid.Name, "_wtags_")
						if rid, ok := as.Rhs[0].(*ast.Ident); ok {
							if robj := cp.info.Uses[rid]; robj != nil && producedObjs[robj] == base && useCounts[robj] == 1 {
								approvedIdents[mid] = true
								approvedIdents[rid] = true
								continue
							}
						}
					}
				}
			}

			// (e) Bound map clear loop: for _k := range _wtags_<base> { delete(_wtags_<base>, _k) }
			if rs, ok := st.(*ast.RangeStmt); ok && rs.Value == nil && rs.Body != nil && len(rs.Body.List) == 1 {
				if mid, ok := rs.X.(*ast.Ident); ok && strings.HasPrefix(mid.Name, "_wtags_") {
					base := strings.TrimPrefix(mid.Name, "_wtags_")
					kid, kok := rs.Key.(*ast.Ident)
					am, ak, dok := isMapDeleteStmt(rs.Body.List[0], base)
					if kok && dok && ak != nil && cp.info.Uses[am] == cp.info.Uses[mid] && (cp.info.Uses[ak] == cp.info.Defs[kid] || cp.info.Uses[ak] == cp.info.Uses[kid]) {
						mapBorrowed[base] = false
						approvedStmts[st] = true
						continue
					}
				}
			}

			// (f) Immediate move-and-clear pair for consuming an affine witness
			if as, ok := st.(*ast.AssignStmt); ok && as.Tok == token.DEFINE && len(as.Lhs) == 1 && len(as.Rhs) == 1 && i+1 < len(list) {
				if lid, ok := as.Lhs[0].(*ast.Ident); ok {
					if obj := cp.info.Defs[lid]; obj != nil {
						if base, isTag := exactTagBase(obj.Type(), sealedImport); isTag && consumedBases[base] {
							if srcIdent, cleared := isClearedByNext(as.Rhs[0], list[i+1], base); cleared {
								moved[obj] = base
								_, isIdx := as.Rhs[0].(*ast.IndexExpr)
								movedIsMap[obj] = isIdx
								approvedIdents[lid] = true
								approvedIdents[srcIdent] = true
								approvedStmts[list[i+1]] = true
								continue
							}
						}
					}
				}
			}

			// (g) Multi-return call defining fresh tag temporaries from a producer flow
			if as, ok := st.(*ast.AssignStmt); ok && as.Tok == token.DEFINE && len(as.Lhs) > 1 && len(as.Rhs) == 1 {
				if call, ok := unwrapParens(as.Rhs[0]).(*ast.CallExpr); ok {
					if fid, ok := unwrapParens(call.Fun).(*ast.Ident); ok && strings.HasPrefix(fid.Name, "wf_") {
						if callee, exists := funcsByName[strings.TrimPrefix(fid.Name, "wf_")]; exists && len(callee.Produces) == len(as.Lhs)-1 {
							prods := append([]string(nil), callee.Produces...)
							sort.Strings(prods)
							for idx, prod := range prods {
								wantBase := tagBaseName(prod)
								if lid, ok := as.Lhs[1+idx].(*ast.Ident); ok && lid.Name != "_" {
									if obj := cp.info.Defs[lid]; obj != nil {
										if gotBase, isTag := exactTagBase(obj.Type(), sealedImport); isTag && gotBase == wantBase {
											producedObjs[obj] = wantBase
											approvedIdents[lid] = true
										}
									}
								}
							}
						}
					}
				}
			}

			// Check any wf_<callee> calls inside st and recurse into nested statement lists.
			ast.Inspect(st, func(n ast.Node) bool {
				if n == nil {
					return false
				}
				if blk, isBlk := n.(*ast.BlockStmt); isBlk {
					walkStmts(blk.List, false, cloneBoolMap(ownedBare), cloneBoolMap(mapBorrowed))
					return false
				}
				if cc, isCC := n.(*ast.CaseClause); isCC {
					walkStmts(cc.Body, false, cloneBoolMap(ownedBare), cloneBoolMap(mapBorrowed))
					return false
				}
				call, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				fid, ok := unwrapParens(call.Fun).(*ast.Ident)
				if !ok || !strings.HasPrefix(fid.Name, "wf_") {
					return true
				}
				callee, exists := funcsByName[strings.TrimPrefix(fid.Name, "wf_")]
				if !exists || (len(callee.Consumes) == 0 && len(callee.Requires) == 0) {
					return true
				}
				allInputs := make([]string, 0, len(callee.Requires)+len(callee.Consumes))
				allInputs = append(allInputs, callee.Requires...)
				allInputs = append(allInputs, callee.Consumes...)
				sort.Strings(allInputs)
				consSet := make(map[string]bool, len(callee.Consumes))
				for _, c := range callee.Consumes {
					consSet[tagBaseName(c)] = true
				}
				for idx, ref := range allInputs {
					base := tagBaseName(ref)
					if !consumedBases[base] {
						continue
					}
					argPos := 1 + idx
					if argPos >= len(call.Args) {
						if consSet[base] {
							v.addFail("UNCONSUMED_AFFINE_WITNESS", v.locOf(call.Pos()), "flow %q call to %q is missing consumed witness argument for %s", caller.Name, callee.Name, base)
						}
						continue
					}
					if !consSet[base] {
						// Read-only borrow passed to a `requires` parameter.
						switch a := call.Args[argPos].(type) {
						case *ast.Ident:
							if a.Name == "_wtag_"+base {
								approvedIdents[a] = true
							}
						case *ast.IndexExpr:
							if mid, ok := a.X.(*ast.Ident); ok && mid.Name == "_wtags_"+base {
								approvedIdents[mid] = true
							}
						}
						continue
					}
					aid, ok := call.Args[argPos].(*ast.Ident)
					if !ok {
						v.addFail("UNCONSUMED_AFFINE_WITNESS", v.locOf(call.Pos()), "flow %q call to %q must pass a moved-and-cleared witness temp for consumed tag %s", caller.Name, callee.Name, base)
						continue
					}
					aobj := cp.info.Uses[aid]
					if aobj == nil || moved[aobj] != base || useCounts[aobj] != 1 {
						v.addFail("UNCONSUMED_AFFINE_WITNESS", v.locOf(call.Pos()), "flow %q call to %q reuses or fails to clear affine proof witness %s immediately on consume", caller.Name, callee.Name, base)
						continue
					}
					if movedIsMap[aobj] {
						if mapBorrowed[base] {
							v.addFail("BORROWED_AFFINE_WITNESS", v.locOf(call.Pos()), "flow %q borrows proof tag %s via requires and cannot consume it via %q", caller.Name, base, callee.Name)
						}
					} else {
						if !ownedBare[base] {
							v.addFail("BORROWED_AFFINE_WITNESS", v.locOf(call.Pos()), "flow %q borrows proof tag %s via requires and cannot consume it via %q", caller.Name, base, callee.Name)
						}
						ownedBare[base] = false
					}
					approvedIdents[aid] = true
				}
				return true
			})

			// Propagate bare tag ownership across `if callN.IsOk { _wtag_X = tgK }; if !callN.IsOk { return ... }`.
			if resObj, gained, ok := isIsOkIfAssign(st, producedObjs); ok && i+1 < len(list) && isNotOkEarlyReturn(list[i+1], resObj) {
				for _, b := range gained {
					ownedBare[b] = true
				}
			}
		}
	}
	walkStmts(body.List, true, initOwned, initMapBorrowed)

	// Reject any unapproved alias, copy, restore, address-taking, or reference to consumed affine proof tags.
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if st, isStmt := n.(ast.Stmt); isStmt && approvedStmts[st] {
			return false
		}
		if un, isUn := n.(*ast.UnaryExpr); isUn && un.Op == token.AND {
			if tv, ok := cp.info.Types[un.X]; ok {
				if base, hit := typeHitsConsumedTag(tv.Type, sealedImport, consumedBases); hit {
					v.addFail("UNCONSUMED_AFFINE_WITNESS", v.locOf(un.Pos()), "flow %q must not take address of affine proof witness %s", caller.Name, base)
				}
			}
		}
		id, ok := n.(*ast.Ident)
		if !ok || id.Name == "_" || approvedIdents[id] {
			return true
		}
		obj := cp.info.Defs[id]
		if obj == nil {
			obj = cp.info.Uses[id]
		}
		if obj == nil {
			return true
		}
		if _, isFunc := obj.(*types.Func); isFunc {
			return true
		}
		if _, isType := obj.(*types.TypeName); isType {
			return true
		}
		if base, hit := typeHitsConsumedTag(obj.Type(), sealedImport, consumedBases); hit {
			v.addFail("UNCONSUMED_AFFINE_WITNESS", v.locOf(id.Pos()), "flow %q contains unapproved copy or alias %q of affine proof witness %s", caller.Name, id.Name, base)
		}
		return true
	})
}

func (v *verifier) hasFailCode(codes ...string) bool {
	set := make(map[string]bool, len(codes))
	for _, c := range codes {
		set[c] = true
	}
	for _, f := range v.findings {
		if f.Severity == "FAIL" && set[f.Code] {
			return true
		}
	}
	return false
}

func (v *verifier) buildProofSummary() *proofSummary {
	ps := &proofSummary{
		Proved:         []string{},
		RuntimeChecked: []string{},
		Unverified:     []string{},
	}
	for _, sym := range v.lockVerifiedSyms {
		ps.Proved = append(ps.Proved, "purity lock verified: "+sym)
	}
	if v.manifest != nil {
		if !v.hasFailCode("TAMPERED_RUNTIME", "MISSING_PACKAGE") {
			ps.Proved = append(ps.Proved, "canonical rt package SHA-256 integrity")
		}
		if !v.hasFailCode("INVALID_MINT_TOKEN", "MISSING_MINT_TOKEN", "UNAUTHENTICATED_TAG_MINT", "FORGED_SEALED_LITERAL", "INVALID_SEALED_TYPE") {
			ps.Proved = append(ps.Proved, "sealed wrapper & mint.Token capability isolation")
		}
		if !v.hasFailCode("CAP_VIOLATION", "CAP_FORGED_TAG_MINT", "CAP_FLOW_ATTRIBUTION", "FLOW_CAP_MISMATCH") {
			ps.Proved = append(ps.Proved, "per-flow read/write capability scoping")
		}
		if !v.hasFailCode("PURE_FN_CALLS_IMPURE_EXTERN", "PURE_FN_SIDE_EFFECT", "PURE_FN_CALLS_FLOW") {
			ps.Proved = append(ps.Proved, "pure fn isolation")
		}
		if !v.hasFailCode("UNCONSUMED_AFFINE_WITNESS") {
			hasCons := false
			for _, f := range v.manifest.Funcs {
				if len(f.Consumes) > 0 {
					hasCons = true
					break
				}
			}
			if hasCons {
				ps.Proved = append(ps.Proved, "affine consumes witness single-use move-and-clear")
			}
		}
	}
	// Count runtime arithmetic checks, witness asserts, and Parse_* boundary calls in package main.
	safeArith := 0
	witnessAsserts := 0
	parseCalls := 0
	if mainPkg := v.pkgs["."]; mainPkg != nil {
		for _, f := range mainPkg.files {
			ast.Inspect(f, func(n ast.Node) bool {
				call, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				sel, ok := call.Fun.(*ast.SelectorExpr)
				if !ok {
					return true
				}
				switch sel.Sel.Name {
				case "SafeAdd", "SafeSub", "SafeMul", "SafeNeg", "SafeDiv", "SafeMod":
					safeArith++
				case "AssertValid", "AssertBound", "AssertFresh":
					witnessAsserts++
				default:
					if strings.HasPrefix(sel.Sel.Name, "Parse_") {
						parseCalls++
					}
				}
				return true
			})
		}
	}
	if safeArith > 0 {
		ps.RuntimeChecked = append(ps.RuntimeChecked, fmt.Sprintf("rt.Safe* int64 overflow/zero traps (%d call sites)", safeArith))
	}
	if witnessAsserts > 0 {
		ps.RuntimeChecked = append(ps.RuntimeChecked, fmt.Sprintf("flow prologue tag witness assertions (%d call sites)", witnessAsserts))
	}
	if parseCalls > 0 {
		ps.RuntimeChecked = append(ps.RuntimeChecked, fmt.Sprintf("sealed.Parse_* boundary validation (%d call sites)", parseCalls))
	}
	for _, f := range v.findings {
		if f.Severity == "INCONCLUSIVE" {
			ps.Unverified = append(ps.Unverified, fmt.Sprintf("%s: %s", f.Code, f.Message))
		}
	}
	ps.ProvedCount = len(ps.Proved)
	ps.RuntimeCount = len(ps.RuntimeChecked)
	ps.UnverifiedCount = len(ps.Unverified)
	return ps
}
