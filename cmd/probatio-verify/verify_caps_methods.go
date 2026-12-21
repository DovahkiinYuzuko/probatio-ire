package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

func (v *verifier) verifyCapMethod(cp *checkedPkg, d *ast.FuncDecl, flowName string, fspec manifestFunc, flows map[string]manifestFunc, rtImport, sealedImport, mintImport string) {
	mname := d.Name.Name
	loc := v.locOf(d.Pos())
	if d.Body == nil {
		v.addFail("UNEXPECTED_CAP_METHOD", loc, "Cap_%s.%s has empty body", flowName, mname)
		return
	}

	var kind string
	switch {
	case strings.HasPrefix(mname, "Read_"):
		kind = "read"
	case strings.HasPrefix(mname, "View_"):
		kind = "view"
	case strings.HasPrefix(mname, "SetDynamic_"):
		kind = "setdyn"
	case strings.HasPrefix(mname, "DeleteDynamic_"):
		kind = "deldyn"
	case strings.HasPrefix(mname, "Set_"):
		kind = "set"
	case strings.HasPrefix(mname, "For_"):
		kind = "for"
	case strings.HasPrefix(mname, "Mint_"):
		kind = "mint"
	case mname == "ConsumeWitness":
		if len(fspec.Consumes) == 0 {
			v.addFail("UNEXPECTED_CAP_METHOD", loc, "unexpected method Cap_%s.%s (flow does not declare consumes)", flowName, mname)
			v.checkNoDisallowedMintOrTx(cp, d.Body, "Cap_"+flowName+"."+mname, false)
			return
		}
		kind = "consume"
	case mname == "CheckFresh":
		v.verifyCapCheckFresh(cp, d, flowName, rtImport)
		return
	default:
		v.addFail("UNEXPECTED_CAP_METHOD", loc, "unexpected method Cap_%s.%s", flowName, mname)
		v.checkNoDisallowedMintOrTx(cp, d.Body, "Cap_"+flowName+"."+mname, false)
		return
	}

	allowedCap := ""
	if kind == "for" {
		allowedCap = "Cap_" + strings.TrimPrefix(mname, "For_")
	}
	v.checkDisallowedCapInstantiation(cp, d.Body, fmt.Sprintf("Cap_%s.%s", flowName, mname), allowedCap)
	directCalls := collectDirectCallSelectors(d.Body)

	// Track immutable local `allow := []string{...}` literal bindings for View_*/SetDynamic_*/DeleteDynamic_*.
	allowVars := collectStringSliceVars(d.Body, cp.info, rtImport)
	var viewAllowVar *types.Var
	checkedKeyAllowed := false
	if kind == "view" {
		viewAllowVar, checkedKeyAllowed = findValidViewKeyGuard(d, cp.info, rtImport, allowVars)
	}
	txCalls := 0
	var recvObj types.Object
	if d.Recv != nil && len(d.Recv.List) == 1 && len(d.Recv.List[0].Names) == 1 {
		recvObj = cp.info.Defs[d.Recv.List[0].Names[0]]
	}
	wantReadCaps := transitiveManifestReadCaps(flowName, flows)
	sawMintCall := false
	mintWantParam := false
	var mintBoundObj types.Object
	if kind == "mint" {
		wantTag := strings.TrimPrefix(mname, "Mint_")
		for _, p := range fspec.Produces {
			if tagBaseName(p) == wantTag {
				mintWantParam = tagHasParam(p)
				break
			}
		}
		if mintWantParam && d.Type.Params != nil && d.Type.Params.NumFields() == 1 {
			if pid := firstParamIdent(d.Type.Params); pid != nil {
				mintBoundObj = cp.info.Defs[pid]
			}
		}
		if mintBoundObj != nil && isCapObjMutatedOrShadowed(d.Body, cp.info, mintBoundObj) {
			v.addFail("CAP_FORGED_TAG_MINT", loc, "Cap_%s.%s must not mutate, shadow, or take the address of its bound parameter", flowName, mname)
		}
	}

	ast.Inspect(d.Body, func(n ast.Node) bool {
		sel, ok := n.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		obj := cp.info.Uses[sel.Sel]
		if obj == nil || obj.Pkg() == nil {
			return true
		}
		if vr, isVar := obj.(*types.Var); isVar && vr.IsField() {
			return true
		}
		ppath := obj.Pkg().Path()
		oname := obj.Name()
		call, isDirectCall := directCalls[sel]

		if ppath == mintImport {
			if kind != "mint" || !isDirectCall || oname != "New" {
				v.addFail("UNEXPECTED_MINT_CALL", v.locOf(sel.Pos()), "Cap_%s.%s must not reference mint.%s", flowName, mname, oname)
			}
			return true
		}
		if ppath == sealedImport && (strings.HasPrefix(oname, "MintTag_") || strings.HasPrefix(oname, "MintBoundTag_")) {
			if kind != "mint" || !isDirectCall {
				v.addFail("UNEXPECTED_MINT_CALL", v.locOf(sel.Pos()), "Cap_%s.%s must not reference sealed.%s", flowName, mname, oname)
			} else {
				sawMintCall = true
				wantTag := strings.TrimPrefix(mname, "Mint_")
				gotTag := strings.TrimPrefix(strings.TrimPrefix(oname, "MintBoundTag_"), "MintTag_")
				if gotTag != wantTag {
					v.addFail("CAP_FORGED_TAG_MINT", v.locOf(call.Pos()), "Cap_%s.%s mints mismatched tag %s", flowName, mname, gotTag)
				}
				isBoundCall := strings.HasPrefix(oname, "MintBoundTag_")
				if isBoundCall != mintWantParam {
					v.addFail("CAP_FORGED_TAG_MINT", v.locOf(call.Pos()), "Cap_%s.%s calls sealed.%s which mismatches manifest tag parameterization", flowName, mname, oname)
				} else if mintWantParam {
					if mintBoundObj == nil || len(call.Args) < 2 {
						v.addFail("CAP_FORGED_TAG_MINT", v.locOf(call.Pos()), "Cap_%s.%s must forward its bound parameter unmodified to sealed.%s", flowName, mname, oname)
					} else if bid, ok := unwrapParens(call.Args[1]).(*ast.Ident); !ok || cp.info.Uses[bid] != mintBoundObj {
						v.addFail("CAP_FORGED_TAG_MINT", v.locOf(call.Pos()), "Cap_%s.%s must forward its bound parameter unmodified to sealed.%s", flowName, mname, oname)
					}
				}
				v.verifyCapMintScopeArg(call, recvObj, isBoundCall, cp, flowName, mname, rtImport, wantReadCaps)
			}
			return true
		}
		if ppath == rtImport {
			if fnObj, isFn := obj.(*types.Func); isFn {
				if recv := fnObj.Type().(*types.Signature).Recv(); recv != nil {
					if isNamedOrPtrType(recv.Type(), rtImport, "Tx") {
						selInfo := cp.info.Selections[sel]
						isMethodVal := selInfo != nil && selInfo.Kind() == types.MethodVal
						if !isDirectCall || !isMethodVal {
							v.addFail("UNEXPECTED_TX_CALL", v.locOf(sel.Pos()), "Cap_%s.%s must not use rt.Tx.%s outside a direct method call", flowName, mname, oname)
							return true
						}
						txCalls++
						v.verifyTxCall(cp.info, call, oname, kind, flowName, mname, fspec, allowVars, viewAllowVar)
					}
					return true
				}
				if !capsAllowedRTSymbols[oname] {
					v.addFail("CAP_VIOLATION", v.locOf(sel.Pos()), "Cap_%s.%s must not reference disallowed rt symbol rt.%s", flowName, mname, oname)
					return true
				}
				if oname == "KeyAllowed" && !isDirectCall {
					v.addFail("CAP_VIOLATION", v.locOf(sel.Pos()), "Cap_%s.%s must invoke rt.KeyAllowed directly", flowName, mname)
				}
				return true
			}
			if !capsAllowedRTSymbols[oname] {
				v.addFail("CAP_VIOLATION", v.locOf(sel.Pos()), "Cap_%s.%s must not reference disallowed rt symbol rt.%s", flowName, mname, oname)
			}
		}
		return true
	})

	switch kind {
	case "view":
		if txCalls != 1 {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s must perform exactly one ViewKeys call", flowName, mname)
		}
		if !checkedKeyAllowed {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s must guard every key with `if !rt.KeyAllowed(allow, k) { return/panic }` using an immutable literal allow slice", flowName, mname)
		}
	case "for":
		calleeName := strings.TrimPrefix(mname, "For_")
		callee, exists := flows[calleeName]
		if !exists {
			v.addFail("CAP_ESCALATION", loc, "Cap_%s.%s delegates to undeclared flow %q", flowName, mname, calleeName)
			return
		}
		obj := cp.info.Defs[d.Name].(*types.Func)
		sig := obj.Type().(*types.Signature)
		if sig.Results().Len() != 1 || !isNamedType(sig.Results().At(0).Type(), cp.importPath, "Cap_"+calleeName) {
			v.addFail("CAP_ESCALATION", loc, "Cap_%s.%s must return Cap_%s", flowName, mname, calleeName)
		}
		if !capsSubset(callee.Reads, fspec.Reads) {
			v.addFail("CAP_ESCALATION", loc, "Cap_%s.%s widens read capabilities beyond %s", flowName, mname, flowName)
		}
		if !capsSubset(callee.Writes, fspec.Writes) {
			v.addFail("CAP_ESCALATION", loc, "Cap_%s.%s widens write capabilities beyond %s", flowName, mname, flowName)
		}
	case "mint":
		tagName := strings.TrimPrefix(mname, "Mint_")
		matched := false
		wantParam := false
		for _, p := range fspec.Produces {
			if tagBaseName(p) == tagName {
				matched = true
				wantParam = tagHasParam(p)
				break
			}
		}
		if !matched {
			v.addFail("CAP_FORGED_TAG_MINT", loc, "flow %q does not declare `produces %s`", flowName, tagName)
			return
		}
		obj := cp.info.Defs[d.Name].(*types.Func)
		sig := obj.Type().(*types.Signature)
		if sig.Results().Len() != 1 || !isNamedType(sig.Results().At(0).Type(), sealedImport, "Tag_"+tagName) {
			v.addFail("CAP_FORGED_TAG_MINT", loc, "Cap_%s.%s must return sealed.Tag_%s", flowName, mname, tagName)
		}
		if wantParam {
			if sig.Params().Len() != 1 || sig.Params().At(0).Type().String() != "string" {
				v.addFail("CAP_FORGED_TAG_MINT", loc, "Cap_%s.%s must accept (bound string) for parameterized tag", flowName, mname)
			}
		} else if sig.Params().Len() != 0 {
			v.addFail("CAP_FORGED_TAG_MINT", loc, "Cap_%s.%s must take no arguments for bare tag", flowName, mname)
		}
		if len(wantReadCaps) > 0 && !sawMintCall {
			v.addFail("CAP_UNSCOPED_TAG_MINT", loc, "Cap_%s.%s must invoke sealed.Mint*Tag_%s with c.tx.TagScope(...)", flowName, mname, tagName)
		}
	}
}

func (v *verifier) verifyTxCall(info *types.Info, call *ast.CallExpr, txMethod, capKind, flowName, mname string, fspec manifestFunc, allowVars map[*types.Var][]string, viewAllowVar *types.Var) {
	loc := v.locOf(call.Pos())
	checkFlowArg := func(expr ast.Expr) {
		got, ok := stringLit(expr)
		if !ok || got != flowName {
			v.addFail("CAP_FLOW_ATTRIBUTION", loc, "Cap_%s.%s passes flow attribution %q instead of %q", flowName, mname, got, flowName)
		}
	}
	switch {
	case capKind == "read" && txMethod == "ReadNode" && len(call.Args) >= 3:
		checkFlowArg(call.Args[0])
		schema, ok1 := stringLit(call.Args[1])
		key, ok2 := stringLit(call.Args[2])
		if !ok1 || !ok2 {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s must pass literal schema and key to ReadNode", flowName, mname)
			return
		}
		if !capAllows(fspec.Reads, schema, key) {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s reads undeclared %s.%s", flowName, mname, schema, key)
		}
	case capKind == "view" && txMethod == "ViewKeys" && len(call.Args) >= 2:
		checkFlowArg(call.Args[0])
		schema, ok := stringLit(call.Args[1])
		if !ok {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s must pass literal schema to ViewKeys", flowName, mname)
			return
		}
		allow, ok := allowVars[viewAllowVar]
		if !ok || len(allow) == 0 {
			v.addFail("EMPTY_ALLOW_LIST", loc, "Cap_%s.%s missing non-empty literal allow slice", flowName, mname)
			return
		}
		for _, k := range allow {
			if !capAllows(fspec.Reads, schema, k) {
				v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s allow-lists undeclared read key %s.%s", flowName, mname, schema, k)
			}
		}
	case capKind == "set" && (txMethod == "StageSet" || txMethod == "StageDelete" || txMethod == "StageSetWithWitnesses" || txMethod == "StageDeleteWithWitnesses") && len(call.Args) >= 3:
		checkFlowArg(call.Args[0])
		schema, ok1 := stringLit(call.Args[1])
		key, ok2 := stringLit(call.Args[2])
		if !ok1 || !ok2 {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s must pass literal schema and key to %s", flowName, mname, txMethod)
			return
		}
		if !capAllows(fspec.Writes, schema, key) {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s writes undeclared %s.%s", flowName, mname, schema, key)
		}
	case capKind == "mint" && txMethod == "TagScope":
		return
	case capKind == "mint" && txMethod == "RecordMintWitness" && len(call.Args) >= 2:
		checkFlowArg(call.Args[0])
		wantTag := strings.TrimPrefix(mname, "Mint_")
		gotTag, ok := stringLit(call.Args[1])
		if !ok || gotTag != wantTag {
			v.addFail("CAP_FORGED_TAG_MINT", loc, "Cap_%s.%s records witness for mismatched tag %q (want %q)", flowName, mname, gotTag, wantTag)
		}
		return
	case capKind == "consume" && txMethod == "MarkWitnessConsumed":
		return
	case (capKind == "setdyn" && (txMethod == "StageSetDynamic" || txMethod == "StageSetDynamicWithWitnesses") || capKind == "deldyn" && (txMethod == "StageDeleteDynamic" || txMethod == "StageDeleteDynamicWithWitnesses")) && len(call.Args) >= 3:
		checkFlowArg(call.Args[0])
		schema, ok1 := stringLit(call.Args[1])
		allow, ok2 := stringSliceLit(call.Args[2])
		if !ok2 {
			if id, isID := unwrapParens(call.Args[2]).(*ast.Ident); isID {
				if vr, isVar := info.Uses[id].(*types.Var); isVar {
					allow, ok2 = allowVars[vr]
				}
			}
		}
		if !ok1 || !ok2 {
			v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s must pass literal schema and allow slice to %s", flowName, mname, txMethod)
			return
		}
		if len(allow) == 0 {
			v.addFail("EMPTY_ALLOW_LIST", loc, "Cap_%s.%s passes empty allow slice to %s", flowName, mname, txMethod)
			return
		}
		for _, k := range allow {
			if !capAllows(fspec.Writes, schema, k) {
				v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s allow-lists undeclared write key %s.%s", flowName, mname, schema, k)
			}
		}
	default:
		v.addFail("CAP_VIOLATION", loc, "Cap_%s.%s makes disallowed rt.Tx.%s call", flowName, mname, txMethod)
	}
}

func isCapObjMutatedOrShadowed(body *ast.BlockStmt, info *types.Info, target types.Object) bool {
	if body == nil || target == nil {
		return false
	}
	bad := false
	ast.Inspect(body, func(n ast.Node) bool {
		if bad || n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if id := lhsRootIdent(lhs); id != nil && matchesProtectedObj(id, info, target) {
					bad = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if id := lhsRootIdent(x.X); id != nil && matchesProtectedObj(id, info, target) {
				bad = true
				return false
			}
		case *ast.RangeStmt:
			for _, ke := range []ast.Expr{x.Key, x.Value} {
				if id := lhsRootIdent(ke); id != nil && matchesProtectedObj(id, info, target) {
					bad = true
					return false
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if id := lhsRootIdent(x.X); id != nil && matchesProtectedObj(id, info, target) {
					bad = true
					return false
				}
			}
		case *ast.Ident:
			if info.Defs[x] != nil && matchesProtectedObj(x, info, target) {
				bad = true
				return false
			}
		}
		return true
	})
	return bad
}
