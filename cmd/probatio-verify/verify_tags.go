package main

import (
	"go/ast"
	"go/types"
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
