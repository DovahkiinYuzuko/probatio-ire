package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"sort"
	"strconv"
	"strings"
)

func (v *verifier) verifyCaps(cp *checkedPkg) {
	rtImport := v.modPath + "/rt"
	sealedImport := v.modPath + "/internal/sealed"
	mintImport := v.modPath + "/internal/sealed/internal/mint"

	flows := make(map[string]manifestFunc)
	for _, f := range v.manifest.Funcs {
		if f.Kind == "flow" {
			flows[f.Name] = f
		}
	}
	schemasByName := make(map[string]manifestSchema)
	for _, sc := range v.manifest.Schemas {
		schemasByName[sc.Name] = sc
	}
	typesByName := make(map[string]manifestType, len(v.manifest.Types))
	for _, mt := range v.manifest.Types {
		typesByName[mt.Name] = mt
	}
	validateSchemaFuncs := make(map[string]*ast.FuncDecl)
	var schemasFuncBody *ast.BlockStmt
	foundSchemas := false
	var invariantsFuncBody *ast.BlockStmt
	foundInvariants := false
	var runMainBody *ast.BlockStmt
	foundRunMain := false
	coveredSchemas := make(map[string]bool)

	for _, f := range cp.files {
		for _, imp := range f.Imports {
			ipath, _ := strconv.Unquote(imp.Path.Value)
			if ipath == rtImport || ipath == sealedImport || ipath == mintImport || capsAllowedStdlib[ipath] {
				continue
			}
			v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package caps must not import %q", ipath)
		}
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				if d.Tok == token.VAR {
					for _, spec := range d.Specs {
						vs := spec.(*ast.ValueSpec)
						for _, name := range vs.Names {
							if name.IsExported() {
								v.addFail("EXPORTED_VAR", v.locOf(name.Pos()), "package caps must not export variable %q", name.Name)
							}
						}
						if len(vs.Values) > 0 && !isAllowedCapsVarSpec(vs, cp.info) {
							v.addFail("FORBIDDEN_VAR_INIT", v.locOf(vs.Pos()), "package caps must not initialize package-level variable")
						}
					}
				}
				if d.Tok == token.TYPE {
					for _, spec := range d.Specs {
						ts := spec.(*ast.TypeSpec)
						if strings.HasPrefix(ts.Name.Name, "Cap_") {
							flowName := strings.TrimPrefix(ts.Name.Name, "Cap_")
							if _, ok := flows[flowName]; !ok {
								v.addFail("UNDECLARED_CAP_FLOW", v.locOf(ts.Pos()), "capability struct %s does not correspond to a manifest flow", ts.Name.Name)
							}
							st, ok := ts.Type.(*ast.StructType)
							if !ok {
								v.addFail("INVALID_CAP_TYPE", v.locOf(ts.Pos()), "caps.%s must be a struct", ts.Name.Name)
								continue
							}
							checkNoExportedFields(v, "caps."+ts.Name.Name, st, ts.Pos())
						} else if ts.Name.IsExported() {
							v.addFail("UNEXPECTED_CAP_TYPE", v.locOf(ts.Pos()), "unexpected exported type caps.%s", ts.Name.Name)
						}
					}
				}
			case *ast.FuncDecl:
				if hasGenericTypeParams(d, cp.info) {
					v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(d.Pos()), "package caps must not declare generic function %q", d.Name.Name)
					v.checkNoDisallowedMintOrTx(cp, d.Body, d.Name.Name, false)
					continue
				}
				if d.Recv == nil {
					if d.Name.Name == "init" {
						v.addFail("FORBIDDEN_INIT", v.locOf(d.Pos()), "package caps must not declare init()")
						continue
					}
					if d.Name.IsExported() && d.Name.Name != "RunMain" {
						v.addFail("UNEXPECTED_CAP_FUNC", v.locOf(d.Pos()), "unexpected exported function caps.%s", d.Name.Name)
					}
					v.checkNoCapsGoto(d.Body, "caps."+d.Name.Name)
					v.checkNoDisallowedMintOrTx(cp, d.Body, d.Name.Name, d.Name.Name == "RunMain")
					if d.Name.Name == "schemas" {
						foundSchemas = true
						schemasFuncBody = d.Body
					} else if d.Name.Name == "invariants" {
						foundInvariants = true
						invariantsFuncBody = d.Body
					} else if d.Name.Name == "RunMain" {
						foundRunMain = true
						runMainBody = d.Body
					} else if strings.HasPrefix(d.Name.Name, "validateSchema_") {
						validateSchemaFuncs[d.Name.Name] = d
					}
					continue
				}
				v.checkNoCapsGoto(d.Body, receiverTypeName(d.Recv)+"."+d.Name.Name)
				recvName := receiverTypeName(d.Recv)
				if !strings.HasPrefix(recvName, "Cap_") {
					if d.Name.IsExported() {
						v.addFail("UNEXPECTED_CAP_METHOD", v.locOf(d.Pos()), "unexpected exported method %s.%s", recvName, d.Name.Name)
					}
					v.checkNoDisallowedMintOrTx(cp, d.Body, recvName+"."+d.Name.Name, false)
					continue
				}
				flowName := strings.TrimPrefix(recvName, "Cap_")
				fspec, ok := flows[flowName]
				if !ok {
					v.addFail("UNDECLARED_CAP_FLOW", v.locOf(d.Pos()), "method %s.%s targets undeclared flow %q", recvName, d.Name.Name, flowName)
					v.checkNoDisallowedMintOrTx(cp, d.Body, recvName+"."+d.Name.Name, false)
					continue
				}
				v.verifyCapMethod(cp, d, flowName, fspec, flows, rtImport, sealedImport, mintImport)
			}
		}
	}
	if foundSchemas {
		v.verifySchemasFunc(cp, schemasFuncBody, rtImport, sealedImport, schemasByName, typesByName, validateSchemaFuncs, coveredSchemas)
	}
	if len(schemasByName) > 0 {
		if !foundSchemas {
			v.addFail("SCHEMA_FILE_MISMATCH", cp.relDir, "package caps is missing required schemas() function")
		} else {
			names := make([]string, 0, len(schemasByName))
			for name := range schemasByName {
				names = append(names, name)
			}
			sort.Strings(names)
			for _, name := range names {
				if !coveredSchemas[name] {
					v.addFail("SCHEMA_FILE_MISMATCH", cp.relDir, "caps.schemas omits declared schema %q", name)
				}
			}
		}
	}
	v.verifyInvariantsWiring(cp, rtImport, foundInvariants, invariantsFuncBody, foundRunMain, runMainBody, flows)
}

func (v *verifier) verifyInvariantsWiring(cp *checkedPkg, rtImport string, foundInvariants bool, invariantsFuncBody *ast.BlockStmt, foundRunMain bool, runMainBody *ast.BlockStmt, flows map[string]manifestFunc) {
	if len(v.manifest.Invariants) == 0 {
		return
	}
	if !foundInvariants || invariantsFuncBody == nil {
		v.addFail("INVARIANT_MISMATCH", cp.relDir, "package caps is missing required invariants() function for %d manifest invariant(s)", len(v.manifest.Invariants))
	} else {
		v.verifyInvariantsFunc(cp, invariantsFuncBody, rtImport)
	}
	_, hasMainFlow := flows["main"]
	if !foundRunMain && !hasMainFlow {
		return
	}
	if !foundRunMain || runMainBody == nil {
		v.addFail("INVARIANT_MISMATCH", cp.relDir, "package caps is missing RunMain required to register manifest invariants")
		return
	}
	v.verifyRunMainSetInvariants(cp, runMainBody, rtImport)
}

func (v *verifier) verifyInvariantsFunc(cp *checkedPkg, body *ast.BlockStmt, rtImport string) {
	if len(body.List) != 1 {
		v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.invariants() must consist of a single return statement")
		return
	}
	ret, ok := body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.invariants() must return []rt.InvariantRule literal")
		return
	}
	sliceLit, ok := unwrapParens(ret.Results[0]).(*ast.CompositeLit)
	if !ok {
		v.addFail("INVARIANT_MISMATCH", v.locOf(ret.Results[0].Pos()), "caps.invariants() must return a composite literal slice")
		return
	}
	gotByName := make(map[string]manifestInvariant, len(sliceLit.Elts))
	for _, elt := range sliceLit.Elts {
		cl, ok := unwrapParens(elt).(*ast.CompositeLit)
		if !ok {
			v.addFail("INVARIANT_MISMATCH", v.locOf(elt.Pos()), "caps.invariants() element must be an rt.InvariantRule literal")
			continue
		}
		if tv, ok := cp.info.Types[cl]; !ok || !isNamedOrPtrType(tv.Type, rtImport, "InvariantRule") {
			v.addFail("INVARIANT_MISMATCH", v.locOf(cl.Pos()), "caps.invariants() element must have type rt.InvariantRule")
			continue
		}
		var inv manifestInvariant
		var hasName, hasExpr bool
		for _, field := range cl.Elts {
			kv, ok := field.(*ast.KeyValueExpr)
			if !ok {
				v.addFail("INVARIANT_MISMATCH", v.locOf(field.Pos()), "rt.InvariantRule literal must use keyed fields")
				continue
			}
			k, ok := kv.Key.(*ast.Ident)
			if !ok {
				continue
			}
			switch k.Name {
			case "Name":
				s, ok := stringLit(kv.Value)
				if !ok {
					v.addFail("INVARIANT_MISMATCH", v.locOf(kv.Value.Pos()), "InvariantRule.Name must be a string literal")
					continue
				}
				inv.Name = s
				hasName = true
			case "Expr":
				s, ok := stringLit(kv.Value)
				if !ok {
					v.addFail("INVARIANT_MISMATCH", v.locOf(kv.Value.Pos()), "InvariantRule.Expr must be a string literal")
					continue
				}
				inv.Expr = s
				hasExpr = true
			case "Schemas":
				ss, ok := stringSliceLit(kv.Value)
				if !ok {
					v.addFail("INVARIANT_MISMATCH", v.locOf(kv.Value.Pos()), "InvariantRule.Schemas must be a []string literal")
					continue
				}
				inv.Schemas = ss
			default:
				v.addFail("INVARIANT_MISMATCH", v.locOf(kv.Pos()), "unexpected InvariantRule field %q", k.Name)
			}
		}
		if !hasName || !hasExpr {
			v.addFail("INVARIANT_MISMATCH", v.locOf(cl.Pos()), "rt.InvariantRule literal must specify Name and Expr")
			continue
		}
		if _, dup := gotByName[inv.Name]; dup {
			v.addFail("INVARIANT_MISMATCH", v.locOf(cl.Pos()), "caps.invariants() declares duplicate invariant %q", inv.Name)
			continue
		}
		gotByName[inv.Name] = inv
	}
	wantByName := make(map[string]manifestInvariant, len(v.manifest.Invariants))
	for _, want := range v.manifest.Invariants {
		wantByName[want.Name] = want
		got, ok := gotByName[want.Name]
		if !ok {
			v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.invariants() omits manifest invariant %q", want.Name)
			continue
		}
		if got.Expr != want.Expr {
			v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.invariants() invariant %q expr mismatch: generated %q vs manifest %q", want.Name, got.Expr, want.Expr)
		}
		if !stringMultisetEqual(got.Schemas, want.Schemas) {
			v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.invariants() invariant %q schemas mismatch: generated %v vs manifest %v", want.Name, got.Schemas, want.Schemas)
		}
	}
	for name := range gotByName {
		if _, ok := wantByName[name]; !ok {
			v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.invariants() declares undeclared invariant %q", name)
		}
	}
}

func (v *verifier) verifyRunMainSetInvariants(cp *checkedPkg, body *ast.BlockStmt, rtImport string) {
	isTxMethodCall := func(call *ast.CallExpr, methodName string) bool {
		sel := unwrapCallFunSelector(call.Fun)
		if sel == nil {
			return false
		}
		fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func)
		if !ok || fnObj.Pkg() == nil || fnObj.Pkg().Path() != rtImport || fnObj.Name() != methodName {
			return false
		}
		recv := fnObj.Type().(*types.Signature).Recv()
		return recv != nil && isNamedOrPtrType(recv.Type(), rtImport, "Tx")
	}
	isCapsInvariantsCall := func(expr ast.Expr) bool {
		call, ok := unwrapParens(expr).(*ast.CallExpr)
		if !ok || len(call.Args) != 0 || call.Ellipsis.IsValid() {
			return false
		}
		id, ok := unwrapParens(call.Fun).(*ast.Ident)
		if !ok {
			return false
		}
		fnObj, ok := cp.info.Uses[id].(*types.Func)
		return ok && fnObj.Pkg() == cp.pkg && fnObj.Name() == "invariants"
	}

	// Count all SetInvariants calls anywhere in RunMain to block conditional/post-commit overrides.
	totalSetInvCalls := 0
	ast.Inspect(body, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok && isTxMethodCall(call, "SetInvariants") {
			totalSetInvCalls++
		}
		return true
	})
	if totalSetInvCalls == 0 {
		v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.RunMain must call wtx.SetInvariants(invariants()) before Commit()")
		return
	}
	if totalSetInvCalls > 1 {
		v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.RunMain must call wtx.SetInvariants exactly once (found %d calls)", totalSetInvCalls)
		return
	}

	// Require the sole SetInvariants(invariants()) call to be an unconditional top-level statement before Commit().
	setIdx := -1
	commitIdx := -1
	for i, st := range body.List {
		if es, ok := st.(*ast.ExprStmt); ok {
			if call, ok := unwrapParens(es.X).(*ast.CallExpr); ok && isTxMethodCall(call, "SetInvariants") {
				if len(call.Args) != 1 || call.Ellipsis.IsValid() || !isCapsInvariantsCall(call.Args[0]) {
					v.addFail("INVARIANT_MISMATCH", v.locOf(call.Pos()), "caps.RunMain must pass invariants() directly to wtx.SetInvariants(...)")
					return
				}
				setIdx = i
			}
		}
		if commitIdx < 0 {
			ast.Inspect(st, func(n ast.Node) bool {
				if call, ok := n.(*ast.CallExpr); ok && isTxMethodCall(call, "Commit") {
					commitIdx = i
					return false
				}
				return true
			})
		}
	}
	if setIdx < 0 {
		v.addFail("INVARIANT_MISMATCH", v.locOf(body.Pos()), "caps.RunMain must invoke wtx.SetInvariants(invariants()) unconditionally at top level")
		return
	}
	if commitIdx >= 0 && setIdx >= commitIdx {
		v.addFail("INVARIANT_MISMATCH", v.locOf(body.List[setIdx].Pos()), "caps.RunMain must invoke wtx.SetInvariants(invariants()) before wtx.Commit()")
	}
}

func (v *verifier) checkNoCapsGoto(body *ast.BlockStmt, ownerLabel string) {
	if body == nil {
		return
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if br, ok := n.(*ast.BranchStmt); ok && br.Tok == token.GOTO {
			v.addFail("FORBIDDEN_CAPS_SYNTAX", v.locOf(br.Pos()), "goto is forbidden inside %s", ownerLabel)
		}
		return true
	})
}

var capsAllowedRTSymbols = map[string]bool{
	"Ok":               true,
	"Err":              true,
	"None":             true,
	"Some":             true,
	"Float64Ptr":       true,
	"Int64Ptr":         true,
	"EncodeJSONString": true,
	"EncodeJSONFloat":  true,
	"KeyAllowed":       true,
	"ErrFieldMissing":  true,
	"JSONString":       true,
	"JSONNumber":       true,
	"JSONBool":         true,
	"JSONNull":         true,
	"JsonNode":         true,
	"JsonVal":          true,
	"JsonView":         true,
	"Result":           true,
	"Option":           true,
	"List":             true,
	"Map":              true,
	"Unit":             true,
	"SchemaSpec":       true,
	"SchemaRule":       true,
	"SchemaFieldRule":  true,
	"ConstraintRule":   true,
	"InvariantRule":    true,
}

var capsRunMainExtraRTFuncs = map[string]bool{
	"ParseRuntimeFlags": true,
	"ExitWithError":     true,
	"SetProgramArgs":    true,
	"NewTx":             true,
	"WriteFileAtomic":   true,
}

var capsAllowedKeepalives = map[string]map[string]bool{
	"errors":  {"Is": true},
	"math":    {"IsNaN": true},
	"strconv": {"ParseInt": true},
	"strings": {"Join": true},
}

func isAllowedCapsVarSpec(vs *ast.ValueSpec, info *types.Info) bool {
	if len(vs.Names) == 0 || len(vs.Names) != len(vs.Values) {
		return false
	}
	for i, name := range vs.Names {
		if name.Name != "_" {
			return false
		}
		sel, ok := unwrapParens(vs.Values[i]).(*ast.SelectorExpr)
		if !ok {
			return false
		}
		fn, ok := info.Uses[sel.Sel].(*types.Func)
		if !ok || fn.Pkg() == nil {
			return false
		}
		if sig, ok := fn.Type().(*types.Signature); !ok || sig.Recv() != nil {
			return false
		}
		if !capsAllowedKeepalives[fn.Pkg().Path()][fn.Name()] {
			return false
		}
	}
	return true
}

func unwrapCallFunSelector(fun ast.Expr) *ast.SelectorExpr {
	for {
		fun = unwrapParens(fun)
		switch x := fun.(type) {
		case *ast.IndexExpr:
			fun = x.X
		case *ast.IndexListExpr:
			fun = x.X
		case *ast.SelectorExpr:
			return x
		default:
			return nil
		}
	}
}

func collectDirectCallSelectors(body *ast.BlockStmt) map[*ast.SelectorExpr]*ast.CallExpr {
	out := make(map[*ast.SelectorExpr]*ast.CallExpr)
	ast.Inspect(body, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			if sel := unwrapCallFunSelector(call.Fun); sel != nil {
				out[sel] = call
			}
		}
		return true
	})
	return out
}

func findDisallowedCapType(t types.Type, pkg *types.Package, allowedCap string, seen map[types.Type]bool) (string, bool) {
	if t == nil {
		return "", false
	}
	t = types.Unalias(t)
	if seen[t] {
		return "", false
	}
	seen[t] = true
	switch u := t.(type) {
	case *types.Named:
		if u.Obj() != nil && u.Obj().Pkg() == pkg && strings.HasPrefix(u.Obj().Name(), "Cap_") {
			if allowedCap == "" || u.Obj().Name() != allowedCap {
				return u.Obj().Name(), true
			}
		}
		if ta := u.TypeArgs(); ta != nil {
			for i := 0; i < ta.Len(); i++ {
				if name, bad := findDisallowedCapType(ta.At(i), pkg, allowedCap, seen); bad {
					return name, true
				}
			}
		}
		if u.Obj() != nil && u.Obj().Pkg() == pkg {
			return findDisallowedCapType(u.Underlying(), pkg, allowedCap, seen)
		}
	case *types.Pointer:
		return findDisallowedCapType(u.Elem(), pkg, allowedCap, seen)
	case *types.Slice:
		return findDisallowedCapType(u.Elem(), pkg, allowedCap, seen)
	case *types.Array:
		return findDisallowedCapType(u.Elem(), pkg, allowedCap, seen)
	case *types.Map:
		if name, bad := findDisallowedCapType(u.Key(), pkg, allowedCap, seen); bad {
			return name, true
		}
		return findDisallowedCapType(u.Elem(), pkg, allowedCap, seen)
	case *types.Chan:
		return findDisallowedCapType(u.Elem(), pkg, allowedCap, seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if name, bad := findDisallowedCapType(u.Field(i).Type(), pkg, allowedCap, seen); bad {
				return name, true
			}
		}
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if name, bad := findDisallowedCapType(u.At(i).Type(), pkg, allowedCap, seen); bad {
				return name, true
			}
		}
	}
	return "", false
}

func (v *verifier) checkDisallowedCapInstantiation(cp *checkedPkg, body *ast.BlockStmt, ownerLabel, allowedCap string) {
	checkType := func(pos token.Pos, t types.Type) {
		if badName, bad := findDisallowedCapType(t, cp.pkg, allowedCap, make(map[types.Type]bool)); bad {
			if allowedCap != "" {
				v.addFail("CAP_ESCALATION", v.locOf(pos), "%s may only instantiate %s, not %s", ownerLabel, allowedCap, badName)
			} else {
				v.addFail("CAP_ESCALATION", v.locOf(pos), "%s instantiates unauthorized capability %s", ownerLabel, badName)
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.CompositeLit:
			if tv, ok := cp.info.Types[x]; ok {
				checkType(x.Pos(), tv.Type)
			}
		case *ast.ValueSpec:
			if x.Type != nil {
				checkType(x.Pos(), cp.info.TypeOf(x.Type))
			}
			for _, id := range x.Names {
				if obj := cp.info.Defs[id]; obj != nil {
					checkType(id.Pos(), obj.Type())
				}
			}
		case *ast.AssignStmt:
			if x.Tok == token.DEFINE {
				for _, lhs := range x.Lhs {
					if id, ok := unwrapParens(lhs).(*ast.Ident); ok {
						if obj := cp.info.Defs[id]; obj != nil {
							checkType(id.Pos(), obj.Type())
						}
					}
				}
			}
		case *ast.CallExpr:
			if bid, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
				if b, ok := cp.info.Uses[bid].(*types.Builtin); ok && (b.Name() == "new" || b.Name() == "make") {
					if tv, ok := cp.info.Types[x]; ok {
						checkType(x.Pos(), tv.Type)
					}
				}
			}
		}
		return true
	})
}

func (v *verifier) verifySchemasFunc(cp *checkedPkg, body *ast.BlockStmt, rtImport, sealedImport string, schemasByName map[string]manifestSchema, typesByName map[string]manifestType, validateSchemaFuncs map[string]*ast.FuncDecl, covered map[string]bool) {
	if body == nil {
		return
	}
	ast.Inspect(body, func(n ast.Node) bool {
		cl, ok := n.(*ast.CompositeLit)
		if !ok {
			return true
		}
		tv, ok := cp.info.Types[cl]
		if !ok || !isNamedOrPtrType(tv.Type, rtImport, "SchemaSpec") {
			return true
		}
		var name, file string
		var validateExpr, ruleExpr ast.Expr
		for _, elt := range cl.Elts {
			kv, ok := elt.(*ast.KeyValueExpr)
			if !ok {
				v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(elt.Pos()), "rt.SchemaSpec must use keyed fields")
				continue
			}
			k, ok := kv.Key.(*ast.Ident)
			if !ok {
				continue
			}
			switch k.Name {
			case "Name":
				s, ok := stringLit(kv.Value)
				if !ok {
					v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(kv.Value.Pos()), "SchemaSpec.Name must be a string literal")
					return false
				}
				name = s
			case "File":
				s, ok := stringLit(kv.Value)
				if !ok {
					v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(kv.Value.Pos()), "SchemaSpec.File must be a string literal")
					return false
				}
				file = s
			case "Validate":
				validateExpr = kv.Value
			case "Rule":
				ruleExpr = kv.Value
			default:
				v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(kv.Pos()), "unexpected SchemaSpec field %q", k.Name)
			}
		}
		sc, exists := schemasByName[name]
		if !exists {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(cl.Pos()), "caps.schemas declares unknown schema %q", name)
			return true
		}
		if sc.File != file {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(cl.Pos()), "schema %q file mismatch: generated %q vs manifest %q", name, file, sc.File)
			return true
		}
		if validateExpr == nil {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(cl.Pos()), "schema %q SchemaSpec omits required Validate callback", name)
		} else {
			vid, ok := unwrapParens(validateExpr).(*ast.Ident)
			fnObj, _ := cp.info.Uses[vid].(*types.Func)
			wantFn := "validateSchema_" + name
			if !ok || fnObj == nil || fnObj.Pkg() != cp.pkg || fnObj.Name() != wantFn {
				v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(validateExpr.Pos()), "schema %q SchemaSpec.Validate must reference caps.%s", name, wantFn)
			} else {
				v.verifySchemaValidateFunc(cp, validateSchemaFuncs[wantFn], sc, typesByName, rtImport, sealedImport)
			}
		}
		if ruleExpr == nil {
			v.addFail("SCHEMA_FILE_MISMATCH", v.locOf(cl.Pos()), "schema %q SchemaSpec omits required Rule definition", name)
		} else {
			v.verifySchemaRuleExpr(cp, ruleExpr, sc, typesByName, rtImport)
		}
		covered[name] = true
		return true
	})
}

func (v *verifier) checkNoDisallowedMintOrTx(cp *checkedPkg, body *ast.BlockStmt, fnName string, allowLifecycle bool) {
	if body == nil {
		return
	}
	mintImport := v.modPath + "/internal/sealed/internal/mint"
	sealedImport := v.modPath + "/internal/sealed"
	rtImport := v.modPath + "/rt"
	allowedRunMainTx := map[string]bool{
		"SetDryRunWriter": true,
		"SetPlanMetadata": true,
		"SetInvariants":   true,
		"Discard":         true,
		"Commit":          true,
		"WriteTrace":      true,
	}
	allowedCap := ""
	if allowLifecycle {
		allowedCap = "Cap_main"
	}
	v.checkDisallowedCapInstantiation(cp, body, "caps."+fnName, allowedCap)
	directCalls := collectDirectCallSelectors(body)

	ast.Inspect(body, func(n ast.Node) bool {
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
		_, isDirectCall := directCalls[sel]

		if ppath == mintImport {
			v.addFail("UNEXPECTED_MINT_CALL", v.locOf(sel.Pos()), "caps.%s must not reference mint.%s", fnName, oname)
			return true
		}
		if ppath == sealedImport && (strings.HasPrefix(oname, "MintTag_") || strings.HasPrefix(oname, "MintBoundTag_")) {
			v.addFail("UNEXPECTED_MINT_CALL", v.locOf(sel.Pos()), "caps.%s must not reference sealed.%s", fnName, oname)
			return true
		}
		if ppath == rtImport {
			if fnObj, isFn := obj.(*types.Func); isFn {
				if recv := fnObj.Type().(*types.Signature).Recv(); recv != nil {
					if isNamedOrPtrType(recv.Type(), rtImport, "Tx") {
						selInfo := cp.info.Selections[sel]
						isMethodVal := selInfo != nil && selInfo.Kind() == types.MethodVal
						if !allowLifecycle || !allowedRunMainTx[oname] || !isDirectCall || !isMethodVal {
							v.addFail("UNEXPECTED_TX_CALL", v.locOf(sel.Pos()), "caps.%s must not reference rt.Tx.%s", fnName, oname)
						}
					}
					return true
				}
				if capsRunMainExtraRTFuncs[oname] {
					if !allowLifecycle || !isDirectCall {
						v.addFail("UNEXPECTED_TX_CALL", v.locOf(sel.Pos()), "caps.%s must not reference rt.%s", fnName, oname)
					}
					return true
				}
				if !capsAllowedRTSymbols[oname] {
					v.addFail("CAP_VIOLATION", v.locOf(sel.Pos()), "caps.%s must not reference disallowed rt symbol rt.%s", fnName, oname)
				}
				return true
			}
			if !capsAllowedRTSymbols[oname] {
				v.addFail("CAP_VIOLATION", v.locOf(sel.Pos()), "caps.%s must not reference disallowed rt symbol rt.%s", fnName, oname)
			}
		}
		return true
	})
}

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
