package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

var sealedAllowedStdlibSymbols = map[string]map[string]bool{
	"fmt": {
		"Sprintf": true,
	},
	"math": {
		"IsNaN": true,
		"IsInf": true,
	},
	"strings": {
		"Contains":  true,
		"HasPrefix": true,
		"HasSuffix": true,
	},
	"regexp": {
		"Regexp":      true,
		"MatchString": true,
		"Copy":        true,
		"String":      true,
	},
}

var sealedAllowedRTSymbols = map[string]bool{
	"Result":             true,
	"Option":             true,
	"List":               true,
	"Map":                true,
	"Unit":               true,
	"Ok":                 true,
	"Err":                true,
	"ToString":           true,
	"RuneLen":            true,
	"CanonicalNamedKey":  true,
	"CanonicalStructKey": true,
}

func isAllowedSealedRegexpVarInit(expr ast.Expr, info *types.Info) bool {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return false
	}
	sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fn, ok := info.Uses[sel.Sel].(*types.Func)
	if !ok || fn.Pkg() == nil || fn.Pkg().Path() != "regexp" || fn.Name() != "MustCompile" {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() != nil {
		return false
	}
	_, okStr := stringLit(call.Args[0])
	return okStr
}

func isRegexpPtrType(t types.Type) bool {
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return false
	}
	return isNamedType(ptr.Elem(), "regexp", "Regexp")
}

func typeContainsInterface(t types.Type, seen map[types.Type]bool) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.(type) {
	case *types.Interface:
		return true
	case *types.Named:
		if ta := u.TypeArgs(); ta != nil {
			for i := 0; i < ta.Len(); i++ {
				if typeContainsInterface(ta.At(i), seen) {
					return true
				}
			}
		}
		return typeContainsInterface(u.Underlying(), seen)
	case *types.Pointer:
		return typeContainsInterface(u.Elem(), seen)
	case *types.Slice:
		return typeContainsInterface(u.Elem(), seen)
	case *types.Array:
		return typeContainsInterface(u.Elem(), seen)
	case *types.Map:
		return typeContainsInterface(u.Key(), seen) || typeContainsInterface(u.Elem(), seen)
	case *types.Chan:
		return typeContainsInterface(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if typeContainsInterface(u.Field(i).Type(), seen) {
				return true
			}
		}
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if typeContainsInterface(u.At(i).Type(), seen) {
				return true
			}
		}
	case *types.Signature:
		return typeContainsInterface(u.Params(), seen) || typeContainsInterface(u.Results(), seen)
	}
	return false
}

func (v *verifier) verifySealed(cp *checkedPkg) {
	rtImport := v.modPath + "/rt"
	mintImport := v.modPath + "/internal/sealed/internal/mint"

	opaquePkgs := make(map[string]bool)
	declaredOpaqueTypes := make(map[string]map[string]bool)
	declaredOpaqueMethods := make(map[string]map[string]bool)
	allowedTypes := make(map[string]bool)
	allowedFuncs := make(map[string]bool)
	allowedMethods := make(map[string]map[string]bool)
	addMethod := func(recv, m string) {
		if allowedMethods[recv] == nil {
			allowedMethods[recv] = make(map[string]bool)
		}
		allowedMethods[recv][m] = true
	}

	manifestTypeMap := make(map[string]manifestType, len(v.manifest.Types))
	for _, t := range v.manifest.Types {
		manifestTypeMap[t.Name] = t
		gn := "Probatio_" + t.Name
		allowedTypes[gn] = true
		allowedFuncs["Parse_"+t.Name] = true
		allowedFuncs["Must_"+t.Name] = true
		addMethod(gn, "Value")
		addMethod(gn, "String")
		addMethod(gn, "TagKey")
	}
	for _, s := range v.manifest.Structs {
		gn := "Probatio_" + s.Name
		allowedTypes[gn] = true
		allowedFuncs["New_"+gn] = true
		addMethod(gn, "String")
		addMethod(gn, "TagKey")
		for _, f := range s.Fields {
			addMethod(gn, "Get_"+f.Name)
			addMethod(gn, "With_"+f.Name)
		}
	}
	for _, ot := range v.manifest.OpaqueTypes {
		gn := "Probatio_" + ot.Name
		allowedTypes[gn] = true
		allowedFuncs["Wrap_"+ot.Name] = true
		allowedFuncs["Unwrap_"+ot.Name] = true
		addMethod(gn, "TagKey")
		full := ot.GoPkg + "." + ot.GoType
		if ot.IsPointer {
			allowedFuncs["clone_"+ot.Name] = true
			if full == "math/big.Int" || full == "math/big.Rat" {
				for _, m := range []string{"Add", "Sub", "Mul", "Cmp", "String"} {
					addMethod(gn, m)
				}
				if full == "math/big.Rat" {
					addMethod(gn, "RatString")
					addMethod(gn, "Quo")
				}
			}
		}
		if ot.GoPkg != "" && !isForbiddenOpaquePkg(ot.GoPkg) {
			opaquePkgs[ot.GoPkg] = true
			if declaredOpaqueTypes[ot.GoPkg] == nil {
				declaredOpaqueTypes[ot.GoPkg] = make(map[string]bool)
			}
			declaredOpaqueTypes[ot.GoPkg][ot.GoType] = true
			if ot.GoPkg == "math/big" {
				declaredOpaqueMethods["math/big"] = map[string]bool{
					"Set":       true,
					"Add":       true,
					"Sub":       true,
					"Mul":       true,
					"Quo":       true,
					"Sign":      true,
					"Cmp":       true,
					"String":    true,
					"RatString": true,
					"Text":      true,
					"Prec":      true,
					"Mode":      true,
				}
			}
		}
	}
	for _, tag := range v.manifest.Tags {
		base := tagBaseName(tag)
		tn := "Tag_" + base
		allowedTypes[tn] = true
		allowedFuncs["MintTag_"+base] = true
		allowedFuncs["MintBoundTag_"+base] = true
		allowedFuncs["ZeroTag_"+base] = true
		addMethod(tn, "ID")
		addMethod(tn, "AssertValid")
		addMethod(tn, "AssertBound")
		addMethod(tn, "AssertFresh")
	}

	declaredTagTypes := make(map[string]bool)
	assertValidMethods := make(map[string]*ast.FuncDecl)
	assertBoundMethods := make(map[string]*ast.FuncDecl)
	assertFreshMethods := make(map[string]*ast.FuncDecl)
	regexpPats := make(map[*types.Var]string)
	parseFuncs := make(map[string]*ast.FuncDecl)
	mustFuncs := make(map[string]*ast.FuncDecl)
	var widenFuncs []*ast.FuncDecl
	valueMethods := make(map[string]*ast.FuncDecl)
	cloneFuncs := make(map[string]*ast.FuncDecl)

	for _, f := range cp.files {
		for _, imp := range f.Imports {
			if imp.Name != nil && imp.Name.Name == "_" {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package sealed must not use blank import %s", imp.Path.Value)
				continue
			}
			ipath, _ := strconv.Unquote(imp.Path.Value)
			if ipath == rtImport || ipath == mintImport || sealedAllowedStdlib[ipath] || opaquePkgs[ipath] {
				continue
			}
			v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package sealed must not import %q", ipath)
		}
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				switch d.Tok {
				case token.CONST:
					v.addFail("FORBIDDEN_SEALED_DECL", v.locOf(d.Pos()), "package sealed must not declare package-level constants")
				case token.VAR:
					for _, spec := range d.Specs {
						vs := spec.(*ast.ValueSpec)
						for i, name := range vs.Names {
							if name.IsExported() {
								v.addFail("EXPORTED_VAR", v.locOf(name.Pos()), "package sealed must not export variable %q", name.Name)
							}
							if i >= len(vs.Values) {
								v.addFail("FORBIDDEN_VAR_INIT", v.locOf(name.Pos()), "package sealed variable %q must be initialized with regexp.MustCompile(<string literal>)", name.Name)
								continue
							}
							if !isAllowedSealedRegexpVarInit(vs.Values[i], cp.info) {
								v.addFail("FORBIDDEN_VAR_INIT", v.locOf(vs.Values[i].Pos()), "package sealed allows only regexp.MustCompile(<string literal>) in package-level var initializers")
							} else if pat, okPat := extractSealedRegexpPattern(vs.Values[i]); okPat {
								if vr, okVar := cp.info.Defs[name].(*types.Var); okVar {
									regexpPats[vr] = pat
								}
							}
							if !name.IsExported() && !strings.HasPrefix(name.Name, "wre_") && !strings.HasPrefix(name.Name, "re_") {
								v.addFail("FORBIDDEN_VAR_INIT", v.locOf(name.Pos()), "package sealed variable %q must have prefix wre_ or re_", name.Name)
							}
							if obj := cp.info.Defs[name]; obj != nil && !isRegexpPtrType(obj.Type()) {
								v.addFail("FORBIDDEN_VAR_INIT", v.locOf(name.Pos()), "package sealed variable %q must have type *regexp.Regexp", name.Name)
							}
						}
					}
				case token.TYPE:
					for _, spec := range d.Specs {
						ts := spec.(*ast.TypeSpec)
						if ts.Assign.IsValid() {
							v.addFail("INVALID_SEALED_TYPE", v.locOf(ts.Pos()), "package sealed must not declare type alias %q", ts.Name.Name)
							continue
						}
						if ts.TypeParams != nil && ts.TypeParams.NumFields() > 0 {
							v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(ts.Pos()), "package sealed must not declare generic type %q", ts.Name.Name)
							continue
						}
						if _, isIface := ts.Type.(*ast.InterfaceType); isIface {
							v.addFail("INVALID_SEALED_TYPE", v.locOf(ts.Pos()), "package sealed must not declare interface type %q", ts.Name.Name)
							continue
						}
						if !allowedTypes[ts.Name.Name] {
							v.addFail("FORBIDDEN_SEALED_DECL", v.locOf(ts.Pos()), "undeclared type sealed.%s is forbidden", ts.Name.Name)
						}
						st, ok := ts.Type.(*ast.StructType)
						if !ok {
							v.addFail("INVALID_SEALED_TYPE", v.locOf(ts.Pos()), "sealed.%s must be a struct wrapper", ts.Name.Name)
							continue
						}
						checkNoExportedFields(v, "sealed."+ts.Name.Name, st, ts.Pos())
						if tnObj, ok := cp.info.Defs[ts.Name].(*types.TypeName); ok {
							if ust, ok := tnObj.Type().Underlying().(*types.Struct); ok {
								for i := 0; i < ust.NumFields(); i++ {
									if typeContainsInterface(ust.Field(i).Type(), make(map[types.Type]bool)) {
										v.addFail("INVALID_SEALED_TYPE", v.locOf(ts.Pos()), "sealed.%s field %q must not contain an interface type", ts.Name.Name, ust.Field(i).Name())
									}
								}
							}
						}
						if strings.HasPrefix(ts.Name.Name, "Tag_") {
							declaredTagTypes[ts.Name.Name] = true
							if countUnexportedFields(st) < 1 {
								v.addFail("INVALID_SEALED_TYPE", v.locOf(ts.Pos()), "sealed.%s must declare at least one unexported field", ts.Name.Name)
							}
						}
					}
				}
			case *ast.FuncDecl:
				if hasGenericTypeParams(d, cp.info) {
					v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(d.Pos()), "package sealed must not declare generic function %q", d.Name.Name)
				}
				if d.Recv == nil && d.Name.Name == "init" {
					v.addFail("FORBIDDEN_INIT", v.locOf(d.Pos()), "package sealed must not declare init()")
					continue
				}
				isMintFunc := false
				isZeroTagFunc := false
				allowedTagLitBase := ""
				if d.Recv != nil {
					rn := receiverTypeName(d.Recv)
					if len(d.Recv.List) != 1 {
						v.addFail("INVALID_SEALED_TYPE", v.locOf(d.Pos()), "sealed method %s must have a single value receiver", d.Name.Name)
					} else if _, isVal := d.Recv.List[0].Type.(*ast.Ident); !isVal {
						v.addFail("INVALID_SEALED_TYPE", v.locOf(d.Pos()), "sealed method %s.%s must use a non-pointer value receiver", rn, d.Name.Name)
					}
					if !allowedMethods[rn][d.Name.Name] {
						v.addFail("FORBIDDEN_SEALED_DECL", v.locOf(d.Pos()), "undeclared method sealed.%s.%s is forbidden", rn, d.Name.Name)
					}
					if strings.HasPrefix(rn, "Tag_") {
						switch d.Name.Name {
						case "AssertValid":
							assertValidMethods[rn] = d
						case "AssertBound":
							assertBoundMethods[rn] = d
						case "AssertFresh":
							assertFreshMethods[rn] = d
						}
					} else if strings.HasPrefix(rn, "Probatio_") && d.Name.Name == "Value" {
						valueMethods[rn] = d
					}
				} else {
					if strings.HasPrefix(d.Name.Name, "Widen_") {
						widenFuncs = append(widenFuncs, d)
					} else if !allowedFuncs[d.Name.Name] {
						v.addFail("FORBIDDEN_SEALED_DECL", v.locOf(d.Pos()), "undeclared function sealed.%s is forbidden", d.Name.Name)
					}
					switch {
					case strings.HasPrefix(d.Name.Name, "Parse_"):
						parseFuncs[d.Name.Name] = d
					case strings.HasPrefix(d.Name.Name, "Must_"):
						mustFuncs[d.Name.Name] = d
					case strings.HasPrefix(d.Name.Name, "clone_"):
						cloneFuncs[d.Name.Name] = d
					case strings.HasPrefix(d.Name.Name, "MintTag_"):
						isMintFunc = true
						allowedTagLitBase = strings.TrimPrefix(d.Name.Name, "MintTag_")
					case strings.HasPrefix(d.Name.Name, "MintBoundTag_"):
						isMintFunc = true
						allowedTagLitBase = strings.TrimPrefix(d.Name.Name, "MintBoundTag_")
					case strings.HasPrefix(d.Name.Name, "ZeroTag_"):
						isZeroTagFunc = true
						allowedTagLitBase = strings.TrimPrefix(d.Name.Name, "ZeroTag_")
					}
				}
				obj, _ := cp.info.Defs[d.Name].(*types.Func)
				if obj != nil {
					sig := obj.Type().(*types.Signature)
					if typeContainsInterface(sig, make(map[types.Type]bool)) {
						v.addFail("INVALID_SEALED_TYPE", v.locOf(d.Pos()), "sealed declaration %q must not use interface types in its signature", d.Name.Name)
					}
					if d.Name.IsExported() {
						if sigParamsCanLeakTag(sig, cp.importPath, "Tag_") {
							v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "exported function sealed.%s has parameter capable of leaking a proof tag or interface", d.Name.Name)
						} else if sigReturnsNamedPrefix(sig, cp.importPath, "Tag_") {
							if d.Recv != nil {
								v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "exported method sealed.%s.%s must not return a proof tag or interface", receiverTypeName(d.Recv), d.Name.Name)
							} else if isZeroTagFunc {
								if sig.Results().Len() != 1 || !isExactTagType(sig.Results().At(0).Type(), cp.importPath, "Tag_"+allowedTagLitBase) || !returnsEmptyTagLiteral(d.Body, allowedTagLitBase) {
									v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "sealed.%s must return only an empty zero-value Tag_%s struct", d.Name.Name, allowedTagLitBase)
								}
							} else if !isMintFunc {
								v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "exported function sealed.%s must not expose proof tag or interface type", d.Name.Name)
							} else if sig.Results().Len() != 1 {
								v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "sealed.%s must return a single Tag_* struct", d.Name.Name)
							} else if retBase, ok := exactTagBase(sig.Results().At(0).Type(), cp.importPath); !ok || retBase != allowedTagLitBase {
								v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "sealed.%s must return direct Tag_%s struct value", d.Name.Name, allowedTagLitBase)
							} else if sig.Params().Len() < 1 || !isNamedType(sig.Params().At(0).Type(), mintImport, "Token") {
								v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "sealed.%s returns a proof tag without requiring mint.Token", d.Name.Name)
							} else {
								tokObj := cp.info.Defs[firstParamIdent(d.Type.Params)]
								if !hasLeadingMintTokenGuard(d.Body, cp.info, tokObj) {
									v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(d.Pos()), "sealed.%s must begin with `if !tok.Valid() { panic(...) }` before minting", d.Name.Name)
								}
								if !isValidMintScopePropagation(d, cp.info, strings.HasPrefix(d.Name.Name, "MintBoundTag_")) {
									v.addFail("INVALID_SEALED_TAG", v.locOf(d.Pos()), "sealed.%s must accept variadic `scope ...string` and store scope[0] cleanly in the returned Tag_* struct", d.Name.Name)
								}
							}
						}
					}
				}
				v.auditSealedFuncBody(cp, d, isMintFunc, isZeroTagFunc, allowedTagLitBase, rtImport, mintImport, opaquePkgs, declaredOpaqueTypes, declaredOpaqueMethods)
			}
		}
	}

	for _, t := range v.manifest.Types {
		tn, ok := cp.pkg.Scope().Lookup("Probatio_" + t.Name).(*types.TypeName)
		if !ok {
			v.addFail("MISSING_SEALED_TYPE", cp.relDir, "missing sealed wrapper Probatio_%s", t.Name)
			continue
		}
		if _, ok := tn.Type().Underlying().(*types.Struct); !ok {
			v.addFail("INVALID_SEALED_TYPE", cp.relDir, "Probatio_%s must be a struct", t.Name)
		}
		if fn, ok := cp.pkg.Scope().Lookup("Parse_" + t.Name).(*types.Func); !ok {
			v.addFail("MISSING_PARSER", cp.relDir, "missing sealed.Parse_%s constructor", t.Name)
		} else {
			sig := fn.Type().(*types.Signature)
			if sig.Results().Len() != 1 || !isNamedType(sig.Results().At(0).Type(), rtImport, "Result") {
				v.addFail("INVALID_PARSER", cp.relDir, "sealed.Parse_%s must return rt.Result", t.Name)
			}
		}
		v.verifySealedValueMethod(cp, valueMethods["Probatio_"+t.Name], t)
		v.verifySealedParseFunc(cp, parseFuncs["Parse_"+t.Name], t, regexpPats, rtImport)
		v.verifySealedMustFunc(cp, mustFuncs["Must_"+t.Name], t)
	}
	for _, wf := range widenFuncs {
		v.verifySealedWidenFunc(cp, wf, manifestTypeMap)
	}
	for _, s := range v.manifest.Structs {
		if _, ok := cp.pkg.Scope().Lookup("Probatio_" + s.Name).(*types.TypeName); !ok {
			v.addFail("MISSING_SEALED_TYPE", cp.relDir, "missing sealed struct wrapper Probatio_%s", s.Name)
		}
	}
	for _, ot := range v.manifest.OpaqueTypes {
		if isForbiddenOpaquePkg(ot.GoPkg) {
			v.addFail("FORBIDDEN_IMPORT", cp.relDir, "opaque type %s references forbidden Go package %q", ot.Name, ot.GoPkg)
		}
		if ot.IsPointer && !isCloneableOpaquePtr(ot.GoPkg, ot.GoType) {
			v.addFail("UNSAFE_OPAQUE_PTR", cp.relDir, "pointer opaque type %s (*%s.%s) lacks verified deep-copy clone semantics", ot.Name, ot.GoPkg, ot.GoType)
		} else if !ot.IsPointer && !isAllowedImmutableOpaqueValue(ot.GoPkg, ot.GoType) {
			v.addFail("UNSAFE_OPAQUE_MUTABLE", cp.relDir, "non-pointer opaque type %s (%s.%s) is outside verified immutable value allowlist", ot.Name, ot.GoPkg, ot.GoType)
		}
		tn, ok := cp.pkg.Scope().Lookup("Probatio_" + ot.Name).(*types.TypeName)
		if !ok {
			v.addFail("MISSING_SEALED_TYPE", cp.relDir, "missing sealed opaque wrapper Probatio_%s", ot.Name)
			continue
		}
		st, ok := tn.Type().Underlying().(*types.Struct)
		if !ok || st.NumFields() < 1 {
			v.addFail("INVALID_SEALED_TYPE", cp.relDir, "Probatio_%s must be a struct with unexported backing field", ot.Name)
		}
		if ot.IsPointer {
			v.verifySealedCloneFunc(cp, cloneFuncs["clone_"+ot.Name], ot)
		}
	}
	for _, tag := range v.manifest.Tags {
		base := tagBaseName(tag)
		tn := "Tag_" + base
		if _, ok := cp.pkg.Scope().Lookup(tn).(*types.TypeName); !ok {
			v.addFail("MISSING_SEALED_TAG", cp.relDir, "missing sealed tag type %s", tn)
			continue
		}
		declaredTagTypes[tn] = true
	}
	for tn := range declaredTagTypes {
		if !isValidTagAssertValid(assertValidMethods[tn], cp.info) {
			v.addFail("INVALID_SEALED_TAG", cp.relDir, "sealed.%s.AssertValid() must guard `if !t.ok { panic(...) }`", tn)
		}
		if !isValidTagAssertBound(assertBoundMethods[tn], cp.info) {
			v.addFail("INVALID_SEALED_TAG", cp.relDir, "sealed.%s.AssertBound(expected string) must guard !t.ok and t.bound != expected with panic(...)", tn)
		}
		if !isValidTagAssertFresh(assertFreshMethods[tn], cp.info) {
			v.addFail("INVALID_SEALED_TAG", cp.relDir, "sealed.%s.AssertFresh(check func(string) bool) must guard !t.ok and non-empty stale/nil-checked t.scope with panic(...)", tn)
		}
	}
}

func (v *verifier) auditSealedFuncBody(
	cp *checkedPkg,
	d *ast.FuncDecl,
	isMintFunc bool,
	isZeroTagFunc bool,
	allowedTagLitBase string,
	rtImport string,
	mintImport string,
	opaquePkgs map[string]bool,
	declaredOpaqueTypes map[string]map[string]bool,
	declaredOpaqueMethods map[string]map[string]bool,
) {
	if d.Body == nil {
		v.addFail("FORBIDDEN_SEALED_DECL", v.locOf(d.Pos()), "sealed declaration %q must have a body", d.Name.Name)
		return
	}
	ast.Inspect(d.Body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch node := n.(type) {
		case *ast.GoStmt, *ast.DeferStmt, *ast.SendStmt, *ast.SelectStmt, *ast.ChanType, *ast.TypeSwitchStmt, *ast.TypeAssertExpr, *ast.FuncLit, *ast.InterfaceType:
			v.addFail("FORBIDDEN_SEALED_SYNTAX", v.locOf(node.Pos()), "disallowed syntax %T inside sealed.%s", node, d.Name.Name)
		case *ast.BranchStmt:
			if node.Tok == token.GOTO {
				v.addFail("FORBIDDEN_SEALED_SYNTAX", v.locOf(node.Pos()), "goto is forbidden inside sealed.%s", d.Name.Name)
			}
		case *ast.TypeSpec:
			v.addFail("FORBIDDEN_SEALED_DECL", v.locOf(node.Pos()), "local type declaration %q is forbidden inside sealed.%s", node.Name.Name, d.Name.Name)
		case *ast.ValueSpec:
			for _, name := range node.Names {
				if obj := cp.info.Defs[name]; obj != nil && typeContainsInterface(obj.Type(), make(map[types.Type]bool)) {
					v.addFail("FORBIDDEN_SEALED_SYNTAX", v.locOf(name.Pos()), "local variable %q in sealed.%s must not contain an interface type", name.Name, d.Name.Name)
				}
			}
		case *ast.AssignStmt:
			if node.Tok == token.DEFINE {
				for _, lhs := range node.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						if obj := cp.info.Defs[id]; obj != nil && typeContainsInterface(obj.Type(), make(map[types.Type]bool)) {
							v.addFail("FORBIDDEN_SEALED_SYNTAX", v.locOf(id.Pos()), "local variable %q in sealed.%s must not contain an interface type", id.Name, d.Name.Name)
						}
					}
				}
			}
		case *ast.CompositeLit:
			if tv, ok := cp.info.Types[node]; ok && typeContainsNamedKinds(tv.Type, cp.importPath, "", false, true, false, make(map[types.Type]bool)) {
				base, isExact := exactTagBase(tv.Type, cp.importPath)
				if !isExact || (!isMintFunc && !isZeroTagFunc) || base != allowedTagLitBase {
					v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(node.Pos()), "unauthorized Tag_* composite literal %s inside sealed.%s", tv.Type, d.Name.Name)
				}
			}
		case *ast.CallExpr:
			if (isBuiltinCallNamed(node, cp.info, "new") || isBuiltinCallNamed(node, cp.info, "make")) && len(node.Args) >= 1 {
				if tv, ok := cp.info.Types[node]; ok && typeContainsNamedKinds(tv.Type, cp.importPath, "", false, true, false, make(map[types.Type]bool)) {
					v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(node.Pos()), "unauthorized tag allocation %s inside sealed.%s", tv.Type, d.Name.Name)
				}
			}
		case *ast.Ident:
			obj := cp.info.Uses[node]
			if obj == nil {
				return true
			}
			if bi, ok := obj.(*types.Builtin); ok && bi.Name() == "recover" {
				v.addFail("FORBIDDEN_SEALED_CALL", v.locOf(node.Pos()), "recover() is forbidden inside sealed.%s", d.Name.Name)
			}
			if fn, ok := obj.(*types.Func); ok && fn.Pkg() == cp.pkg {
				if strings.HasPrefix(fn.Name(), "MintTag_") || strings.HasPrefix(fn.Name(), "MintBoundTag_") {
					v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(node.Pos()), "sealed.%s must not reference sealed.%s", d.Name.Name, fn.Name())
				}
			}
		case *ast.SelectorExpr:
			obj := cp.info.Uses[node.Sel]
			if obj == nil {
				return true
			}
			if vr, isVar := obj.(*types.Var); isVar && vr.IsField() {
				return true
			}
			if obj.Pkg() == nil {
				v.addFail("FORBIDDEN_SEALED_CALL", v.locOf(node.Pos()), "disallowed selector %q inside sealed.%s", node.Sel.Name, d.Name.Name)
				return true
			}
			pp := obj.Pkg().Path()
			oname := obj.Name()
			if pp == cp.importPath {
				if strings.HasPrefix(oname, "MintTag_") || strings.HasPrefix(oname, "MintBoundTag_") {
					v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(node.Pos()), "sealed.%s must not reference sealed.%s", d.Name.Name, oname)
				}
				return true
			}
			if pp == mintImport {
				if isMintFunc && (oname == "Token" || oname == "Valid") {
					return true
				}
				v.addFail("UNAUTHENTICATED_TAG_MINT", v.locOf(node.Pos()), "sealed.%s must not reference mint.%s", d.Name.Name, oname)
				return true
			}
			if pp == rtImport {
				if !sealedAllowedRTSymbols[oname] {
					v.addFail("FORBIDDEN_SEALED_CALL", v.locOf(node.Pos()), "sealed.%s must not reference disallowed runtime symbol rt.%s", d.Name.Name, oname)
				}
				return true
			}
			if syms, isStd := sealedAllowedStdlibSymbols[pp]; isStd {
				if syms[oname] || (declaredOpaqueTypes[pp] != nil && declaredOpaqueTypes[pp][oname]) {
					return true
				}
				v.addFail("FORBIDDEN_SEALED_CALL", v.locOf(node.Pos()), "sealed.%s must not reference disallowed stdlib symbol %s.%s", d.Name.Name, pp, oname)
				return true
			}
			if opaquePkgs[pp] {
				if (declaredOpaqueTypes[pp] != nil && declaredOpaqueTypes[pp][oname]) ||
					(declaredOpaqueMethods[pp] != nil && declaredOpaqueMethods[pp][oname]) {
					return true
				}
			}
			v.addFail("FORBIDDEN_SEALED_CALL", v.locOf(node.Pos()), "sealed.%s must not reference %s.%s", d.Name.Name, pp, oname)
		}
		return true
	})
}
