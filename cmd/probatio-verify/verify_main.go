package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"strconv"
	"strings"
)

func (v *verifier) verifyMain(cp *checkedPkg) {
	rtImport := v.modPath + "/rt"
	sealedImport := v.modPath + "/internal/sealed"
	capsImport := v.modPath + "/internal/sealed/caps"
	mintImport := v.modPath + "/internal/sealed/internal/mint"

	pkgName := ""
	if cp.pkg != nil {
		pkgName = cp.pkg.Name()
	}
	hasWasmBridge := false
	hasFacade := false
	for _, fp := range cp.filePaths {
		switch filepath.Base(fp) {
		case "wasm_bridge.go":
			hasWasmBridge = true
		case "facade.go":
			hasFacade = true
		}
	}
	mode := "cli"
	if hasWasmBridge {
		mode = "wasm"
		if pkgName != "main" {
			v.addFail("INVALID_PACKAGE", cp.relDir, "WASM target root package must be package main (got %q)", pkgName)
		}
		if !hasFacade {
			v.addFail("MISSING_FACADE", cp.relDir, "WASM target requires facade.go")
		}
	} else if pkgName != "main" {
		mode = "lib"
		if !hasFacade {
			v.addFail("MISSING_FACADE", cp.relDir, "library target (package %s) requires facade.go", pkgName)
		}
	} else if hasFacade {
		v.addFail("UNEXPECTED_FILE", "facade.go", "facade.go is only permitted in library or WASM targets")
	}

	allowedImports := map[string]bool{
		rtImport:     true,
		sealedImport: true,
		capsImport:   true,
	}
	if mode == "cli" {
		allowedImports["os"] = true
	}
	externBySymbol := make(map[string][]manifestExtern)
	for _, ext := range v.manifest.Externs {
		allowedImports[ext.GoPkg] = true
		key := ext.GoPkg + "." + ext.GoSymbol
		externBySymbol[key] = append(externBySymbol[key], ext)
	}
	funcsByName := make(map[string]manifestFunc)
	for _, fn := range v.manifest.Funcs {
		funcsByName[fn.Name] = fn
	}
	typeBounds := buildManifestIntTypeBounds(v.manifest)
	globalConsts, globalBounds := v.evalGlobalConstBounds(cp, sealedImport, typeBounds)
	seenFuncs := make(map[string]bool)
	seenFacadeRun := false
	seenRegisterWasm := false
	var certifiedArithFuncs map[string]bool
	if v.arithCertPath != "" {
		certifiedArithFuncs = v.verifyArithCert(cp, v.manifestPath, v.arithCertPath, v.leanKernelPath)
	}

	expectedCoreFile := "main.go"
	if mode == "lib" {
		expectedCoreFile = pkgName + ".go"
	}

	for idx, f := range cp.files {
		baseName := ""
		if idx < len(cp.filePaths) {
			baseName = filepath.Base(cp.filePaths[idx])
		}
		if baseName == "facade.go" && (mode == "lib" || mode == "wasm") {
			if v.verifyFacadeFile(cp, f, funcsByName, rtImport, sealedImport, capsImport, mintImport) {
				seenFacadeRun = true
			}
			continue
		}
		if baseName == "wasm_bridge.go" && mode == "wasm" {
			if v.verifyWasmBridgeFile(cp, f, funcsByName, rtImport, sealedImport, capsImport, mintImport) {
				seenRegisterWasm = true
			}
			continue
		}
		if mode != "cli" && baseName != expectedCoreFile {
			v.addFail("UNEXPECTED_FILE", baseName, "unexpected Go file %q in %s target root package (expected %q)", baseName, mode, expectedCoreFile)
		}

		for _, imp := range f.Imports {
			ipath, _ := strconv.Unquote(imp.Path.Value)
			if ipath == mintImport || strings.HasSuffix(ipath, "/mint") {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "root package must not import mint package %q", ipath)
				continue
			}
			if ipath != sealedImport && ipath != capsImport && ipath != rtImport && isForbiddenFFIPkg(ipath) {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "root package must not import %q", ipath)
				continue
			}
			if !allowedImports[ipath] {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "root package imports undeclared package %q", ipath)
			}
		}

		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				if d.Tok == token.TYPE {
					v.addFail("UNDECLARED_TYPE", v.locOf(d.Pos()), "root core file must not declare custom types")
					continue
				}
				if d.Tok == token.VAR || d.Tok == token.CONST {
					for _, spec := range d.Specs {
						vs := spec.(*ast.ValueSpec)
						for i, name := range vs.Names {
							if name.Name != "_" && !strings.HasPrefix(name.Name, "wc_") {
								v.addFail("UNDECLARED_GLOBAL", v.locOf(name.Pos()), "unexpected global binding %q in root package", name.Name)
							}
							if strings.HasPrefix(name.Name, "wc_") {
								if i >= len(vs.Values) {
									v.addFail("UNINITIALIZED_GLOBAL_CONST", v.locOf(name.Pos()), "global constant %q must have an explicit initializer", name.Name)
								}
								if obj := cp.info.Defs[name]; obj != nil && typeContainsPrivileged(obj.Type(), sealedImport, capsImport) {
									v.addFail("FORBIDDEN_GLOBAL_TYPE", v.locOf(name.Pos()), "global constant %q must not store sealed tag, capability, or interface type (%s)", name.Name, obj.Type())
								}
							} else if i >= len(vs.Values) {
								if obj := cp.info.Defs[name]; obj != nil && typeContainsSealedOrCap(obj.Type(), sealedImport, capsImport) {
									v.addFail("FORGED_SEALED_LITERAL", v.locOf(name.Pos()), "uninitialized global %q of sealed/capability-containing type %s is forbidden in root package", name.Name, obj.Type())
								}
							}
						}
						for _, val := range vs.Values {
							initSpec := manifestFunc{Name: "<init>", Kind: "fn"}
							v.inspectExprOrBody(cp, val, initSpec, true, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
							v.checkNoGlobalConstMutation(cp, val, initSpec, globalConsts)
							v.auditRawInt64Arith(cp, val, initSpec, rtImport, sealedImport, typeBounds, globalBounds)
						}
					}
				}
			case *ast.FuncDecl:
				if hasGenericTypeParams(d, cp.info) {
					v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(d.Pos()), "root package must not declare generic function %q", d.Name.Name)
					continue
				}
				if d.Recv != nil {
					v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "root package must not declare methods (%s)", d.Name.Name)
					continue
				}
				if d.Name.Name == "init" {
					v.addFail("FORBIDDEN_INIT", v.locOf(d.Pos()), "root package must not declare init()")
					continue
				}
				if d.Name.Name == "main" {
					if mode == "lib" {
						v.addFail("INVALID_ENTRYPOINT", v.locOf(d.Pos()), "library package must not declare func main()")
						continue
					}
					seenFuncs["main_entry"] = true
					if mode == "wasm" {
						v.verifyWasmEntrypointMain(cp, d)
						continue
					}
					v.verifyEntrypointMain(cp, d, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
					entrySpec := manifestFunc{Name: "main", Kind: "flow"}
					v.checkNoGlobalConstMutation(cp, d.Body, entrySpec, globalConsts)
					v.auditRawInt64Arith(cp, d.Body, entrySpec, rtImport, sealedImport, typeBounds, globalBounds)
					continue
				}
				if !strings.HasPrefix(d.Name.Name, "wf_") {
					v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "unexpected function %q in root core file", d.Name.Name)
					continue
				}
				ireName := strings.TrimPrefix(d.Name.Name, "wf_")
				fspec, ok := funcsByName[ireName]
				if !ok {
					v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "function %q is not declared in manifest", d.Name.Name)
					continue
				}
				seenFuncs[ireName] = true
				v.verifyIREFunc(cp, d, fspec, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
				v.checkNoGlobalConstMutation(cp, d.Body, fspec, globalConsts)
				if certifiedArithFuncs != nil && certifiedArithFuncs[ireName] {
					v.auditUnsupportedSyntax(cp, d.Body)
				} else {
					v.auditRawInt64Arith(cp, d.Body, fspec, rtImport, sealedImport, typeBounds, globalBounds)
				}
			}
		}
	}

	for _, fn := range v.manifest.Funcs {
		if !seenFuncs[fn.Name] {
			v.addFail("MISSING_FUNCTION", cp.relDir, "manifest %s %q (wf_%s) is missing from root package", fn.Kind, fn.Name, fn.Name)
		}
	}
	_, hasMainFlow := funcsByName["main"]
	switch mode {
	case "cli":
		if hasMainFlow && !seenFuncs["main_entry"] {
			v.addFail("MISSING_FUNCTION", cp.relDir, "Go entrypoint func main() is missing")
		}
	case "lib":
		if hasMainFlow && !seenFacadeRun {
			v.addFail("MISSING_FUNCTION", cp.relDir, "library facade func Run(RunOptions) (RunResult, error) is missing for main flow")
		}
	case "wasm":
		if !seenFuncs["main_entry"] {
			v.addFail("MISSING_FUNCTION", cp.relDir, "WASM entrypoint func main() is missing")
		}
		if !seenRegisterWasm {
			v.addFail("MISSING_FUNCTION", cp.relDir, "WASM bridge func registerWasmExports() is missing")
		}
		if hasMainFlow && !seenFacadeRun {
			v.addFail("MISSING_FUNCTION", cp.relDir, "WASM facade func Run(RunOptions) (RunResult, error) is missing for main flow")
		}
	}
}

func isOSArgsTailSlice(e ast.Expr, info *types.Info) bool {
	se, ok := unwrapParens(e).(*ast.SliceExpr)
	if !ok || se.Slice3 || se.High != nil || se.Max != nil || se.Low == nil {
		return false
	}
	sel, ok := unwrapParens(se.X).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	obj := info.Uses[sel.Sel]
	if obj == nil || obj.Pkg() == nil || obj.Pkg().Path() != "os" || obj.Name() != "Args" {
		return false
	}
	lit, ok := unwrapParens(se.Low).(*ast.BasicLit)
	return ok && lit.Kind == token.INT && lit.Value == "1"
}

func isDirectWFMainCall(e ast.Expr, cp *checkedPkg, wcapObj types.Object) bool {
	ce, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || ce.Ellipsis.IsValid() || len(ce.Args) != 1 {
		return false
	}
	fid, ok := unwrapParens(ce.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	fnObj, ok := cp.info.Uses[fid].(*types.Func)
	if !ok || fnObj.Pkg() != cp.pkg || fnObj.Name() != "wf_main" {
		return false
	}
	aid, ok := unwrapParens(ce.Args[0]).(*ast.Ident)
	return ok && cp.info.Uses[aid] == wcapObj
}

func isRTOkUnitCall(e ast.Expr, info *types.Info, rtImport string) bool {
	ce, ok := unwrapParens(e).(*ast.CallExpr)
	if !ok || !isDirectRTFuncCall(ce, info, rtImport, "Ok") || len(ce.Args) != 1 {
		return false
	}
	cl, ok := unwrapParens(ce.Args[0]).(*ast.CompositeLit)
	if !ok || len(cl.Elts) != 0 {
		return false
	}
	tv, ok := info.Types[cl]
	return ok && isNamedType(tv.Type, rtImport, "Unit")
}

func isValidRunMainCallbackBody(body *ast.BlockStmt, cp *checkedPkg, wcapObj types.Object, rtImport string) bool {
	if body == nil {
		return false
	}
	switch len(body.List) {
	case 1:
		ret, ok := body.List[0].(*ast.ReturnStmt)
		return ok && len(ret.Results) == 1 && isDirectWFMainCall(ret.Results[0], cp, wcapObj)
	case 2:
		as, ok := body.List[0].(*ast.AssignStmt)
		ret, ok2 := body.List[1].(*ast.ReturnStmt)
		if !ok || !ok2 || len(as.Rhs) != 1 || len(as.Lhs) < 1 || len(ret.Results) != 1 {
			return false
		}
		if !isDirectWFMainCall(as.Rhs[0], cp, wcapObj) {
			return false
		}
		for i := 1; i < len(as.Lhs); i++ {
			id, ok := as.Lhs[i].(*ast.Ident)
			if !ok || id.Name != "_" {
				return false
			}
		}
		first, ok := as.Lhs[0].(*ast.Ident)
		if !ok {
			return false
		}
		if first.Name == "_" {
			return as.Tok == token.ASSIGN && isRTOkUnitCall(ret.Results[0], cp.info, rtImport)
		}
		resObj := cp.info.Defs[first]
		if resObj == nil || as.Tok != token.DEFINE {
			return false
		}
		rid, ok := unwrapParens(ret.Results[0]).(*ast.Ident)
		return ok && cp.info.Uses[rid] == resObj
	default:
		return false
	}
}

func (v *verifier) verifyEntrypointMain(cp *checkedPkg, d *ast.FuncDecl, rtImport, sealedImport, capsImport string, externBySymbol map[string][]manifestExtern, funcsByName map[string]manifestFunc) {
	loc := v.locOf(d.Pos())
	if d.Body == nil || (d.Type.Params != nil && d.Type.Params.NumFields() != 0) || (d.Type.Results != nil && d.Type.Results.NumFields() != 0) {
		v.addFail("INVALID_ENTRYPOINT", loc, "func main() must have signature func main() with a non-empty body")
		return
	}
	_, hasMainFlow := funcsByName["main"]
	entrySpec := manifestFunc{Name: "main", Kind: "flow"}
	if !hasMainFlow {
		if len(d.Body.List) == 1 {
			if es, ok := d.Body.List[0].(*ast.ExprStmt); ok {
				if ce, ok := unwrapParens(es.X).(*ast.CallExpr); ok && isDirectRTFuncCall(ce, cp.info, rtImport, "ExitWithError") && len(ce.Args) == 1 {
					if _, isStr := stringLit(ce.Args[0]); isStr {
						return
					}
				}
			}
		}
		v.addFail("INVALID_ENTRYPOINT", loc, "func main() without a declared main flow must contain only rt.ExitWithError(<string literal>)")
		return
	}
	if len(d.Body.List) != 1 {
		v.addFail("INVALID_ENTRYPOINT", loc, "func main() must contain only a single caps.RunMain(...) statement")
		for _, st := range d.Body.List {
			v.inspectExprOrBody(cp, st, entrySpec, false, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
		}
		return
	}
	es, ok := d.Body.List[0].(*ast.ExprStmt)
	if !ok {
		v.addFail("INVALID_ENTRYPOINT", loc, "func main() must contain only a single caps.RunMain(...) call expression")
		v.inspectExprOrBody(cp, d.Body, entrySpec, false, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
		return
	}
	ce, ok := unwrapParens(es.X).(*ast.CallExpr)
	if !ok || ce.Ellipsis.IsValid() || len(ce.Args) != 2 {
		v.addFail("INVALID_ENTRYPOINT", loc, "func main() must invoke caps.RunMain(os.Args[1:], func(wcap caps.Cap_main) rt.Result[rt.Unit] { ... })")
		return
	}
	sel, ok := unwrapParens(ce.Fun).(*ast.SelectorExpr)
	fnObj := types.Object(nil)
	if ok {
		fnObj = cp.info.Uses[sel.Sel]
	}
	if fnObj == nil || fnObj.Pkg() == nil || fnObj.Pkg().Path() != capsImport || fnObj.Name() != "RunMain" {
		v.addFail("INVALID_ENTRYPOINT", loc, "func main() must bootstrap wf_main exclusively via caps.RunMain")
		return
	}
	if !isOSArgsTailSlice(ce.Args[0], cp.info) {
		v.addFail("INVALID_ENTRYPOINT", v.locOf(ce.Args[0].Pos()), "caps.RunMain first argument must be os.Args[1:]")
	}
	fl, ok := unwrapParens(ce.Args[1]).(*ast.FuncLit)
	if !ok || fl.Type == nil || fl.Type.Params == nil || fl.Type.Params.NumFields() != 1 || fl.Type.Results == nil || fl.Type.Results.NumFields() != 1 {
		v.addFail("INVALID_ENTRYPOINT", v.locOf(ce.Args[1].Pos()), "caps.RunMain second argument must be func(wcap caps.Cap_main) rt.Result[rt.Unit]")
		return
	}
	wcapIdent := firstParamIdent(fl.Type.Params)
	var wcapObj types.Object
	if wcapIdent != nil {
		wcapObj = cp.info.Defs[wcapIdent]
	}
	if wcapObj == nil || !isNamedType(wcapObj.Type(), capsImport, "Cap_main") {
		v.addFail("INVALID_ENTRYPOINT", v.locOf(fl.Pos()), "caps.RunMain callback parameter must have type caps.Cap_main")
		return
	}
	retTV := cp.info.Types[fl.Type.Results.List[0].Type]
	if !isNamedType(retTV.Type, rtImport, "Result") {
		v.addFail("INVALID_ENTRYPOINT", v.locOf(fl.Pos()), "caps.RunMain callback must return rt.Result[rt.Unit]")
		return
	}
	v.inspectExprOrBody(cp, fl.Body, entrySpec, true, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
	if !isValidRunMainCallbackBody(fl.Body, cp, wcapObj, rtImport) {
		v.addFail("INVALID_ENTRYPOINT", v.locOf(fl.Body.Pos()), "caps.RunMain callback must exclusively invoke wf_main directly")
	}
}

func (v *verifier) verifyIREFunc(cp *checkedPkg, d *ast.FuncDecl, fspec manifestFunc, rtImport, sealedImport, capsImport string, externBySymbol map[string][]manifestExtern, funcsByName map[string]manifestFunc) {
	loc := v.locOf(d.Pos())
	params := flattenParams(d.Type.Params, cp.info)
	if fspec.Kind == "fn" {
		for _, p := range params {
			if isNamedPrefix(p.typ, capsImport, "Cap_") || isNamedPrefix(p.typ, sealedImport, "Tag_") {
				v.addFail("PURE_FN_HAS_CAP", loc, "pure fn %q accepts privileged parameter %q of type %s", fspec.Name, p.name, p.typ)
			}
		}
	} else {
		if len(params) < 1 || !isNamedType(params[0].typ, capsImport, "Cap_"+fspec.Name) {
			v.addFail("FLOW_CAP_MISMATCH", loc, "flow %q must take caps.Cap_%s as its first parameter", fspec.Name, fspec.Name)
		}
		for i := 1; i < len(params); i++ {
			if isNamedPrefix(params[i].typ, capsImport, "Cap_") {
				v.addFail("FLOW_CAP_MISMATCH", loc, "flow %q accepts extra capability parameter %q", fspec.Name, params[i].name)
			}
		}
		for _, req := range append(append([]string(nil), fspec.Requires...), fspec.Consumes...) {
			base := tagBaseName(req)
			paramObj := findParamOfType(params, sealedImport, "Tag_"+base)
			if paramObj == nil {
				v.addFail("FLOW_MISSING_WITNESS", loc, "flow %q is missing required witness parameter sealed.Tag_%s", fspec.Name, base)
				continue
			}
			if argNames := tagArgNames(req); len(argNames) > 0 {
				boundObjs := make([]types.Object, 0, len(argNames))
				allFound := true
				for _, argName := range argNames {
					bo := findFlowValueParam(params, fspec.Params, argName)
					if bo == nil {
						allFound = false
						break
					}
					boundObjs = append(boundObjs, bo)
				}
				if !allFound || !hasTopLevelWitnessAssert(d.Body, cp.info, paramObj, "AssertBound", rtImport, boundObjs) {
					v.addFail("FLOW_UNCHECKED_WITNESS", loc, "flow %q does not unconditionally invoke AssertBound(rt.CanonicalTagKey(%s)) in prologue for sealed.Tag_%s", fspec.Name, strings.Join(argNames, ", "), base)
				}
			} else if !hasTopLevelWitnessAssert(d.Body, cp.info, paramObj, "AssertValid", rtImport, nil) {
				v.addFail("FLOW_UNCHECKED_WITNESS", loc, "flow %q does not unconditionally invoke AssertValid() in prologue for sealed.Tag_%s", fspec.Name, base)
			}
			var capObj types.Object
			if len(params) >= 1 {
				capObj = params[0].obj
			}
			if !hasTopLevelWitnessFreshAssert(d.Body, cp.info, paramObj, capObj) {
				v.addFail("FLOW_UNCHECKED_WITNESS_FRESHNESS", loc, "flow %q does not unconditionally invoke AssertFresh(wcap.CheckFresh) in prologue for sealed.Tag_%s", fspec.Name, base)
			}
		}
	}
	if fspec.Kind != "fn" {
		v.verifyMintWitnessCalls(cp, d.Body, fspec, params, rtImport, capsImport)
	}
	v.verifyAffineConsumeCalls(cp, d.Body, fspec, sealedImport, funcsByName)
	v.inspectExprOrBody(cp, d.Body, fspec, true, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
}
