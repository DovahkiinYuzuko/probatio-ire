package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

func (v *verifier) verifyMain(cp *checkedPkg) {
	rtImport := v.modPath + "/rt"
	sealedImport := v.modPath + "/internal/sealed"
	capsImport := v.modPath + "/internal/sealed/caps"
	mintImport := v.modPath + "/internal/sealed/internal/mint"

	allowedImports := map[string]bool{
		"os":         true,
		rtImport:     true,
		sealedImport: true,
		capsImport:   true,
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

	for _, f := range cp.files {
		for _, imp := range f.Imports {
			ipath, _ := strconv.Unquote(imp.Path.Value)
			if ipath == mintImport || strings.HasSuffix(ipath, "/mint") {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package main must not import mint package %q", ipath)
				continue
			}
			if ipath != sealedImport && ipath != capsImport && ipath != rtImport && isForbiddenFFIPkg(ipath) {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package main must not import %q", ipath)
				continue
			}
			if !allowedImports[ipath] {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package main imports undeclared package %q", ipath)
			}
		}

		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				if d.Tok == token.TYPE {
					v.addFail("UNDECLARED_TYPE", v.locOf(d.Pos()), "package main must not declare custom types")
					continue
				}
				if d.Tok == token.VAR || d.Tok == token.CONST {
					for _, spec := range d.Specs {
						vs := spec.(*ast.ValueSpec)
						for i, name := range vs.Names {
							if name.Name != "_" && !strings.HasPrefix(name.Name, "wc_") {
								v.addFail("UNDECLARED_GLOBAL", v.locOf(name.Pos()), "unexpected global binding %q in package main", name.Name)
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
									v.addFail("FORGED_SEALED_LITERAL", v.locOf(name.Pos()), "uninitialized global %q of sealed/capability-containing type %s is forbidden in package main", name.Name, obj.Type())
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
					v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(d.Pos()), "package main must not declare generic function %q", d.Name.Name)
					continue
				}
				if d.Recv != nil {
					v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "package main must not declare methods (%s)", d.Name.Name)
					continue
				}
				if d.Name.Name == "init" {
					v.addFail("FORBIDDEN_INIT", v.locOf(d.Pos()), "package main must not declare init()")
					continue
				}
				if d.Name.Name == "main" {
					seenFuncs["main_entry"] = true
					v.verifyEntrypointMain(cp, d, rtImport, sealedImport, capsImport, externBySymbol, funcsByName)
					entrySpec := manifestFunc{Name: "main", Kind: "flow"}
					v.checkNoGlobalConstMutation(cp, d.Body, entrySpec, globalConsts)
					v.auditRawInt64Arith(cp, d.Body, entrySpec, rtImport, sealedImport, typeBounds, globalBounds)
					continue
				}
				if !strings.HasPrefix(d.Name.Name, "wf_") {
					v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "unexpected function %q in package main", d.Name.Name)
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
				v.auditRawInt64Arith(cp, d.Body, fspec, rtImport, sealedImport, typeBounds, globalBounds)
			}
		}
	}

	for _, fn := range v.manifest.Funcs {
		if !seenFuncs[fn.Name] {
			v.addFail("MISSING_FUNCTION", cp.relDir, "manifest %s %q (wf_%s) is missing from package main", fn.Kind, fn.Name, fn.Name)
		}
	}
	if _, hasMainFlow := funcsByName["main"]; hasMainFlow && !seenFuncs["main_entry"] {
		v.addFail("MISSING_FUNCTION", cp.relDir, "Go entrypoint func main() is missing")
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

func (v *verifier) isLockVerifiedPure(goPkg, goSym string) (okPure bool, mismatch bool, detail string) {
	if v.purityLock == nil {
		return false, false, ""
	}
	pkgEntry, ok := v.purityLock.Packages[goPkg]
	if !ok {
		return false, false, ""
	}
	sym := goPkg + "." + goSym
	symEntry, hasSym := pkgEntry.Symbols[goSym]
	if v.rechecker == nil {
		v.rechecker = newStdlibRechecker(v.goRoot, v.goVersion, v.goos, v.goarch, v.purityWaivers)
	}
	derivedInitPure, derivedInitReason, derivedSym, touchedDeps := v.rechecker.verifySymbol(goPkg, goSym)
	for _, dep := range touchedDeps {
		_, inPkgs := v.purityLock.Packages[dep]
		_, inDeps := v.purityLock.DepFiles[dep]
		if !inPkgs && !inDeps {
			msg := fmt.Sprintf("purity lock is missing transitive dependency digests for %q (required by %s)", dep, sym)
			v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
			return false, true, msg
		}
	}
	if pkgEntry.InitPure && !derivedInitPure {
		msg := fmt.Sprintf("forged init_pure=true for package %s (independent re-analysis: %s)", goPkg, derivedInitReason)
		v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
		return false, true, msg
	}
	if !pkgEntry.InitPure {
		return false, false, fmt.Sprintf("package %s init() is not pure (%s)", goPkg, pkgEntry.InitReason)
	}
	if !hasSym {
		return false, false, ""
	}
	var certErr error
	if symEntry.Cert != nil {
		certErr = verifyPurityCert(symEntry.Cert, derivedSym)
	}
	if symEntry.Waived && !derivedSym.waived {
		msg := fmt.Sprintf("symbol %s is marked waived=true in purity lock without a matching audited --waivers entry", sym)
		v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
		if certErr != nil {
			v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
		}
		return false, true, msg
	}
	if lockStatusRank(symEntry.Status) < lockStatusRank(derivedSym.status) {
		msg := fmt.Sprintf("purity lock claims %s is %s, but independent GOROOT re-analysis derived %s (%s)", sym, symEntry.Status, derivedSym.status, derivedSym.reason)
		v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
		if certErr != nil {
			v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
		}
		return false, true, msg
	}
	if len(derivedSym.readOnlyParams) > 0 {
		if len(symEntry.ReadOnlyParams) != len(derivedSym.readOnlyParams) {
			msg := fmt.Sprintf("purity lock read_only_params length mismatch for %s (lock=%d, derived=%d)", sym, len(symEntry.ReadOnlyParams), len(derivedSym.readOnlyParams))
			v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
			if certErr != nil {
				v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
			}
			return false, true, msg
		}
		for i, derivedRO := range derivedSym.readOnlyParams {
			if symEntry.ReadOnlyParams[i] && !derivedRO {
				msg := fmt.Sprintf("purity lock claims param %d of %s is read-only, but independent re-analysis found mutation", i, sym)
				v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
				if certErr != nil {
					v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
				}
				return false, true, msg
			}
		}
	}
	if certErr != nil {
		msg := fmt.Sprintf("purity certificate verification failed for %s: %v", sym, certErr)
		v.addFail("PURITY_CERT_MISMATCH", sym, "%s", msg)
		return false, true, msg
	}
	v.verifiedROParams[sym] = derivedSym.readOnlyParams
	if symEntry.Status == "PURE_TOTAL" || symEntry.Status == "PURE_PARTIAL" || symEntry.Status == "PURE_ISOLATED_MUT" {
		return true, false, symEntry.Status
	}
	return false, false, fmt.Sprintf("purity lock classifies %s as %s (%s)", sym, symEntry.Status, symEntry.Reason)
}

func isGoIdentByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

func normalizeGoTypeAliases(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); {
		if isGoIdentByte(s[i]) {
			start := i
			for i < len(s) && isGoIdentByte(s[i]) {
				i++
			}
			tok := s[start:i]
			// Do not rewrite selector fields or package path segments (preceded by '.' or '/', or followed by '.' or '/').
			prevSep := start > 0 && (s[start-1] == '.' || s[start-1] == '/')
			nextSep := i < len(s) && (s[i] == '.' || s[i] == '/')
			if !prevSep && !nextSep {
				switch tok {
				case "rune":
					b.WriteString("int32")
					continue
				case "byte":
					b.WriteString("uint8")
					continue
				}
			}
			b.WriteString(tok)
		} else {
			b.WriteByte(s[i])
			i++
		}
	}
	return b.String()
}

func goTypeStringEqual(got, want string) bool {
	return normalizeGoTypeAliases(got) == normalizeGoTypeAliases(want)
}

func (v *verifier) verifyExterns() {
	typeBase := make(map[string]string)
	for _, t := range v.manifest.Types {
		typeBase[t.Name] = t.Base
	}
	opaqueMap := make(map[string]manifestOpaqueType)
	for _, ot := range v.manifest.OpaqueTypes {
		opaqueMap[ot.Name] = ot
	}
	for _, ext := range v.manifest.Externs {
		sym := ext.GoPkg + "." + ext.GoSymbol
		if isForbiddenFFIPkg(ext.GoPkg) {
			v.addFail("FORBIDDEN_IMPORT", sym, "extern %q references forbidden Go package %q", ext.Name, ext.GoPkg)
			continue
		}
		pkg, err := v.imp.Import(ext.GoPkg)
		if err != nil {
			v.addInconclusive("EXTERN_PKG_UNRESOLVED", sym, "unable to load Go export data for %q: %v", ext.GoPkg, err)
			continue
		}
		obj := pkg.Scope().Lookup(ext.GoSymbol)
		if obj == nil || !obj.Exported() {
			v.addFail("EXTERN_SYMBOL_NOT_FOUND", sym, "extern %q: exported symbol %s not found", ext.Name, sym)
			continue
		}
		fn, ok := obj.(*types.Func)
		if !ok {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: %s is not a function", ext.Name, sym)
			continue
		}
		sig := fn.Type().(*types.Signature)
		if sig.Recv() != nil {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: %s must be a package-level function, not a method", ext.Name, sym)
			continue
		}
		if sig.Variadic() {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: variadic Go function %s is unsupported", ext.Name, sym)
			continue
		}
		if sig.Params().Len() != len(ext.Params) {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: manifest declares %d params, Go %s expects %d", ext.Name, len(ext.Params), sym, sig.Params().Len())
		} else {
			for i, p := range ext.Params {
				pt := stripParamName(p)
				hint := ""
				if i < len(ext.ParamGoTypes) {
					hint = ext.ParamGoTypes[i]
				}
				want, ok := ireExternParamGoType(pt, hint, typeBase, opaqueMap)
				if !ok {
					v.addInconclusive("EXTERN_TYPE_UNSUPPORTED", sym, "extern %q param %d type %q is outside verifier mapping", ext.Name, i, pt)
					continue
				}
				got := sig.Params().At(i).Type().String()
				if !goTypeStringEqual(got, want) {
					v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q param %d: manifest %q expects Go %s, actual Go type is %s", ext.Name, i, pt, want, got)
				}
			}
		}
		wantRets, ok := ireExternReturnGoTypes(ext.Return, ext.ReturnGoType, ext.Lift, typeBase, opaqueMap)
		if !ok {
			v.addInconclusive("EXTERN_TYPE_UNSUPPORTED", sym, "extern %q return type %q is outside verifier mapping", ext.Name, ext.Return)
		} else if sig.Results().Len() != len(wantRets) {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: manifest return %q expects %d Go results, actual %s returns %d", ext.Name, ext.Return, len(wantRets), sym, sig.Results().Len())
		} else {
			for i, want := range wantRets {
				got := sig.Results().At(i).Type().String()
				if !goTypeStringEqual(got, want) {
					v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q return %d: manifest %q expects Go %s, actual Go type is %s", ext.Name, i, ext.Return, want, got)
				}
			}
		}
		if ext.Pure {
			if v.purityLockRequested {
				if v.purityLock == nil {
					v.addFail("PURITY_LOCK_REJECTED", sym, "extern pure %q (%s) rejected because --purity-lock failed verification", ext.Name, sym)
					continue
				}
				lockOK, lockMismatch, lockDetail := v.isLockVerifiedPure(ext.GoPkg, ext.GoSymbol)
				if lockMismatch {
					continue
				}
				if lockOK {
					v.lockVerifiedSyms = append(v.lockVerifiedSyms, fmt.Sprintf("%s (%s)", sym, lockDetail))
				} else if lockDetail != "" {
					v.addFail("PURITY_LOCK_REJECTED", sym, "extern pure %q (%s) rejected under --purity-lock: %s", ext.Name, sym, lockDetail)
				} else {
					v.addFail("PURITY_LOCK_REJECTED", sym, "extern pure %q (%s) is not verified pure in --purity-lock", ext.Name, sym)
				}
			} else if !knownPureStdlib[sym] {
				v.addInconclusive("UNVERIFIED_EFFECT", sym, "extern pure %q (%s) is not in the curated known-pure Go stdlib allowlist or verified --purity-lock", ext.Name, sym)
			}
		}
	}
}

func stripParamName(p string) string {
	if _, rhs, ok := strings.Cut(p, ":"); ok {
		return strings.TrimSpace(rhs)
	}
	return strings.TrimSpace(p)
}

func ireExternParamGoType(t, goHint string, typeBase map[string]string, opaqueMap map[string]manifestOpaqueType) (string, bool) {
	if base, ok := typeBase[t]; ok {
		t = base
	}
	if ot, ok := opaqueMap[t]; ok {
		if ot.IsPointer {
			return "*" + ot.GoPkg + "." + ot.GoType, true
		}
		return ot.GoPkg + "." + ot.GoType, true
	}
	switch t {
	case "string":
		return "string", true
	case "int":
		switch goHint {
		case "int64", "int32", "rune", "uint8", "byte":
			return goHint, true
		default:
			return "int", true
		}
	case "uint64":
		return "uint64", true
	case "float64":
		return "float64", true
	case "bool":
		return "bool", true
	case "bytes":
		return "[]byte", true
	default:
		if strings.HasPrefix(t, "List<") && strings.HasSuffix(t, ">") {
			inner := strings.TrimSpace(t[len("List<") : len(t)-1])
			if inner == "int" && (goHint == "[]int64" || goHint == "int64") {
				return "[]int64", true
			}
			elem, ok := ireExternParamGoType(inner, "", typeBase, opaqueMap)
			if ok {
				return "[]" + elem, true
			}
		}
		if strings.HasPrefix(t, "Map<") && strings.HasSuffix(t, ">") {
			inner := strings.TrimSpace(t[len("Map<") : len(t)-1])
			kPart, vPart, hasComma := strings.Cut(inner, ",")
			if !hasComma || strings.TrimSpace(kPart) != "string" {
				return "", false
			}
			valName := strings.TrimSpace(vPart)
			if valName == "int" && (goHint == "map[string]int64" || goHint == "int64") {
				return "map[string]int64", true
			}
			elem, ok := ireExternParamGoType(valName, "", typeBase, opaqueMap)
			if ok {
				return "map[string]" + elem, true
			}
		}
		return "", false
	}
}

func ireExternReturnGoTypes(t, retHint, lift string, typeBase map[string]string, opaqueMap map[string]manifestOpaqueType) ([]string, bool) {
	t = strings.TrimSpace(t)
	switch lift {
	case "error":
		if !strings.HasPrefix(t, "Result<") || !strings.HasSuffix(t, ">") {
			return nil, false
		}
		inner := strings.TrimSpace(t[len("Result<") : len(t)-1])
		comma := strings.LastIndexByte(inner, ',')
		if comma < 0 || strings.TrimSpace(inner[comma+1:]) != "Error" {
			return nil, false
		}
		okPart := strings.TrimSpace(inner[:comma])
		if okPart == "Unit" {
			return []string{"error"}, true
		}
		gt, ok := ireExternParamGoType(okPart, retHint, typeBase, opaqueMap)
		if !ok {
			return nil, false
		}
		return []string{gt, "error"}, true
	case "bool":
		var inner string
		if strings.HasSuffix(t, "?") {
			inner = strings.TrimSpace(t[:len(t)-1])
		} else if strings.HasPrefix(t, "Option<") && strings.HasSuffix(t, ">") {
			inner = strings.TrimSpace(t[len("Option<") : len(t)-1])
		} else {
			return nil, false
		}
		gt, ok := ireExternParamGoType(inner, retHint, typeBase, opaqueMap)
		if !ok {
			return nil, false
		}
		return []string{gt, "bool"}, true
	}
	if t == "Unit" {
		return nil, true
	}
	if strings.HasPrefix(t, "Result<") && strings.HasSuffix(t, ">") {
		inner := strings.TrimSpace(t[len("Result<") : len(t)-1])
		comma := strings.LastIndexByte(inner, ',')
		if comma < 0 || strings.TrimSpace(inner[comma+1:]) != "Error" {
			return nil, false
		}
		gt, ok := ireExternParamGoType(strings.TrimSpace(inner[:comma]), retHint, typeBase, opaqueMap)
		if !ok {
			return nil, false
		}
		return []string{gt}, true
	}
	gt, ok := ireExternParamGoType(t, retHint, typeBase, opaqueMap)
	if !ok {
		return nil, false
	}
	return []string{gt}, true
}
