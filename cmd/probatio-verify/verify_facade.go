package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"
	"unicode"
)

func exportFacadeIdent(name string) string {
	if name == "" {
		return "Exported"
	}
	r := []rune(name)
	r[0] = unicode.ToUpper(r[0])
	return string(r)
}

func (v *verifier) expectedFacadeMaps() (allowedTypes map[string]bool, fnMap map[string]manifestFunc) {
	reserved := map[string]bool{
		"Run":        true,
		"RunOptions": true,
		"RunResult":  true,
	}
	allowedTypes = map[string]bool{
		"RunOptions": true,
		"RunResult":  true,
	}
	for _, st := range v.manifest.Structs {
		cand := exportFacadeIdent(st.Name)
		if reserved[cand] {
			cand = "Struct_" + st.Name
		}
		reserved[cand] = true
		allowedTypes[cand] = true
	}
	fnMap = make(map[string]manifestFunc)
	for _, fn := range v.manifest.Funcs {
		if fn.Kind != "fn" {
			continue
		}
		cand := exportFacadeIdent(fn.Name)
		if reserved[cand] {
			cand = "Fn_" + fn.Name
		}
		reserved[cand] = true
		fnMap[cand] = fn
	}
	return allowedTypes, fnMap
}

func (v *verifier) verifyFacadeFile(cp *checkedPkg, f *ast.File, funcsByName map[string]manifestFunc, rtImport, sealedImport, capsImport, mintImport string) bool {
	allowedImports := map[string]bool{
		"encoding/json": true,
		"errors":        true,
		"fmt":           true,
		rtImport:        true,
		sealedImport:    true,
		capsImport:      true,
	}
	for _, ot := range v.manifest.OpaqueTypes {
		if ot.GoPkg != "" && !isForbiddenOpaquePkg(ot.GoPkg) {
			allowedImports[ot.GoPkg] = true
		}
	}
	for _, imp := range f.Imports {
		ipath, _ := strconv.Unquote(imp.Path.Value)
		if ipath == mintImport || strings.HasSuffix(ipath, "/mint") {
			v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "facade.go must not import mint package %q", ipath)
			continue
		}
		if ipath != sealedImport && ipath != capsImport && ipath != rtImport && isForbiddenFFIPkg(ipath) {
			v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "facade.go must not import %q", ipath)
			continue
		}
		if !allowedImports[ipath] {
			v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "facade.go imports disallowed package %q", ipath)
		}
	}

	allowedTypes, expectedFns := v.expectedFacadeMaps()
	_, hasMainFlow := funcsByName["main"]
	seenRun := false

	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			if d.Tok == token.VAR || d.Tok == token.CONST {
				v.addFail("UNDECLARED_GLOBAL", v.locOf(d.Pos()), "facade.go must not declare package-level variables or constants")
				continue
			}
			if d.Tok == token.TYPE {
				for _, spec := range d.Specs {
					ts := spec.(*ast.TypeSpec)
					if !allowedTypes[ts.Name.Name] {
						v.addFail("UNDECLARED_TYPE", v.locOf(ts.Pos()), "unexpected type %q in facade.go", ts.Name.Name)
						continue
					}
					if (ts.Name.Name == "RunOptions" || ts.Name.Name == "RunResult") && !hasMainFlow {
						v.addFail("UNDECLARED_TYPE", v.locOf(ts.Pos()), "facade.go declares %q without a main flow", ts.Name.Name)
						continue
					}
					if obj := cp.info.Defs[ts.Name]; obj != nil {
						if typeContainsSealedOrCap(obj.Type(), sealedImport, capsImport) || typeContainsRTTx(obj.Type(), rtImport) {
							v.addFail("FACADE_PRIVILEGED_LEAK", v.locOf(ts.Pos()), "exported facade type %q must not expose sealed, capability, or rt.Tx types", ts.Name.Name)
						}
					}
				}
			}
		case *ast.FuncDecl:
			if hasGenericTypeParams(d, cp.info) {
				v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(d.Pos()), "facade.go must not declare generic function %q", d.Name.Name)
				continue
			}
			if d.Recv != nil {
				v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "facade.go must not declare methods (%s)", d.Name.Name)
				continue
			}
			if d.Name.Name == "init" {
				v.addFail("FORBIDDEN_INIT", v.locOf(d.Pos()), "facade.go must not declare init()")
				continue
			}
			if d.Name.Name == "Run" {
				if !hasMainFlow {
					v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "facade.go declares Run() without a main flow")
					continue
				}
				seenRun = true
				v.verifyFacadeRunFunc(cp, d, rtImport, sealedImport, capsImport, mintImport)
				continue
			}
			fspec, ok := expectedFns[d.Name.Name]
			if !ok {
				v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "unexpected function %q in facade.go", d.Name.Name)
				continue
			}
			v.verifyFacadePureFunc(cp, d, fspec, rtImport, sealedImport, capsImport, mintImport)
		}
	}
	return seenRun
}

func typeContainsRTTx(t types.Type, rtImport string) bool {
	return typeContainsRTTxSeen(t, rtImport, make(map[types.Type]bool))
}

func typeContainsRTTxSeen(t types.Type, rtImport string, seen map[types.Type]bool) bool {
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
		if u.Obj() != nil && u.Obj().Pkg() != nil && u.Obj().Pkg().Path() == rtImport && u.Obj().Name() == "Tx" {
			return true
		}
		if ta := u.TypeArgs(); ta != nil {
			for i := 0; i < ta.Len(); i++ {
				if typeContainsRTTxSeen(ta.At(i), rtImport, seen) {
					return true
				}
			}
		}
		return typeContainsRTTxSeen(u.Underlying(), rtImport, seen)
	case *types.Pointer:
		return typeContainsRTTxSeen(u.Elem(), rtImport, seen)
	case *types.Slice:
		return typeContainsRTTxSeen(u.Elem(), rtImport, seen)
	case *types.Array:
		return typeContainsRTTxSeen(u.Elem(), rtImport, seen)
	case *types.Map:
		return typeContainsRTTxSeen(u.Key(), rtImport, seen) || typeContainsRTTxSeen(u.Elem(), rtImport, seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if typeContainsRTTxSeen(u.Field(i).Type(), rtImport, seen) {
				return true
			}
		}
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if typeContainsRTTxSeen(u.At(i).Type(), rtImport, seen) {
				return true
			}
		}
	case *types.Signature:
		return typeContainsRTTxSeen(u.Params(), rtImport, seen) || typeContainsRTTxSeen(u.Results(), rtImport, seen)
	}
	return false
}

func (v *verifier) verifyFacadeSignatureClean(cp *checkedPkg, d *ast.FuncDecl, rtImport, sealedImport, capsImport string) {
	fnObj, ok := cp.info.Defs[d.Name].(*types.Func)
	if !ok {
		return
	}
	sig, ok := fnObj.Type().(*types.Signature)
	if !ok {
		return
	}
	if typeContainsSealedOrCap(sig.Params(), sealedImport, capsImport) || typeContainsRTTx(sig.Params(), rtImport) {
		v.addFail("FACADE_PRIVILEGED_LEAK", v.locOf(d.Pos()), "exported facade function %q must not accept sealed, capability, or rt.Tx parameters", d.Name.Name)
	}
	if typeContainsSealedOrCap(sig.Results(), sealedImport, capsImport) || typeContainsRTTx(sig.Results(), rtImport) {
		v.addFail("FACADE_PRIVILEGED_LEAK", v.locOf(d.Pos()), "exported facade function %q must not return sealed, capability, or rt.Tx types", d.Name.Name)
	}
}

func (v *verifier) verifyFacadeRunFunc(cp *checkedPkg, d *ast.FuncDecl, rtImport, sealedImport, capsImport, mintImport string) {
	loc := v.locOf(d.Pos())
	v.verifyFacadeSignatureClean(cp, d, rtImport, sealedImport, capsImport)
	if d.Body == nil {
		v.addFail("INVALID_ENTRYPOINT", loc, "facade Run() must have a non-empty body")
		return
	}
	runMemCalls := 0
	ast.Inspect(d.Body, func(n ast.Node) bool {
		sel, ok := n.(*ast.SelectorExpr)
		if ok {
			obj := cp.info.Uses[sel.Sel]
			if obj != nil && obj.Pkg() != nil {
				ppath := obj.Pkg().Path()
				oname := obj.Name()
				if ppath == mintImport || (ppath == sealedImport && (strings.HasPrefix(oname, "Mint") || strings.HasPrefix(oname, "Must_"))) {
					v.addFail("FACADE_BYPASS", v.locOf(sel.Pos()), "facade Run() must not invoke %s.%s", ppath, oname)
				}
				if ppath == rtImport && forbiddenRTSymbolsInMain[oname] {
					v.addFail("FORBIDDEN_RT_SYMBOL", v.locOf(sel.Pos()), "facade Run() must not reference rt.%s", oname)
				}
				if ppath == capsImport && oname != "RunMemory" && oname != "MemoryRunOptions" && oname != "MemoryRunResult" && oname != "Cap_main" {
					if _, isVar := obj.(*types.Var); !isVar {
						v.addFail("FACADE_BYPASS", v.locOf(sel.Pos()), "facade Run() must not reference caps.%s", oname)
					}
				}
			}
		}
		ce, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if callSel := unwrapCallFunSelector(ce.Fun); callSel != nil {
			fnObj, isFn := cp.info.Uses[callSel.Sel].(*types.Func)
			if isFn && fnObj.Pkg() != nil && fnObj.Pkg().Path() == capsImport && fnObj.Name() == "RunMemory" {
				runMemCalls++
				if len(ce.Args) != 2 || ce.Ellipsis.IsValid() {
					v.addFail("INVALID_ENTRYPOINT", v.locOf(ce.Pos()), "caps.RunMemory must take exactly 2 arguments")
					return true
				}
				fl, ok := unwrapParens(ce.Args[1]).(*ast.FuncLit)
				if !ok || fl.Type == nil || fl.Type.Params == nil || fl.Type.Params.NumFields() != 1 || fl.Type.Results == nil || fl.Type.Results.NumFields() != 1 {
					v.addFail("INVALID_ENTRYPOINT", v.locOf(ce.Args[1].Pos()), "caps.RunMemory second argument must be func(wcap caps.Cap_main) rt.Result[rt.Unit]")
					return true
				}
				wcapIdent := firstParamIdent(fl.Type.Params)
				var wcapObj types.Object
				if wcapIdent != nil {
					wcapObj = cp.info.Defs[wcapIdent]
				}
				if wcapObj == nil || !isNamedType(wcapObj.Type(), capsImport, "Cap_main") {
					v.addFail("INVALID_ENTRYPOINT", v.locOf(fl.Pos()), "caps.RunMemory callback parameter must have type caps.Cap_main")
					return true
				}
				if !isValidRunMainCallbackBody(fl.Body, cp, wcapObj, rtImport) {
					v.addFail("INVALID_ENTRYPOINT", v.locOf(fl.Body.Pos()), "caps.RunMemory callback must exclusively invoke wf_main directly")
				}
			}
		}
		return true
	})
	if runMemCalls != 1 {
		v.addFail("INVALID_ENTRYPOINT", loc, "facade Run() must invoke caps.RunMemory exactly once (found %d)", runMemCalls)
	}
}

func (v *verifier) verifyFacadePureFunc(cp *checkedPkg, d *ast.FuncDecl, fspec manifestFunc, rtImport, sealedImport, capsImport, mintImport string) {
	loc := v.locOf(d.Pos())
	v.verifyFacadeSignatureClean(cp, d, rtImport, sealedImport, capsImport)
	if d.Body == nil {
		v.addFail("FACADE_BYPASS", loc, "facade function %q has empty body", d.Name.Name)
		return
	}
	targetWF := "wf_" + fspec.Name
	wfCalls := 0
	ast.Inspect(d.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.SelectorExpr:
			obj := cp.info.Uses[x.Sel]
			if obj == nil || obj.Pkg() == nil {
				return true
			}
			if vr, isVar := obj.(*types.Var); isVar && vr.IsField() {
				return true
			}
			ppath := obj.Pkg().Path()
			oname := obj.Name()
			if ppath == mintImport {
				v.addFail("FACADE_BYPASS", v.locOf(x.Pos()), "facade %s must not reference mint.%s", d.Name.Name, oname)
			}
			if ppath == capsImport {
				v.addFail("FACADE_BYPASS", v.locOf(x.Pos()), "pure facade %s must not reference caps.%s", d.Name.Name, oname)
			}
			if ppath == sealedImport {
				if strings.HasPrefix(oname, "Must_") || strings.HasPrefix(oname, "Mint") || strings.HasPrefix(oname, "ZeroTag_") {
					v.addFail("FACADE_BYPASS", v.locOf(x.Pos()), "pure facade %s must not call sealed.%s (must use sealed.Parse_*)", d.Name.Name, oname)
				}
			}
			if ppath == rtImport && (forbiddenRTSymbolsInMain[oname] || impureRTSymbols[oname]) {
				v.addFail("FORBIDDEN_RT_SYMBOL", v.locOf(x.Pos()), "pure facade %s must not reference rt.%s", d.Name.Name, oname)
			}
		case *ast.CallExpr:
			if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
				if fnObj, isFn := cp.info.Uses[id].(*types.Func); isFn && fnObj.Pkg() == cp.pkg {
					if fnObj.Name() == targetWF {
						wfCalls++
					} else {
						v.addFail("FACADE_BYPASS", v.locOf(x.Pos()), "pure facade %s must only call %s, not %s", d.Name.Name, targetWF, fnObj.Name())
					}
				}
			}
		case *ast.CompositeLit:
			if tv, ok := cp.info.Types[x]; ok && typeContainsSealedOrCap(tv.Type, sealedImport, capsImport) {
				v.addFail("FORGED_SEALED_LITERAL", v.locOf(x.Pos()), "pure facade %s must not construct sealed literal directly", d.Name.Name)
			}
		}
		return true
	})
	if wfCalls != 1 {
		v.addFail("FACADE_BYPASS", loc, "pure facade %s must invoke %s exactly once (found %d)", d.Name.Name, targetWF, wfCalls)
	}
}

func (v *verifier) verifyWasmEntrypointMain(cp *checkedPkg, d *ast.FuncDecl) {
	loc := v.locOf(d.Pos())
	if d.Body == nil || (d.Type.Params != nil && d.Type.Params.NumFields() != 0) || (d.Type.Results != nil && d.Type.Results.NumFields() != 0) {
		v.addFail("INVALID_ENTRYPOINT", loc, "WASM func main() must have signature func main()")
		return
	}
	if len(d.Body.List) != 2 {
		v.addFail("INVALID_ENTRYPOINT", loc, "WASM func main() must contain only registerWasmExports() and select {}")
		return
	}
	es, ok := d.Body.List[0].(*ast.ExprStmt)
	if !ok {
		v.addFail("INVALID_ENTRYPOINT", loc, "WASM func main() first statement must be registerWasmExports()")
		return
	}
	ce, ok := unwrapParens(es.X).(*ast.CallExpr)
	if !ok || len(ce.Args) != 0 {
		v.addFail("INVALID_ENTRYPOINT", loc, "WASM func main() first statement must call registerWasmExports()")
		return
	}
	id, ok := unwrapParens(ce.Fun).(*ast.Ident)
	fnObj, _ := cp.info.Uses[id].(*types.Func)
	if !ok || fnObj == nil || fnObj.Pkg() != cp.pkg || fnObj.Name() != "registerWasmExports" {
		v.addFail("INVALID_ENTRYPOINT", loc, "WASM func main() must invoke registerWasmExports()")
		return
	}
	sel, ok := d.Body.List[1].(*ast.SelectStmt)
	if !ok || (sel.Body != nil && len(sel.Body.List) != 0) {
		v.addFail("INVALID_ENTRYPOINT", loc, "WASM func main() second statement must be an empty select {}")
	}
}

func (v *verifier) verifyWasmBridgeFile(cp *checkedPkg, f *ast.File, funcsByName map[string]manifestFunc, rtImport, sealedImport, capsImport, mintImport string) bool {
	allowedImports := map[string]bool{
		"encoding/json": true,
		"fmt":           true,
		"math/big":      true,
		"syscall/js":    true,
	}
	for _, imp := range f.Imports {
		ipath, _ := strconv.Unquote(imp.Path.Value)
		if !allowedImports[ipath] {
			v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "wasm_bridge.go must not import %q (must route exclusively through facade.go)", ipath)
		}
	}

	_, expectedFns := v.expectedFacadeMaps()
	allowedHelpers := map[string]bool{
		"wasmJSONResult":      true,
		"wasmDecodeJSArg":     true,
		"wasmParseBigInt":     true,
		"wasmParseBigRat":     true,
		"registerWasmExports": true,
	}
	seenRegister := false

	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			if d.Tok == token.IMPORT {
				continue
			}
			v.addFail("UNDECLARED_GLOBAL", v.locOf(d.Pos()), "wasm_bridge.go must not declare package-level types, variables, or constants")
		case *ast.FuncDecl:
			if hasGenericTypeParams(d, cp.info) {
				v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(d.Pos()), "wasm_bridge.go must not declare generic function %q", d.Name.Name)
				continue
			}
			if d.Recv != nil {
				v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "wasm_bridge.go must not declare methods (%s)", d.Name.Name)
				continue
			}
			if !allowedHelpers[d.Name.Name] {
				v.addFail("UNDECLARED_FUNCTION", v.locOf(d.Pos()), "unexpected function %q in wasm_bridge.go", d.Name.Name)
				continue
			}
			if d.Name.Name == "registerWasmExports" {
				seenRegister = true
			}
			ast.Inspect(d.Body, func(n ast.Node) bool {
				id, ok := n.(*ast.Ident)
				if !ok {
					return true
				}
				obj := cp.info.Uses[id]
				if obj == nil || obj.Pkg() != cp.pkg {
					return true
				}
				if strings.HasPrefix(obj.Name(), "wf_") || strings.HasPrefix(obj.Name(), "wc_") {
					v.addFail("WASM_BRIDGE_BYPASS", v.locOf(id.Pos()), "wasm_bridge.go must not directly access internal symbol %q (must call exported facade)", obj.Name())
				}
				if _, isFn := obj.(*types.Func); isFn {
					if !allowedHelpers[obj.Name()] && obj.Name() != "Run" {
						if _, ok := expectedFns[obj.Name()]; !ok {
							v.addFail("WASM_BRIDGE_BYPASS", v.locOf(id.Pos()), "wasm_bridge.go calls unauthorized local function %q", obj.Name())
						}
					}
				}
				return true
			})
		}
	}
	_ = funcsByName
	_ = rtImport
	_ = sealedImport
	_ = capsImport
	_ = mintImport
	return seenRegister
}
