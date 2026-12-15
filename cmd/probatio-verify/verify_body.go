package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

func (v *verifier) inspectExprOrBody(cp *checkedPkg, root ast.Node, fspec manifestFunc, forbidFuncLit bool, rtImport, sealedImport, capsImport string, externBySymbol map[string][]manifestExtern, funcsByName map[string]manifestFunc) {
	if root == nil {
		return
	}
	isPure := fspec.Kind == "fn"
	allowedInst := collectAllowedMainInstantiations(root, cp.info, v.manifest, rtImport, sealedImport, capsImport)
	callFunSels := make(map[*ast.SelectorExpr]bool)
	callFunIdents := make(map[*ast.Ident]bool)
	ast.Inspect(root, func(n ast.Node) bool {
		if ce, ok := n.(*ast.CallExpr); ok {
			switch fun := unwrapParens(ce.Fun).(type) {
			case *ast.SelectorExpr:
				callFunSels[fun] = true
			case *ast.Ident:
				callFunIdents[fun] = true
			}
		}
		return true
	})
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		switch node := n.(type) {
		case *ast.GoStmt:
			v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "goroutine launch in %s is outside verified subset", fspec.Name)
		case *ast.SendStmt:
			v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "channel send in %s is outside verified subset", fspec.Name)
		case *ast.ChanType:
			v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "channel type in %s is outside verified subset", fspec.Name)
		case *ast.SelectStmt:
			v.addFail("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "select statement in %s is outside verified subset", fspec.Name)
		case *ast.TypeSwitchStmt:
			v.addFail("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "type switch statement in %s is outside verified subset", fspec.Name)
		case *ast.DeferStmt:
			v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "defer statement in %s is outside verified subset", fspec.Name)
		case *ast.TypeAssertExpr:
			v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "type assertion in %s is outside verified subset", fspec.Name)
		case *ast.FuncLit:
			if forbidFuncLit {
				v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "anonymous function literal in %s is outside verified subset", fspec.Name)
			}
		case *ast.BranchStmt:
			if node.Tok == token.GOTO {
				v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(node.Pos()), "goto statement in %s is outside verified subset", fspec.Name)
			}
		case *ast.Ident:
			if fnObj, ok := cp.info.Uses[node].(*types.Func); ok && fnObj.Pkg() == cp.pkg {
				if (strings.HasPrefix(fnObj.Name(), "wf_") || strings.HasPrefix(fnObj.Name(), "fn_")) && !callFunIdents[node] {
					v.addFail("UNSAFE_FUNC_VALUE", v.locOf(node.Pos()), "%s must invoke %s directly rather than using it as a first-class value", fspec.Name, fnObj.Name())
				}
			}
		case *ast.ValueSpec:
			if !allowedInst.varSpecs[node] {
				for i, name := range node.Names {
					if i >= len(node.Values) {
						if obj := cp.info.Defs[name]; obj != nil && typeContainsSealedOrCap(obj.Type(), sealedImport, capsImport) {
							v.addFail("FORGED_SEALED_LITERAL", v.locOf(name.Pos()), "uninitialized variable %q of sealed/capability-containing type %s is forbidden in package main", name.Name, obj.Type())
						}
					}
				}
			}
		case *ast.CompositeLit:
			if !allowedInst.mapLits[node] {
				if tv, ok := cp.info.Types[node]; ok && typeContainsSealedOrCap(tv.Type, sealedImport, capsImport) {
					v.addFail("FORGED_SEALED_LITERAL", v.locOf(node.Pos()), "direct composite literal for sealed/capability-containing type %s is forbidden in package main", tv.Type)
				}
			}
		case *ast.CallExpr:
			if id, ok := unwrapParens(node.Fun).(*ast.Ident); ok {
				if b, isBuiltin := cp.info.Uses[id].(*types.Builtin); isBuiltin {
					switch b.Name() {
					case "new":
						if len(node.Args) == 1 {
							if tv, ok := cp.info.Types[node.Args[0]]; ok && typeContainsSealedOrCap(tv.Type, sealedImport, capsImport) {
								v.addFail("FORGED_SEALED_LITERAL", v.locOf(node.Pos()), "new(%s) is forbidden in package main", tv.Type)
							}
						}
					case "make":
						if !allowedInst.makeCalls[node] {
							if tv, ok := cp.info.Types[node]; ok && typeContainsSealedOrCap(tv.Type, sealedImport, capsImport) {
								v.addFail("FORGED_SEALED_LITERAL", v.locOf(node.Pos()), "make(%s) is forbidden in package main", tv.Type)
							}
						}
					}
				}
			}
			if sel, ok := unwrapParens(node.Fun).(*ast.SelectorExpr); ok {
				if fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func); ok && fnObj.Pkg() != nil {
					pp := fnObj.Pkg().Path()
					if pp != cp.importPath && pp != rtImport && pp != sealedImport && pp != capsImport {
						if sig, ok := fnObj.Type().(*types.Signature); ok && sig.Recv() == nil {
							for i, arg := range node.Args {
								if i >= sig.Params().Len() {
									break
								}
								pt := sig.Params().At(i).Type().Underlying()
								_, isSlice := pt.(*types.Slice)
								_, isMap := pt.(*types.Map)
								if (isSlice || isMap) && !isRTCopyCall(arg, cp.info, rtImport) {
									v.addFail("UNCOPIED_FFI_ARG", v.locOf(arg.Pos()), "mutable slice/map argument %d to %s.%s must be defensively copied via rt.Copy*", i, pp, fnObj.Name())
								} else if ro, hasRO := v.verifiedROParams[pp+"."+fnObj.Name()]; hasRO && i < len(ro) && !ro[i] && rcIsRef(pt) && !isRTCopyCall(arg, cp.info, rtImport) {
									v.addFail("UNCOPIED_FFI_ARG", v.locOf(arg.Pos()), "non-read-only argument %d to %s.%s must be defensively copied via rt.Copy*", i, pp, fnObj.Name())
								}
							}
						}
					}
				}
			}
			if isPure {
				if id, ok := unwrapParens(node.Fun).(*ast.Ident); ok && strings.HasPrefix(id.Name, "wf_") {
					calleeName := strings.TrimPrefix(id.Name, "wf_")
					if callee, ok := funcsByName[calleeName]; ok && callee.Kind == "flow" {
						v.addFail("PURE_FN_CALLS_FLOW", v.locOf(node.Pos()), "pure fn %q calls effectful flow %q", fspec.Name, calleeName)
					}
				}
			}
		case *ast.SelectorExpr:
			obj := cp.info.Uses[node.Sel]
			if obj == nil || obj.Pkg() == nil {
				return true
			}
			pp := obj.Pkg().Path()
			name := obj.Name()
			if pp == cp.importPath {
				return true
			}
			if pp == rtImport {
				if forbiddenRTSymbolsInMain[name] {
					v.addFail("FORBIDDEN_RT_SYMBOL", v.locOf(node.Pos()), "%s must not reference rt.%s", fspec.Name, name)
				}
				if isPure && impureRTSymbols[name] {
					v.addFail("PURE_FN_SIDE_EFFECT", v.locOf(node.Pos()), "pure fn %q must not call impure runtime helper rt.%s", fspec.Name, name)
				}
				return true
			}
			if pp == sealedImport {
				if strings.HasPrefix(name, "MintTag_") || strings.HasPrefix(name, "MintBoundTag_") {
					v.addFail("FORGED_SEALED_LITERAL", v.locOf(node.Pos()), "%s must not call sealed.%s directly", fspec.Name, name)
				}
				return true
			}
			if pp == capsImport {
				if name == "RunMain" {
					v.addFail("FORBIDDEN_CAPS_RUNMAIN", v.locOf(node.Pos()), "%s must not invoke caps.RunMain", fspec.Name)
				}
				return true
			}
			if alwaysForbiddenImports[pp] {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(node.Pos()), "%s references forbidden symbol %s.%s", fspec.Name, pp, name)
				return true
			}
			if fnObj, isFunc := obj.(*types.Func); isFunc {
				if !callFunSels[node] {
					v.addFail("UNSAFE_EXTERN_VALUE", v.locOf(node.Pos()), "%s must invoke external function %s.%s directly rather than using it as a first-class value", fspec.Name, pp, name)
				}
				if sig, ok := fnObj.Type().(*types.Signature); ok && sig.Recv() != nil {
					v.addFail("UNDECLARED_EXTERN_CALL", v.locOf(node.Pos()), "%s references method %s.%s (only package-level extern functions are permitted)", fspec.Name, pp, name)
					return true
				}
			}
			// Must match a declared extern symbol.
			matches := externBySymbol[pp+"."+name]
			if len(matches) == 0 {
				v.addFail("UNDECLARED_EXTERN_CALL", v.locOf(node.Pos()), "%s references undeclared external symbol %s.%s", fspec.Name, pp, name)
				return true
			}
			if isPure {
				anyPure := false
				for _, m := range matches {
					if m.Pure {
						anyPure = true
						break
					}
				}
				if !anyPure {
					v.addFail("PURE_FN_CALLS_IMPURE_EXTERN", v.locOf(node.Pos()), "pure fn %q references impure extern %s.%s", fspec.Name, pp, name)
				}
			}
		}
		return true
	})
}

func isRTCopyCall(expr ast.Expr, info *types.Info, rtImport string) bool {
	call, ok := unwrapParens(expr).(*ast.CallExpr)
	if !ok {
		return false
	}
	fun := unwrapParens(call.Fun)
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
	obj := info.Uses[sel.Sel]
	if obj == nil || obj.Pkg() == nil || obj.Pkg().Path() != rtImport {
		return false
	}
	return rtCopyAllowlist[obj.Name()]
}
