package main

import (
	"fmt"
	"go/ast"
	"go/types"
	"math"
	"strings"
)

func parseWidenFuncName(funcName string, typeMap map[string]manifestType) (manifestType, manifestType, bool) {
	if !strings.HasPrefix(funcName, "Widen_") {
		return manifestType{}, manifestType{}, false
	}
	rest := strings.TrimPrefix(funcName, "Widen_")
	const sep = "_To_"
	for idx := strings.Index(rest, sep); idx >= 0; {
		fromName := rest[:idx]
		toName := rest[idx+len(sep):]
		fromT, okFrom := typeMap[fromName]
		toT, okTo := typeMap[toName]
		if okFrom && okTo {
			return fromT, toT, true
		}
		next := strings.Index(rest[idx+len(sep):], sep)
		if next < 0 {
			break
		}
		idx = idx + len(sep) + next
	}
	return manifestType{}, manifestType{}, false
}

// manifestTypeStaticSubtype independently re-proves that every inhabitant of src
// satisfies dst's manifest constraints under the same base type, without importing
// any compiler internals.
func manifestTypeStaticSubtype(src, dst manifestType) (bool, string) {
	if src.Base == "" || dst.Base == "" || src.Base != dst.Base {
		return false, fmt.Sprintf("base types differ (%s vs %s)", src.Base, dst.Base)
	}
	if src.Name == dst.Name {
		return true, ""
	}
	if src.IsUnion && dst.IsUnion {
		switch src.Base {
		case "string":
			dstSet := make(map[string]bool, len(dst.StringLiterals))
			for _, s := range dst.StringLiterals {
				dstSet[s] = true
			}
			for _, s := range src.StringLiterals {
				if !dstSet[s] {
					return false, fmt.Sprintf("string literal %q is not in %s", s, dst.Name)
				}
			}
			return true, ""
		case "int":
			dstSet := make(map[int64]bool, len(dst.IntLiterals))
			for _, n := range dst.IntLiterals {
				dstSet[n] = true
			}
			for _, n := range src.IntLiterals {
				if !dstSet[n] {
					return false, fmt.Sprintf("int literal %d is not in %s", n, dst.Name)
				}
			}
			return true, ""
		default:
			return false, fmt.Sprintf("unsupported union base %q", src.Base)
		}
	}
	if src.Base == "int" && !dst.IsUnion {
		srcLo, srcHi, okSrc := manifestIntBounds(src)
		dstLo, dstHi, okDst := manifestIntBounds(dst)
		if !okSrc || !okDst {
			return false, fmt.Sprintf("non-interval integer constraints between %s and %s", src.Name, dst.Name)
		}
		if srcLo >= dstLo && srcHi <= dstHi {
			return true, ""
		}
		return false, fmt.Sprintf("%s (%d..%d) is not contained in %s (%d..%d)", src.Name, srcLo, srcHi, dst.Name, dstLo, dstHi)
	}
	if src.Base == "float64" && !src.IsUnion && !dst.IsUnion {
		srcLo, srcHi, okSrc := manifestFloatBounds(src)
		dstLo, dstHi, okDst := manifestFloatBounds(dst)
		if !okSrc || !okDst {
			return false, fmt.Sprintf("non-interval float64 constraints between %s and %s", src.Name, dst.Name)
		}
		if srcLo >= dstLo && srcHi <= dstHi {
			return true, ""
		}
		return false, fmt.Sprintf("%s (%g..%g) is not contained in %s (%g..%g)", src.Name, srcLo, srcHi, dst.Name, dstLo, dstHi)
	}
	return false, fmt.Sprintf("constraint inclusion from %s to %s is not statically provable", src.Name, dst.Name)
}

func manifestIntBounds(t manifestType) (int64, int64, bool) {
	if t.Base != "int" {
		return 0, 0, false
	}
	if t.IsUnion {
		if len(t.IntLiterals) == 0 {
			return 0, 0, false
		}
		lo, hi := t.IntLiterals[0], t.IntLiterals[0]
		for _, n := range t.IntLiterals[1:] {
			if n < lo {
				lo = n
			}
			if n > hi {
				hi = n
			}
		}
		return lo, hi, true
	}
	lo, hi := int64(math.MinInt64), int64(math.MaxInt64)
	for _, c := range t.Constraints {
		if c.Kind != "range" || c.IsFloat || c.MinInt == nil || c.MaxInt == nil {
			return 0, 0, false
		}
		if *c.MinInt > lo {
			lo = *c.MinInt
		}
		if *c.MaxInt < hi {
			hi = *c.MaxInt
		}
	}
	if lo > hi {
		return 0, 0, false
	}
	return lo, hi, true
}

func manifestFloatBounds(t manifestType) (float64, float64, bool) {
	if t.Base != "float64" || t.IsUnion {
		return 0, 0, false
	}
	lo, hi := -math.MaxFloat64, math.MaxFloat64
	for _, c := range t.Constraints {
		if c.Kind != "range" || !c.IsFloat || c.MinFlt == nil || c.MaxFlt == nil {
			return 0, 0, false
		}
		if math.IsNaN(*c.MinFlt) || math.IsNaN(*c.MaxFlt) || math.IsInf(*c.MinFlt, 0) || math.IsInf(*c.MaxFlt, 0) {
			return 0, 0, false
		}
		if *c.MinFlt > lo {
			lo = *c.MinFlt
		}
		if *c.MaxFlt < hi {
			hi = *c.MaxFlt
		}
	}
	if lo > hi {
		return 0, 0, false
	}
	return lo, hi, true
}

func (v *verifier) verifySealedWidenFunc(cp *checkedPkg, d *ast.FuncDecl, typeMap map[string]manifestType) {
	loc := v.locOf(d.Pos())
	fromT, toT, ok := parseWidenFuncName(d.Name.Name, typeMap)
	if !ok {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s does not match declared manifest types Widen_<From>_To_<To>", d.Name.Name)
		return
	}
	if fromT.Name == toT.Name {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s must not define redundant identity widen", d.Name.Name)
		return
	}
	if subOK, reason := manifestTypeStaticSubtype(fromT, toT); !subOK {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s violates static constraint inclusion: %s", d.Name.Name, reason)
		return
	}
	fromGo := "Probatio_" + fromT.Name
	toGo := "Probatio_" + toT.Name
	fnObj, _ := cp.info.Defs[d.Name].(*types.Func)
	if fnObj == nil {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s missing type info", d.Name.Name)
		return
	}
	sig := fnObj.Type().(*types.Signature)
	if sig.Params().Len() != 1 || !isNamedType(sig.Params().At(0).Type(), cp.importPath, fromGo) ||
		sig.Results().Len() != 1 || !isNamedType(sig.Results().At(0).Type(), cp.importPath, toGo) {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s must have signature func(%s) %s", d.Name.Name, fromGo, toGo)
		return
	}
	params := flattenParams(d.Type.Params, cp.info)
	if len(params) != 1 || params[0].obj == nil || d.Body == nil || len(d.Body.List) != 1 {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s must consist strictly of `return %s{v: x.Value(), ok: true}`", d.Name.Name, toGo)
		return
	}
	paramObj := params[0].obj
	ret, ok := d.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s must return %s{v: x.Value(), ok: true}", d.Name.Name, toGo)
		return
	}
	cl, ok := unwrapParens(ret.Results[0]).(*ast.CompositeLit)
	if !ok || len(cl.Elts) != 2 {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s must return composite literal %s{v: x.Value(), ok: true}", d.Name.Name, toGo)
		return
	}
	if tv, hasT := cp.info.Types[cl]; !hasT || !isNamedType(tv.Type, cp.importPath, toGo) {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s composite literal must have type %s", d.Name.Name, toGo)
		return
	}
	var sawV, sawOK bool
	for _, elt := range cl.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			v.addFail("INVALID_WIDEN", loc, "sealed.%s composite literal must use keyed fields v and ok", d.Name.Name)
			return
		}
		kid, ok := kv.Key.(*ast.Ident)
		if !ok {
			v.addFail("INVALID_WIDEN", loc, "sealed.%s composite literal has invalid field key", d.Name.Name)
			return
		}
		switch kid.Name {
		case "v":
			call, ok := unwrapParens(kv.Value).(*ast.CallExpr)
			if !ok || len(call.Args) != 0 || call.Ellipsis.IsValid() {
				v.addFail("INVALID_WIDEN", loc, "sealed.%s field v must be x.Value()", d.Name.Name)
				return
			}
			sel, ok := unwrapParens(call.Fun).(*ast.SelectorExpr)
			if !ok || sel.Sel.Name != "Value" {
				v.addFail("INVALID_WIDEN", loc, "sealed.%s field v must be x.Value()", d.Name.Name)
				return
			}
			xid, ok := unwrapParens(sel.X).(*ast.Ident)
			if !ok || cp.info.Uses[xid] != paramObj {
				v.addFail("INVALID_WIDEN", loc, "sealed.%s field v must invoke Value() on its unmodified parameter", d.Name.Name)
				return
			}
			sawV = true
		case "ok":
			oid, ok := unwrapParens(kv.Value).(*ast.Ident)
			if !ok || oid.Name != "true" {
				v.addFail("INVALID_WIDEN", loc, "sealed.%s field ok must be true", d.Name.Name)
				return
			}
			if cObj, ok := cp.info.Uses[oid].(*types.Const); !ok || cObj.Pkg() != nil {
				v.addFail("INVALID_WIDEN", loc, "sealed.%s field ok must be builtin true", d.Name.Name)
				return
			}
			sawOK = true
		default:
			v.addFail("INVALID_WIDEN", loc, "sealed.%s composite literal has unexpected field %q", d.Name.Name, kid.Name)
			return
		}
	}
	if !sawV || !sawOK {
		v.addFail("INVALID_WIDEN", loc, "sealed.%s must set both v: x.Value() and ok: true", d.Name.Name)
	}
}
