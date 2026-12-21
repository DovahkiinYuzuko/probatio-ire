package codegen

import (
	"fmt"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"strings"
)

func (em *emitter) emitCoreExternCall(ei *checker.ExternInfo, st *checker.CoreStmt) string {
	alias := em.extAliases[ei.Decl.GoPkg]
	args := make([]string, len(st.Args))
	for i, a := range st.Args {
		ae := em.emitCoreAtom(a)
		goHint := ""
		if i < len(ei.Decl.Params) {
			goHint = ei.Decl.Params[i].GoType
		}
		args[i] = em.marshalExternArg(ae, ei.Params[i], goHint)
	}
	inv := fmt.Sprintf("%s.%s(%s)", alias, ei.Decl.GoSymbol, strings.Join(args, ", "))
	retHint := ei.Decl.ReturnGoType
	switch ei.Decl.LiftMode {
	case "error":
		elem := ei.Return.Elem
		elemGo := em.goType(elem)
		resTmp := em.nextTmp("eres")
		errTmp := em.nextTmp("eerr")
		if elem.Kind == types.KUnit {
			em.linef("%s := %s", errTmp, inv)
			em.linef("var %s rt.Result[rt.Unit]", resTmp)
			em.linef("if %s != nil { %s = rt.Err[rt.Unit](%s.Error()) } else { %s = rt.Ok[rt.Unit](rt.Unit{}) }", errTmp, resTmp, errTmp, resTmp)
			return resTmp
		}
		valTmp := em.nextTmp("eval")
		em.linef("%s, %s := %s", valTmp, errTmp, inv)
		em.linef("var %s rt.Result[%s]", resTmp, elemGo)
		if elem.Kind == types.KNamed {
			conv := unmarshalExternScalar(valTmp, elem.Base, retHint)
			em.linef("if %s != nil { %s = rt.Err[%s](%s.Error()) } else { %s = sealed.Parse_%s(%s) }", errTmp, resTmp, elemGo, errTmp, resTmp, elem.Name, conv)
		} else {
			wrapped := unmarshalExternValue(valTmp, elem, retHint)
			em.linef("if %s != nil { %s = rt.Err[%s](%s.Error()) } else { %s = rt.Ok[%s](%s) }", errTmp, resTmp, elemGo, errTmp, resTmp, elemGo, wrapped)
		}
		return resTmp
	case "bool":
		elem := ei.Return.Elem
		elemGo := em.goType(elem)
		valTmp := em.nextTmp("oval")
		okTmp := em.nextTmp("ook")
		resTmp := em.nextTmp("ores")
		em.linef("%s, %s := %s", valTmp, okTmp, inv)
		em.linef("var %s rt.Option[%s]", resTmp, elemGo)
		wrapped := unmarshalExternValue(valTmp, elem, retHint)
		em.linef("if %s { %s = rt.Some[%s](%s) }", okTmp, resTmp, elemGo, wrapped)
		return resTmp
	default:
		switch ei.Return.Kind {
		case types.KUnit:
			em.line(inv)
			return "rt.Unit{}"
		case types.KResult:
			nt := ei.Return.Elem
			conv := unmarshalExternScalar(inv, nt.Base, retHint)
			return fmt.Sprintf("sealed.Parse_%s(%s)", nt.Name, conv)
		default:
			return unmarshalExternValue(inv, ei.Return, retHint)
		}
	}
}

func (em *emitter) marshalExternArg(ae string, pt *types.Type, goHint string) string {
	if pt.Kind == types.KNamed {
		ae = "(" + ae + ").Value()"
		if pt.Base == types.KInt {
			return em.castIntToGo(ae, goHint)
		}
		return ae
	}
	switch pt.Kind {
	case types.KInt:
		return em.castIntToGo(ae, goHint)
	case types.KBytes:
		return "rt.CopyBytes(" + ae + ")"
	case types.KOpaque:
		return fmt.Sprintf("sealed.Unwrap_%s(%s)", pt.Name, ae)
	case types.KList:
		if pt.Elem.Kind == types.KInt && goHint != "[]int64" && goHint != "int64" {
			return "rt.CopyListIntToGo(" + ae + ")"
		}
		if pt.Elem.Kind == types.KBytes {
			return "rt.CopyListBytesToGo(" + ae + ")"
		}
		return "rt.CopyListToSlice(" + ae + ")"
	case types.KMap:
		if pt.Elem.Kind == types.KInt && goHint != "map[string]int64" && goHint != "int64" {
			return "rt.CopyMapIntToGo(" + ae + ")"
		}
		if pt.Elem.Kind == types.KBytes {
			return "rt.CopyMapBytesToGo(" + ae + ")"
		}
		return "rt.CopyMapToGo(" + ae + ")"
	default:
		return ae
	}
}

func (em *emitter) castIntToGo(ae, goHint string) string {
	switch goHint {
	case "int64":
		return ae
	case "int32", "rune":
		if em != nil && em.curFn != nil {
			tmp := em.nextTmp("narrow")
			em.linef("%s := int64(%s)", tmp, ae)
			em.linef("if %s < -2147483648 || %s > 2147483647 { panic(%q) }", tmp, tmp, "integer overflow converting int64 to "+goHint)
			return goHint + "(" + tmp + ")"
		}
		return goHint + "(" + ae + ")"
	case "uint8", "byte":
		if em != nil && em.curFn != nil {
			tmp := em.nextTmp("narrow")
			em.linef("%s := int64(%s)", tmp, ae)
			em.linef("if %s < 0 || %s > 255 { panic(%q) }", tmp, tmp, "integer overflow converting int64 to "+goHint)
			return goHint + "(" + tmp + ")"
		}
		return goHint + "(" + ae + ")"
	default:
		return "int(" + ae + ")"
	}
}

func unmarshalExternScalar(rv string, base types.Kind, retHint string) string {
	if base == types.KInt {
		if retHint == "int64" {
			return rv
		}
		return "int64(" + rv + ")"
	}
	return rv
}

func unmarshalExternValue(rv string, rtT *types.Type, retHint string) string {
	switch rtT.Kind {
	case types.KInt:
		return unmarshalExternScalar(rv, types.KInt, retHint)
	case types.KBytes:
		return "rt.CopyBytes(" + rv + ")"
	case types.KOpaque:
		return fmt.Sprintf("sealed.Wrap_%s(%s)", rtT.Name, rv)
	case types.KList:
		if rtT.Elem.Kind == types.KInt && retHint != "[]int64" && retHint != "int64" {
			return "rt.GoIntSliceToList(" + rv + ")"
		}
		if rtT.Elem.Kind == types.KBytes {
			return "rt.GoBytesSliceToList(" + rv + ")"
		}
		return "rt.SliceToList(" + rv + ")"
	case types.KMap:
		if rtT.Elem.Kind == types.KInt && retHint != "map[string]int64" && retHint != "int64" {
			return "rt.GoIntMapToMap(" + rv + ")"
		}
		if rtT.Elem.Kind == types.KBytes {
			return "rt.GoBytesMapToMap(" + rv + ")"
		}
		return "rt.GoToMap(" + rv + ")"
	default:
		return rv
	}
}
