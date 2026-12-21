package codegen

import (
	"fmt"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/types"
	"sort"
	"strconv"
	"strings"
)

func decodeNodeExpr(nodeVar string, t *types.Type, label string) string {
	switch t.Kind {
	case types.KString:
		return fmt.Sprintf("decodeString(%s, %q)", nodeVar, label)
	case types.KInt:
		return fmt.Sprintf("decodeInt(%s, %q)", nodeVar, label)
	case types.KFloat:
		return fmt.Sprintf("decodeFloat(%s, %q)", nodeVar, label)
	case types.KBool:
		return fmt.Sprintf("decodeBool(%s, %q)", nodeVar, label)
	case types.KNamed:
		baseDec := decodeNodeExpr(nodeVar, &types.Type{Kind: t.Base}, label)
		return fmt.Sprintf("func() rt.Result[sealed.Probatio_%s] { b := %s; if !b.IsOk { return rt.Err[sealed.Probatio_%s](b.Err) }; r := sealed.Parse_%s(b.Val); if !r.IsOk { return rt.Err[sealed.Probatio_%s](%q + r.Err) }; return r }()",
			t.Name, baseDec, t.Name, t.Name, t.Name, label+": ")
	default:
		return fmt.Sprintf("rt.Err[any](%q)", label+": unsupported field type")
	}
}

func encodeValueExpr(valExpr string, t *types.Type, sealedPrefix string) string {
	switch t.Kind {
	case types.KString:
		return fmt.Sprintf("rt.EncodeJSONString(%s)", valExpr)
	case types.KInt:
		return fmt.Sprintf("[]byte(strconv.FormatInt(%s, 10))", valExpr)
	case types.KFloat:
		return fmt.Sprintf("rt.EncodeJSONFloat(%s)", valExpr)
	case types.KBool:
		return fmt.Sprintf("[]byte(strconv.FormatBool(%s))", valExpr)
	case types.KNamed:
		return encodeValueExpr(valExpr+".Value()", &types.Type{Kind: t.Base}, sealedPrefix)
	case types.KOption:
		return fmt.Sprintf("func(o %s) []byte { if !o.Some { return []byte(\"null\") }; return %s }(%s)",
			goTypeInPkg(t, sealedPrefix), encodeValueExpr("o.Val", t.Elem, sealedPrefix), valExpr)
	default:
		return "[]byte(\"null\")"
	}
}

func goTypeInPkg(t *types.Type, sealedPrefix string) string {
	if t == nil {
		return "any"
	}
	pfx := ""
	if sealedPrefix != "" {
		pfx = sealedPrefix + "."
	}
	switch t.Kind {
	case types.KUnit:
		return "rt.Unit"
	case types.KString:
		return "string"
	case types.KInt:
		return "int64"
	case types.KFloat:
		return "float64"
	case types.KBool:
		return "bool"
	case types.KError:
		return "string"
	case types.KJsonVal:
		return "rt.JsonVal"
	case types.KJsonView:
		return "rt.JsonView"
	case types.KBytes:
		return "[]byte"
	case types.KUint64:
		return "uint64"
	case types.KNamed, types.KStruct, types.KOpaque:
		return pfx + "Probatio_" + t.Name
	case types.KOption:
		return "rt.Option[" + goTypeInPkg(t.Elem, sealedPrefix) + "]"
	case types.KResult:
		return "rt.Result[" + goTypeInPkg(t.Elem, sealedPrefix) + "]"
	case types.KList:
		return "rt.List[" + goTypeInPkg(t.Elem, sealedPrefix) + "]"
	case types.KMap:
		return "rt.Map[" + goTypeInPkg(t.Elem, sealedPrefix) + "]"
	default:
		return "any"
	}
}

func typeRefsSealed(t *types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case types.KNamed, types.KStruct, types.KOpaque:
		return true
	case types.KOption, types.KResult, types.KList, types.KMap:
		return typeRefsSealed(t.Elem)
	}
	return false
}

func primGoType(k types.Kind) string {
	switch k {
	case types.KString:
		return "string"
	case types.KInt:
		return "int64"
	case types.KFloat:
		return "float64"
	case types.KBool:
		return "bool"
	default:
		return "any"
	}
}

func goLiteral(l ast.Literal) string {
	switch l.Kind {
	case ast.LitString:
		return strconv.Quote(l.Str)
	case ast.LitInt:
		return fmt.Sprintf("int64(%s)", strconv.FormatInt(l.Int, 10))
	case ast.LitFloat:
		return fmt.Sprintf("float64(%s)", strconv.FormatFloat(l.Float, 'g', -1, 64))
	case ast.LitBool:
		return strconv.FormatBool(l.Bool)
	default:
		return ""
	}
}

func localSymName(name string, id int) string {
	return fmt.Sprintf("wv_%s_%d", name, id)
}

func sortedCopy(in []string) []string {
	out := make([]string, len(in))
	copy(out, in)
	sort.Strings(out)
	return out
}

func mapKeysSorted(m map[string]bool) []string {
	if len(m) == 0 {
		return nil
	}
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func goStringSlice(ss []string) string {
	parts := make([]string, len(ss))
	for i, s := range ss {
		parts[i] = strconv.Quote(s)
	}
	return "[]string{" + strings.Join(parts, ", ") + "}"
}
