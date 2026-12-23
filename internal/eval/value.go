package eval

import (
	"fmt"
	"math"
	"math/big"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

// OptionVal represents Probatio Ire's Option<T> dynamically inside Core IR evaluation.
type OptionVal struct {
	Val  any
	Some bool
	Elem *types.Type
}

func SomeVal(v any, elem *types.Type) OptionVal { return OptionVal{Val: v, Some: true, Elem: elem} }
func NoneVal(elem *types.Type) OptionVal        { return OptionVal{Elem: elem} }

func (o OptionVal) Unwrap() any {
	if !o.Some {
		panic("Probatio Ire internal error: unwrap on None Option")
	}
	return o.Val
}

func (o OptionVal) String() string {
	if !o.Some {
		return "None"
	}
	return "Some(" + evalToString(o.Val) + ")"
}

func (o OptionVal) CloneAny() any {
	if !o.Some {
		return OptionVal{Elem: o.Elem}
	}
	return OptionVal{Val: cloneValue(o.Val), Some: true, Elem: o.Elem}
}

func (o OptionVal) TagKey() string {
	typeName := "rt.Option[" + goTagTypeName(o.Elem) + "]"
	if !o.Some {
		return taggedKey("opt_none", typeName)
	}
	return taggedKey("opt_some", taggedKey("t", typeName)+encodeTagKeyValue(o.Val))
}

// ResultVal represents Probatio Ire's Result<T, Error> dynamically inside Core IR evaluation.
type ResultVal struct {
	Val  any
	Err  string
	IsOk bool
	Elem *types.Type
}

func OkVal(v any, elem *types.Type) ResultVal { return ResultVal{Val: v, IsOk: true, Elem: elem} }
func ErrVal(msg string, elem *types.Type) ResultVal {
	return ResultVal{Err: msg, IsOk: false, Elem: elem}
}

func (r ResultVal) String() string {
	if !r.IsOk {
		return "Err(" + r.Err + ")"
	}
	return "Ok(" + evalToString(r.Val) + ")"
}

func (r ResultVal) CloneAny() any {
	if !r.IsOk {
		return ResultVal{Err: r.Err, Elem: r.Elem}
	}
	return ResultVal{Val: cloneValue(r.Val), IsOk: true, Elem: r.Elem}
}

func (r ResultVal) TagKey() string {
	typeName := "rt.Result[" + goTagTypeName(r.Elem) + "]"
	if !r.IsOk {
		return taggedKey("res_err", taggedKey("t", typeName)+taggedKey("str", r.Err))
	}
	return taggedKey("res_ok", taggedKey("t", typeName)+encodeTagKeyValue(r.Val))
}

// ListVal represents Probatio Ire's immutable copy-on-write List<T>.
type ListVal struct {
	Items []any
	Elem  *types.Type
}

func NewListVal(elem *types.Type, items ...any) ListVal {
	cp := make([]any, len(items))
	for i, it := range items {
		cp[i] = cloneValue(it)
	}
	return ListVal{Items: cp, Elem: elem}
}

func (l ListVal) Len() int64 { return int64(len(l.Items)) }

func (l ListVal) Get(idx int64) OptionVal {
	if idx < 0 || idx >= int64(len(l.Items)) {
		return NoneVal(l.Elem)
	}
	return SomeVal(l.Items[idx], l.Elem)
}

func (l ListVal) Append(item any) ListVal {
	cp := make([]any, len(l.Items)+1)
	copy(cp, l.Items)
	cp[len(l.Items)] = cloneValue(item)
	return ListVal{Items: cp, Elem: l.Elem}
}

func (l ListVal) String() string {
	parts := make([]string, len(l.Items))
	for i, it := range l.Items {
		parts[i] = evalToString(it)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func (l ListVal) CloneAny() any {
	return NewListVal(l.Elem, l.Items...)
}

func (l ListVal) TagKey() string {
	elemGo := goTagTypeName(l.Elem)
	typeName := "rt.List[" + elemGo + "]"
	sliceType := "[]" + elemGo
	var b strings.Builder
	b.WriteString(taggedKey("t", sliceType))
	b.WriteString(strconv.Itoa(len(l.Items)))
	b.WriteByte('[')
	for _, elem := range l.Items {
		enc := encodeTagKeyValue(elem)
		b.WriteString(strconv.Itoa(len(enc)))
		b.WriteByte(':')
		b.WriteString(enc)
		b.WriteByte(';')
	}
	b.WriteByte(']')
	return taggedKey("list", taggedKey("t", typeName)+taggedKey("slice", b.String()))
}

// MapVal represents Probatio Ire's immutable copy-on-write Map<string, V>.
type MapVal struct {
	Entries map[string]any
	Elem    *types.Type
}

func NewMapVal(elem *types.Type, entries map[string]any) MapVal {
	cp := make(map[string]any, len(entries))
	for k, v := range entries {
		cp[k] = cloneValue(v)
	}
	return MapVal{Entries: cp, Elem: elem}
}

func (m MapVal) Len() int64 { return int64(len(m.Entries)) }

func (m MapVal) Get(key string) OptionVal {
	if m.Entries == nil {
		return NoneVal(m.Elem)
	}
	v, ok := m.Entries[key]
	if !ok {
		return NoneVal(m.Elem)
	}
	return SomeVal(v, m.Elem)
}

func (m MapVal) Has(key string) bool {
	if m.Entries == nil {
		return false
	}
	_, ok := m.Entries[key]
	return ok
}

func (m MapVal) Set(key string, val any) MapVal {
	cp := make(map[string]any, len(m.Entries)+1)
	for k, v := range m.Entries {
		cp[k] = v
	}
	cp[key] = cloneValue(val)
	return MapVal{Entries: cp, Elem: m.Elem}
}

func (m MapVal) String() string {
	keys := make([]string, 0, len(m.Entries))
	for k := range m.Entries {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = strconv.Quote(k) + ": " + evalToString(m.Entries[k])
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func (m MapVal) CloneAny() any {
	return NewMapVal(m.Elem, m.Entries)
}

func (m MapVal) TagKey() string {
	elemGo := goTagTypeName(m.Elem)
	typeName := "rt.Map[" + elemGo + "]"
	mapType := "map[string]" + elemGo
	type kv struct{ k, v string }
	entries := make([]kv, 0, len(m.Entries))
	for k, v := range m.Entries {
		entries = append(entries, kv{
			k: encodeTagKeyValue(k),
			v: encodeTagKeyValue(v),
		})
	}
	sort.Slice(entries, func(i, j int) bool {
		if entries[i].k != entries[j].k {
			return entries[i].k < entries[j].k
		}
		return entries[i].v < entries[j].v
	})
	var b strings.Builder
	b.WriteString(taggedKey("t", mapType))
	b.WriteString(strconv.Itoa(len(entries)))
	b.WriteByte('{')
	for _, e := range entries {
		b.WriteString(strconv.Itoa(len(e.k)))
		b.WriteByte(':')
		b.WriteString(e.k)
		b.WriteByte('=')
		b.WriteString(strconv.Itoa(len(e.v)))
		b.WriteByte(':')
		b.WriteString(e.v)
		b.WriteByte(';')
	}
	b.WriteByte('}')
	return taggedKey("rtmap", taggedKey("t", typeName)+taggedKey("map", b.String()))
}

// NamedVal represents a sealed refinement/union named type value.
type NamedVal struct {
	TypeName string
	Val      any
	OK       bool
}

func (n NamedVal) Value() any {
	if !n.OK {
		panic(fmt.Sprintf("Probatio Ire internal error: uninitialized %s zero value", n.TypeName))
	}
	return n.Val
}

func (n NamedVal) String() string {
	return evalToString(n.Value())
}

func (n NamedVal) TagKey() string {
	return rt.CanonicalNamedKey(n.TypeName, n.Value())
}

func (n NamedVal) CloneAny() any {
	return NamedVal{TypeName: n.TypeName, Val: cloneValue(n.Val), OK: n.OK}
}

// StructVal represents a sealed Probatio Ire struct value.
type StructVal struct {
	TypeName   string
	FieldOrder []string
	Fields     map[string]any
	OK         bool
}

func (s StructVal) Get(field string) any {
	if !s.OK {
		panic(fmt.Sprintf("Probatio Ire internal error: uninitialized %s", s.TypeName))
	}
	return s.Fields[field]
}

func (s StructVal) With(field string, v any) StructVal {
	if !s.OK {
		panic(fmt.Sprintf("Probatio Ire internal error: uninitialized %s", s.TypeName))
	}
	cp := make(map[string]any, len(s.Fields))
	for k, fv := range s.Fields {
		cp[k] = fv
	}
	cp[field] = cloneValue(v)
	return StructVal{TypeName: s.TypeName, FieldOrder: s.FieldOrder, Fields: cp, OK: true}
}

func (s StructVal) String() string {
	if !s.OK {
		return "<uninitialized " + s.TypeName + ">"
	}
	parts := make([]string, len(s.FieldOrder))
	for i, fn := range s.FieldOrder {
		parts[i] = fn + ": " + evalToString(s.Fields[fn])
	}
	return s.TypeName + "{" + strings.Join(parts, ", ") + "}"
}

func (s StructVal) TagKey() string {
	if !s.OK {
		panic(fmt.Sprintf("Probatio Ire internal error: uninitialized %s", s.TypeName))
	}
	vals := make([]any, len(s.FieldOrder))
	for i, fn := range s.FieldOrder {
		vals[i] = s.Fields[fn]
	}
	return rt.CanonicalStructKey(s.TypeName, vals...)
}

func (s StructVal) CloneAny() any {
	cp := make(map[string]any, len(s.Fields))
	for k, v := range s.Fields {
		cp[k] = cloneValue(v)
	}
	return StructVal{TypeName: s.TypeName, FieldOrder: s.FieldOrder, Fields: cp, OK: s.OK}
}

// OpaqueVal represents a sealed opaque Go value (e.g., *big.Int, *big.Rat, *big.Float, *regexp.Regexp).
type OpaqueVal struct {
	TypeName  string
	FullGo    string
	IsPointer bool
	Val       any
	OK        bool
}

func cloneOpaqueRaw(fullGo string, isPtr bool, raw any) any {
	if !isPtr {
		return raw
	}
	switch fullGo {
	case "math/big.Int":
		if raw == nil {
			return new(big.Int)
		}
		v, _ := raw.(*big.Int)
		if v == nil {
			return new(big.Int)
		}
		return new(big.Int).Set(v)
	case "math/big.Rat":
		if raw == nil {
			return new(big.Rat)
		}
		v, _ := raw.(*big.Rat)
		if v == nil {
			return new(big.Rat)
		}
		return new(big.Rat).Set(v)
	case "math/big.Float":
		if raw == nil {
			return new(big.Float)
		}
		v, _ := raw.(*big.Float)
		if v == nil {
			return new(big.Float)
		}
		return new(big.Float).Set(v)
	case "regexp.Regexp":
		if raw == nil {
			return (*regexp.Regexp)(nil)
		}
		v, _ := raw.(*regexp.Regexp)
		if v == nil {
			return (*regexp.Regexp)(nil)
		}
		return v.Copy()
	default:
		return raw
	}
}

func wrapOpaque(ot *types.Type, raw any) OpaqueVal {
	full := ot.GoPkg + "." + ot.GoType
	return OpaqueVal{
		TypeName:  ot.Name,
		FullGo:    full,
		IsPointer: ot.IsPointer,
		Val:       cloneOpaqueRaw(full, ot.IsPointer, raw),
		OK:        true,
	}
}

func (o OpaqueVal) Unwrap() any {
	return cloneOpaqueRaw(o.FullGo, o.IsPointer, o.Val)
}

func (o OpaqueVal) String() string {
	switch o.FullGo {
	case "math/big.Int":
		return cloneOpaqueRaw(o.FullGo, true, o.Val).(*big.Int).String()
	case "math/big.Rat":
		return cloneOpaqueRaw(o.FullGo, true, o.Val).(*big.Rat).String()
	default:
		return fmt.Sprintf("%v", o.Val)
	}
}

func (o OpaqueVal) TagKey() string {
	if !o.OK {
		panic(fmt.Sprintf("Probatio Ire internal error: uninitialized %s", o.TypeName))
	}
	switch o.FullGo {
	case "math/big.Int":
		return rt.CanonicalNamedKey("opaque:"+o.TypeName, cloneOpaqueRaw(o.FullGo, true, o.Val).(*big.Int).String())
	case "math/big.Rat":
		return rt.CanonicalNamedKey("opaque:"+o.TypeName, cloneOpaqueRaw(o.FullGo, true, o.Val).(*big.Rat).RatString())
	case "math/big.Float":
		v := cloneOpaqueRaw(o.FullGo, true, o.Val).(*big.Float)
		return rt.CanonicalStructKey("opaque:"+o.TypeName, v.Text('p', 0), uint64(v.Prec()), uint64(v.Mode()))
	case "regexp.Regexp":
		r, _ := o.Val.(*regexp.Regexp)
		if r == nil {
			return rt.CanonicalNamedKey("opaque:"+o.TypeName+":nil", "")
		}
		return rt.CanonicalNamedKey("opaque:"+o.TypeName, r.String())
	default:
		return rt.CanonicalNamedKey("opaque:"+o.TypeName, fmt.Sprintf("%T:%#v", o.Val, o.Val))
	}
}

func (o OpaqueVal) CloneAny() any {
	return OpaqueVal{
		TypeName:  o.TypeName,
		FullGo:    o.FullGo,
		IsPointer: o.IsPointer,
		Val:       cloneOpaqueRaw(o.FullGo, o.IsPointer, o.Val),
		OK:        o.OK,
	}
}

func cloneValue(v any) any {
	if v == nil {
		return nil
	}
	if dc, ok := v.(rt.DeepCloner); ok {
		return dc.CloneAny()
	}
	if b, ok := v.([]byte); ok {
		return rt.CopyBytes(b)
	}
	return v
}

func evalToString(v any) string {
	return rt.ToString(v)
}

func taggedKey(kind, payload string) string {
	return kind + "#" + strconv.Itoa(len(payload)) + ":" + payload
}

func encodeTagKeyValue(v any) string {
	// rt.CanonicalTagKey(v) encodes a 1-tuple: "tuple:1(<len>:<enc>;)"
	// Extract the inner encoded element so nested containers match rt.TagKeyer verbatim.
	tup := rt.CanonicalTagKey(v)
	const pfx = "tuple:1("
	if strings.HasPrefix(tup, pfx) && strings.HasSuffix(tup, ";)") {
		inner := tup[len(pfx) : len(tup)-2]
		if colon := strings.IndexByte(inner, ':'); colon >= 0 {
			return inner[colon+1:]
		}
	}
	return tup
}

func goTagTypeName(t *types.Type) string {
	if t == nil {
		return "any"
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
		return "[]uint8"
	case types.KUint64:
		return "uint64"
	case types.KNamed, types.KStruct, types.KOpaque:
		return "sealed.Probatio_" + t.Name
	case types.KOption:
		return "rt.Option[" + goTagTypeName(t.Elem) + "]"
	case types.KResult:
		return "rt.Result[" + goTagTypeName(t.Elem) + "]"
	case types.KList:
		return "rt.List[" + goTagTypeName(t.Elem) + "]"
	case types.KMap:
		return "rt.Map[" + goTagTypeName(t.Elem) + "]"
	default:
		return "any"
	}
}

var (
	evalRegexMu    sync.RWMutex
	evalRegexCache = make(map[string]*regexp.Regexp)
)

func compiledRegex(pattern string) *regexp.Regexp {
	evalRegexMu.RLock()
	re, ok := evalRegexCache[pattern]
	evalRegexMu.RUnlock()
	if ok {
		return re
	}
	re = regexp.MustCompile(pattern)
	evalRegexMu.Lock()
	evalRegexCache[pattern] = re
	evalRegexMu.Unlock()
	return re
}

// parseNamed mirrors sealed.Parse_<Name> error messages and semantics verbatim.
func parseNamed(t *types.Type, raw any) ResultVal {
	if nv, ok := raw.(NamedVal); ok {
		raw = nv.Value()
	}
	switch t.Base {
	case types.KFloat:
		v := asFloat64(raw)
		if math.IsNaN(v) || math.IsNaN(v-v) {
			return ErrVal(fmt.Sprintf(t.Name+" value %g must be finite", v), t)
		}
		if t.IsUnion {
			matched := false
			for _, l := range t.Literals {
				if l.Kind == ast.LitFloat && v == l.Float {
					matched = true
					break
				}
			}
			if !matched {
				return ErrVal(fmt.Sprintf("%v is not a valid "+t.Name+" (%s)", v, t.DescribeRule()), t)
			}
		} else {
			for _, c := range t.Constraints {
				if c.Kind == "range" && c.IsFloat {
					if math.IsNaN(v) || v < c.MinFlt || v > c.MaxFlt {
						return ErrVal(fmt.Sprintf("%s value %g outside %g..%g", t.Name, v, c.MinFlt, c.MaxFlt), t)
					}
				}
			}
		}
		return OkVal(NamedVal{TypeName: t.Name, Val: v, OK: true}, t)

	case types.KInt:
		v := asInt64(raw)
		if t.IsUnion {
			matched := false
			for _, l := range t.Literals {
				if l.Kind == ast.LitInt && v == l.Int {
					matched = true
					break
				}
			}
			if !matched {
				return ErrVal(fmt.Sprintf("%v is not a valid "+t.Name+" (%s)", v, t.DescribeRule()), t)
			}
		} else {
			for _, c := range t.Constraints {
				if c.Kind == "range" && !c.IsFloat {
					if v < c.MinInt || v > c.MaxInt {
						return ErrVal(fmt.Sprintf("%s value %d outside %d..%d", t.Name, v, c.MinInt, c.MaxInt), t)
					}
				}
			}
		}
		return OkVal(NamedVal{TypeName: t.Name, Val: v, OK: true}, t)

	case types.KString:
		v := raw.(string)
		if t.IsUnion {
			matched := false
			for _, l := range t.Literals {
				if l.Kind == ast.LitString && v == l.Str {
					matched = true
					break
				}
			}
			if !matched {
				return ErrVal(fmt.Sprintf("%v is not a valid "+t.Name+" (%s)", v, t.DescribeRule()), t)
			}
		} else {
			for _, c := range t.Constraints {
				switch c.Kind {
				case "nonempty":
					if v == "" {
						return ErrVal(t.Name+" must not be empty", t)
					}
				case "len":
					if n := rt.RuneLen(v); n < c.MinInt || n > c.MaxInt {
						return ErrVal(fmt.Sprintf("%s length %d outside %d..%d", t.Name, n, c.MinInt, c.MaxInt), t)
					}
				case "min_len":
					if n := rt.RuneLen(v); n < c.MinInt {
						return ErrVal(fmt.Sprintf("%s length %d below %d", t.Name, n, c.MinInt), t)
					}
				case "max_len":
					if n := rt.RuneLen(v); n > c.MaxInt {
						return ErrVal(fmt.Sprintf("%s length %d above %d", t.Name, n, c.MaxInt), t)
					}
				case "pattern":
					if !compiledRegex(c.Arg).MatchString(v) {
						return ErrVal(fmt.Sprintf("%s value %q violates %s", t.Name, v, types.FormatConstraint(c)), t)
					}
				case "contains":
					if !strings.Contains(v, c.Arg) {
						return ErrVal(fmt.Sprintf("%s value %q violates %s", t.Name, v, types.FormatConstraint(c)), t)
					}
				case "prefix":
					if !strings.HasPrefix(v, c.Arg) {
						return ErrVal(fmt.Sprintf("%s value %q violates %s", t.Name, v, types.FormatConstraint(c)), t)
					}
				case "suffix":
					if !strings.HasSuffix(v, c.Arg) {
						return ErrVal(fmt.Sprintf("%s value %q violates %s", t.Name, v, types.FormatConstraint(c)), t)
					}
				}
			}
		}
		return OkVal(NamedVal{TypeName: t.Name, Val: v, OK: true}, t)

	case types.KBool:
		v := raw.(bool)
		if t.IsUnion {
			matched := false
			for _, l := range t.Literals {
				if l.Kind == ast.LitBool && v == l.Bool {
					matched = true
					break
				}
			}
			if !matched {
				return ErrVal(fmt.Sprintf("%v is not a valid "+t.Name+" (%s)", v, t.DescribeRule()), t)
			}
		}
		return OkVal(NamedVal{TypeName: t.Name, Val: v, OK: true}, t)
	}
	return ErrVal("unsupported named base type for "+t.Name, t)
}

func mustNamed(t *types.Type, raw any) NamedVal {
	r := parseNamed(t, raw)
	if !r.IsOk {
		panic(fmt.Sprintf("Probatio Ire invariant violation for %s: %s", t.Name, r.Err))
	}
	return r.Val.(NamedVal)
}

func asInt64(v any) int64 {
	if nv, ok := v.(NamedVal); ok {
		v = nv.Value()
	}
	switch x := v.(type) {
	case int64:
		return x
	case int:
		return int64(x)
	default:
		panic(fmt.Sprintf("Probatio Ire eval error: expected int64, got %T", v))
	}
}

func asFloat64(v any) float64 {
	if nv, ok := v.(NamedVal); ok {
		v = nv.Value()
	}
	switch x := v.(type) {
	case float64:
		return x
	case int64:
		return float64(x)
	case int:
		return float64(x)
	default:
		panic(fmt.Sprintf("Probatio Ire eval error: expected float64, got %T", v))
	}
}

func asString(v any) string {
	if nv, ok := v.(NamedVal); ok {
		v = nv.Value()
	}
	return v.(string)
}

func asBool(v any) bool {
	if nv, ok := v.(NamedVal); ok {
		v = nv.Value()
	}
	return v.(bool)
}

func applyCoercion(val any, c checker.Coercion, srcType *types.Type, alreadyNarrowed bool) any {
	switch c.Kind {
	case checker.CoerceBoxNamed:
		inner := val
		if nv, ok := inner.(NamedVal); ok {
			inner = nv.Value()
		}
		if c.Target.Base == types.KFloat {
			inner = asFloat64(inner)
		}
		return mustNamed(c.Target, inner)
	case checker.CoerceUnboxNamed:
		if nv, ok := val.(NamedVal); ok {
			return nv.Value()
		}
		return val
	case checker.CoerceWrapSome:
		return SomeVal(val, c.Target.Elem)
	case checker.CoerceBoxAndSome:
		inner := val
		if nv, ok := inner.(NamedVal); ok {
			inner = nv.Value()
		}
		if c.Target.Elem.Base == types.KFloat {
			inner = asFloat64(inner)
		}
		boxed := mustNamed(c.Target.Elem, inner)
		return SomeVal(boxed, c.Target.Elem)
	case checker.CoerceUnwrapNarrowed:
		if alreadyNarrowed {
			return val
		}
		return val.(OptionVal).Unwrap()
	case checker.CoerceIntToFloat:
		return asFloat64(val)
	case checker.CoerceEmptyList:
		return NewListVal(c.Target.Elem)
	case checker.CoerceEmptyMap:
		return NewMapVal(c.Target.Elem, nil)
	default:
		return val
	}
}

func decodeNodeValue(node *rt.JsonNode, t *types.Type, label string) ResultVal {
	switch t.Kind {
	case types.KString:
		if node.Kind != rt.JSONString {
			return ErrVal(label+": expected string", t)
		}
		return OkVal(node.Str, t)
	case types.KInt:
		if node.Kind != rt.JSONNumber {
			return ErrVal(label+": expected integer", t)
		}
		iv, err := strconv.ParseInt(string(node.Raw), 10, 64)
		if err != nil {
			return ErrVal(label+": invalid int64 "+string(node.Raw), t)
		}
		return OkVal(iv, t)
	case types.KFloat:
		if node.Kind != rt.JSONNumber {
			return ErrVal(label+": expected number", t)
		}
		fv, err := strconv.ParseFloat(string(node.Raw), 64)
		if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
			return ErrVal(label+": invalid float64 "+string(node.Raw), t)
		}
		return OkVal(fv, t)
	case types.KBool:
		if node.Kind != rt.JSONBool {
			return ErrVal(label+": expected bool", t)
		}
		return OkVal(node.Bool, t)
	case types.KNamed:
		b := decodeNodeValue(node, &types.Type{Kind: t.Base}, label)
		if !b.IsOk {
			return ErrVal(b.Err, t)
		}
		r := parseNamed(t, b.Val)
		if !r.IsOk {
			return ErrVal(label+": "+r.Err, t)
		}
		return r
	default:
		return ErrVal(label+": unsupported field type", t)
	}
}

func encodeValueJSON(v any, t *types.Type) []byte {
	switch t.Kind {
	case types.KString:
		return rt.EncodeJSONString(asString(v))
	case types.KInt:
		return []byte(strconv.FormatInt(asInt64(v), 10))
	case types.KFloat:
		return rt.EncodeJSONFloat(asFloat64(v))
	case types.KBool:
		return []byte(strconv.FormatBool(asBool(v)))
	case types.KNamed:
		return encodeValueJSON(v.(NamedVal).Value(), &types.Type{Kind: t.Base})
	case types.KOption:
		o := v.(OptionVal)
		if !o.Some {
			return []byte("null")
		}
		return encodeValueJSON(o.Val, t.Elem)
	default:
		return []byte("null")
	}
}

func validateSchemaRoot(sc *checker.SchemaInfo, root *rt.JsonNode) error {
	var errs []string
	for _, f := range sc.Fields {
		node, ok := root.GetPath(f.Path)
		if !ok {
			if !f.Optional {
				errs = append(errs, f.Path+": missing required field")
			}
			continue
		}
		if node.Kind == rt.JSONNull {
			if !f.Optional {
				errs = append(errs, f.Path+": null is not allowed for non-optional field")
			}
			continue
		}
		inner := f.Type
		if inner.Kind == types.KOption {
			inner = inner.Elem
		}
		if r := decodeNodeValue(node, inner, f.Path); !r.IsOk {
			errs = append(errs, r.Err)
		}
	}
	if len(errs) > 0 {
		return fmt.Errorf("%s", strings.Join(errs, "; "))
	}
	return nil
}

func evalLiteral(l ast.Literal) any {
	switch l.Kind {
	case ast.LitString:
		return l.Str
	case ast.LitInt:
		return l.Int
	case ast.LitFloat:
		return l.Float
	case ast.LitBool:
		return l.Bool
	default:
		return rt.Unit{}
	}
}

func evalEqual(a, b any) bool {
	if na, ok := a.(NamedVal); ok {
		if nb, ok2 := b.(NamedVal); ok2 {
			return na.TypeName == nb.TypeName && evalEqual(na.Value(), nb.Value())
		}
		a = na.Value()
	}
	if nb, ok := b.(NamedVal); ok {
		b = nb.Value()
	}
	switch x := a.(type) {
	case int64:
		return x == asInt64(b)
	case uint64:
		return x == b.(uint64)
	case float64:
		return x == asFloat64(b)
	case string:
		return x == asString(b)
	case bool:
		return x == asBool(b)
	case rt.Unit:
		_, ok := b.(rt.Unit)
		return ok
	case OptionVal:
		y, ok := b.(OptionVal)
		if !ok || x.Some != y.Some {
			return false
		}
		if !x.Some {
			return true
		}
		return evalEqual(x.Val, y.Val)
	case ResultVal:
		y, ok := b.(ResultVal)
		if !ok || x.IsOk != y.IsOk {
			return false
		}
		if !x.IsOk {
			return x.Err == y.Err
		}
		return evalEqual(x.Val, y.Val)
	case StructVal:
		y, ok := b.(StructVal)
		if !ok || x.TypeName != y.TypeName || len(x.FieldOrder) != len(y.FieldOrder) {
			return false
		}
		for _, fn := range x.FieldOrder {
			if !evalEqual(x.Fields[fn], y.Fields[fn]) {
				return false
			}
		}
		return true
	default:
		return a == b
	}
}
