package rt

import (
	"encoding/hex"
	"fmt"
	"math"
	"math/big"
	"runtime"
	"sort"
	"strconv"
	"strings"
)

// TagKeyer is implemented by runtime algebraic wrappers and compiler-generated
// sealed wrapper types to yield a canonical, injective, type-tagged key
// suitable for bound proof tag witnesses. Concrete types are dispatched via
// type switches and generated TagKeyers; generic wrapper type tags and the
// fallback branch use fmt.Sprintf("%T" / "%#v"), which calls reflect internally.
type TagKeyer interface {
	TagKey() string
}

// TagKey returns an injective, type-tagged key for Option[T].
func (o Option[T]) TagKey() string {
	typeName := fmt.Sprintf("%T", o)
	if !o.Some {
		return taggedKey("opt_none", typeName)
	}
	return taggedKey("opt_some", taggedKey("t", typeName)+encodeCanonicalValue(o.Val))
}

// TagKey returns an injective, type-tagged key for Result[T].
func (r Result[T]) TagKey() string {
	typeName := fmt.Sprintf("%T", r)
	if !r.IsOk {
		return taggedKey("res_err", taggedKey("t", typeName)+taggedKey("str", r.Err))
	}
	return taggedKey("res_ok", taggedKey("t", typeName)+encodeCanonicalValue(r.Val))
}

// TagKey returns an injective, value-based canonical key for List[T].
func (l List[T]) TagKey() string {
	typeName := fmt.Sprintf("%T", l)
	return taggedKey("list", taggedKey("t", typeName)+CanonicalSliceKey(l.Items))
}

// TagKey returns an injective, value-based canonical key for Map[V].
func (m Map[V]) TagKey() string {
	typeName := fmt.Sprintf("%T", m)
	return taggedKey("rtmap", taggedKey("t", typeName)+CanonicalMapKey(m.Entries))
}

// TagKey returns a value-based canonical JSON key for JsonView without leaking pointer addresses.
func (v JsonView) TagKey() string {
	if v.root == nil {
		return taggedKey("jsonview_nil", "")
	}
	var b strings.Builder
	writeCanonicalJSONNode(&b, v.root)
	return taggedKey("jsonview", b.String())
}

func isTypedNilKeyerPanic(r any, orig any, typeName string) bool {
	if !strings.HasPrefix(typeName, "*") || fmt.Sprintf("%p", orig) != "0x0" {
		return false
	}
	rerr, ok := r.(runtime.Error)
	if !ok {
		return false
	}
	msg := rerr.Error()
	return msg == "runtime error: invalid memory address or nil pointer dereference" ||
		(strings.HasPrefix(msg, "value method ") && strings.Contains(msg, " called using nil *"))
}

func safeCallTagKey(tk TagKeyer, orig any) (out string) {
	defer func() {
		if r := recover(); r != nil {
			typeName := fmt.Sprintf("%T", orig)
			if isTypedNilKeyerPanic(r, orig, typeName) {
				out = taggedKey("nil_keyer", typeName)
				return
			}
			panic(r)
		}
	}()
	return taggedKey("keyer", tk.TagKey())
}

// CanonicalTagKey produces a prefix-free, length-delimited, type-tagged encoding
// for one or more bound proof tag arguments. Distinct types or field/argument
// boundaries cannot collide (unlike ToString concatenation).
func CanonicalTagKey(args ...any) string {
	var b strings.Builder
	b.WriteString("tuple:")
	b.WriteString(strconv.Itoa(len(args)))
	b.WriteByte('(')
	for _, a := range args {
		enc := encodeCanonicalValue(a)
		b.WriteString(strconv.Itoa(len(enc)))
		b.WriteByte(':')
		b.WriteString(enc)
		b.WriteByte(';')
	}
	b.WriteByte(')')
	return b.String()
}

// CanonicalNamedKey encodes a named or opaque wrapper type together with its inner payload.
func CanonicalNamedKey(typeName string, v any) string {
	return taggedKey("named", taggedKey("t", typeName)+encodeCanonicalValue(v))
}

// CanonicalStructKey encodes a sealed struct type name and its ordered field values.
func CanonicalStructKey(typeName string, fields ...any) string {
	return taggedKey("struct", taggedKey("t", typeName)+CanonicalTagKey(fields...))
}

// CanonicalSliceKey encodes any typed slice with length-delimited elements.
func CanonicalSliceKey[T any](s []T) string {
	typeID := fmt.Sprintf("%T", s)
	if s == nil {
		return taggedKey("slice_nil", typeID)
	}
	var b strings.Builder
	b.WriteString(taggedKey("t", typeID))
	b.WriteString(strconv.Itoa(len(s)))
	b.WriteByte('[')
	for _, elem := range s {
		enc := encodeCanonicalValue(elem)
		b.WriteString(strconv.Itoa(len(enc)))
		b.WriteByte(':')
		b.WriteString(enc)
		b.WriteByte(';')
	}
	b.WriteByte(']')
	return taggedKey("slice", b.String())
}

// CanonicalMapKey encodes any typed map canonically in sorted encoded-key order.
func CanonicalMapKey[K comparable, V any](m map[K]V) string {
	typeID := fmt.Sprintf("%T", m)
	if m == nil {
		return taggedKey("map_nil", typeID)
	}
	type kv struct{ k, v string }
	entries := make([]kv, 0, len(m))
	for k, v := range m {
		entries = append(entries, kv{
			k: encodeCanonicalValue(k),
			v: encodeCanonicalValue(v),
		})
	}
	sort.Slice(entries, func(i, j int) bool {
		if entries[i].k != entries[j].k {
			return entries[i].k < entries[j].k
		}
		return entries[i].v < entries[j].v
	})
	var b strings.Builder
	b.WriteString(taggedKey("t", typeID))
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
	return taggedKey("map", b.String())
}

func taggedKey(kind, payload string) string {
	var b strings.Builder
	b.Grow(len(kind) + len(payload) + 12)
	b.WriteString(kind)
	b.WriteByte('#')
	b.WriteString(strconv.Itoa(len(payload)))
	b.WriteByte(':')
	b.WriteString(payload)
	return b.String()
}

func encodeCanonicalValue(v any) string {
	if v == nil {
		return taggedKey("nil", "")
	}
	if tk, ok := v.(TagKeyer); ok {
		return safeCallTagKey(tk, v)
	}
	switch x := v.(type) {
	case string:
		return taggedKey("str", x)
	case []byte:
		if x == nil {
			return taggedKey("bytes_nil", "")
		}
		return taggedKey("bytes", hex.EncodeToString(x))
	case bool:
		if x {
			return taggedKey("bool", "1")
		}
		return taggedKey("bool", "0")
	case int64:
		return taggedKey("i64", strconv.FormatInt(x, 10))
	case int:
		return taggedKey("i64", strconv.FormatInt(int64(x), 10))
	case uint64:
		return taggedKey("u64", strconv.FormatUint(x, 10))
	case float64:
		if math.IsNaN(x) {
			return taggedKey("f64", "nan")
		}
		// Preserve distinct IEEE-754 bit patterns for +0.0 and -0.0 so witness
		// keys remain strictly injective even under sign-sensitive operations
		// (e.g., math.Signbit or division by zero).
		return taggedKey("f64", fmt.Sprintf("%016x", math.Float64bits(x)))
	case Unit:
		return taggedKey("unit", "")
	case JsonVal:
		canon, ok := canonicalStrictJSON(x.Raw)
		if !ok {
			return taggedKey("json_raw", string(x.Raw))
		}
		return taggedKey("json", canon)
	case [][]byte:
		return CanonicalSliceKey(x)
	case []string:
		return CanonicalSliceKey(x)
	case []int64:
		return CanonicalSliceKey(x)
	case []int:
		return CanonicalSliceKey(x)
	case []uint64:
		return CanonicalSliceKey(x)
	case []float64:
		return CanonicalSliceKey(x)
	case []bool:
		return CanonicalSliceKey(x)
	case []Unit:
		return CanonicalSliceKey(x)
	case []JsonVal:
		return CanonicalSliceKey(x)
	case []any:
		return CanonicalSliceKey(x)
	case map[string]string:
		return CanonicalMapKey(x)
	case map[string]int:
		return CanonicalMapKey(x)
	case map[string][]byte:
		return CanonicalMapKey(x)
	case map[string]int64:
		return CanonicalMapKey(x)
	case map[string]float64:
		return CanonicalMapKey(x)
	case map[string]bool:
		return CanonicalMapKey(x)
	case map[string]JsonVal:
		return CanonicalMapKey(x)
	case map[string]any:
		return CanonicalMapKey(x)
	default:
		return taggedKey("other", taggedKey("t", fmt.Sprintf("%T", v))+fmt.Sprintf("%#v", v))
	}
}

// CanonicalJSONKey returns a deterministic, injective canonical encoding of
// strict RFC 8259 JSON bytes. It ignores insignificant whitespace, sorts object
// keys in UTF-8 lexicographic order, unifies equivalent string escapes, and
// normalizes numbers mathematically with arbitrary-precision exponents so
// integers above 2^53 (9007199254740992) never lose precision.
// If raw is not valid strict JSON, it returns a distinct length-prefixed raw tag.
func CanonicalJSONKey(raw []byte) string {
	if canon, ok := canonicalStrictJSON(raw); ok {
		return taggedKey("json", canon)
	}
	return taggedKey("json_raw", string(raw))
}

func canonicalStrictJSON(raw []byte) (string, bool) {
	node, err := ParseStrictJSON(raw)
	if err != nil {
		return "", false
	}
	var b strings.Builder
	writeCanonicalJSONNode(&b, node)
	return b.String(), true
}

func writeCanonicalJSONNode(b *strings.Builder, n *JsonNode) {
	if n == nil {
		b.WriteString("null")
		return
	}
	switch n.Kind {
	case JSONNull:
		b.WriteString("null")
	case JSONBool:
		if n.Bool {
			b.WriteString("true")
		} else {
			b.WriteString("false")
		}
	case JSONNumber:
		b.WriteString(taggedKey("num", canonicalJSONNumber(string(n.Raw))))
	case JSONString:
		b.WriteString(taggedKey("s", n.Str))
	case JSONArray:
		b.WriteByte('a')
		b.WriteString(strconv.Itoa(len(n.Elems)))
		b.WriteByte('[')
		for _, elem := range n.Elems {
			writeCanonicalJSONNode(b, elem)
			b.WriteByte(';')
		}
		b.WriteByte(']')
	case JSONObject:
		fields := make([]JSONField, len(n.Fields))
		copy(fields, n.Fields)
		sort.Slice(fields, func(i, j int) bool {
			return fields[i].Key < fields[j].Key
		})
		b.WriteByte('o')
		b.WriteString(strconv.Itoa(len(fields)))
		b.WriteByte('{')
		for _, f := range fields {
			b.WriteString(strconv.Itoa(len(f.Key)))
			b.WriteByte(':')
			b.WriteString(f.Key)
			b.WriteByte('=')
			writeCanonicalJSONNode(b, f.Node)
			b.WriteByte(';')
		}
		b.WriteByte('}')
	}
}

// canonicalJSONNumber maps every valid RFC 8259 JSON number bijectively onto
// its normalized exact decimal rational representation without IEEE-754 float64
// rounding or exponent-expansion memory blowup.
func canonicalJSONNumber(raw string) string {
	s := strings.TrimSpace(raw)
	neg := false
	if strings.HasPrefix(s, "-") {
		neg = true
		s = s[1:]
	}
	mant := s
	expStr := ""
	if idx := strings.IndexAny(s, "eE"); idx >= 0 {
		mant = s[:idx]
		expStr = s[idx+1:]
	}
	intPart := mant
	fracPart := ""
	if dot := strings.IndexByte(mant, '.'); dot >= 0 {
		intPart = mant[:dot]
		fracPart = mant[dot+1:]
	}
	digits := intPart + fracPart
	lead := 0
	for lead < len(digits) && digits[lead] == '0' {
		lead++
	}
	if lead == len(digits) {
		return "0"
	}
	trail := len(digits)
	for trail > lead && digits[trail-1] == '0' {
		trail--
	}
	sig := digits[lead:trail]
	trailingZeros := int64(len(digits) - trail)
	fracLen := int64(len(fracPart))

	exp := new(big.Int)
	if expStr != "" {
		if _, ok := exp.SetString(expStr, 10); !ok {
			return raw
		}
	}
	// Exact value = (-1)^neg * int(sig) * 10^(exp - fracLen + trailingZeros).
	// Normalized scientific exponent places the decimal point after sig[0].
	exp.Sub(exp, big.NewInt(fracLen))
	exp.Add(exp, big.NewInt(trailingZeros))
	exp.Add(exp, big.NewInt(int64(len(sig)-1)))

	var b strings.Builder
	if neg {
		b.WriteByte('-')
	}
	b.WriteByte(sig[0])
	if len(sig) > 1 {
		b.WriteByte('.')
		b.WriteString(sig[1:])
	}
	b.WriteByte('e')
	b.WriteString(exp.String())
	return b.String()
}
