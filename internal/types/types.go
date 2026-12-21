package types

import (
	"fmt"
	"math"
	"regexp"
	"strconv"
	"strings"
	"unicode/utf8"

	"probatio-ire/internal/ast"
)

type Kind int

const (
	KInvalid Kind = iota
	KUnit
	KString
	KInt
	KFloat
	KBool
	KError
	KJsonVal
	KJsonView
	KNamed  // refined or union type with sealed Go struct box
	KStruct // immutable record struct
	KOption // Elem?
	KResult // Result<Elem, Error>
	KList   // List<Elem>
	KMap    // Map<string, Elem>
	KBytes  // bytes ([]byte with defensive copy at FFI)
	KUint64 // uint64
	KOpaque // sealed opaque wrapper around a Go type
)

type Type struct {
	Kind        Kind
	Name        string // for KNamed / KStruct
	Elem        *Type  // for KOption / KResult / KList / KMap
	Base        Kind   // underlying primitive for KNamed (KString, KInt, KFloat)
	IsUnion     bool
	Literals    []ast.Literal
	Constraints []ast.Constraint
	CompiledRE  map[int]*regexp.Regexp
	Fields      []StructField // for KStruct
	FieldMap    map[string]StructField
	GoPkg       string // for KOpaque
	GoType      string // for KOpaque
	IsPointer   bool   // for KOpaque
}

type StructField struct {
	Name string
	Type *Type
}

var (
	TInvalid  = &Type{Kind: KInvalid, Name: "<invalid>"}
	TUnit     = &Type{Kind: KUnit, Name: "Unit"}
	TString   = &Type{Kind: KString, Name: "string"}
	TInt      = &Type{Kind: KInt, Name: "int"}
	TFloat    = &Type{Kind: KFloat, Name: "float64"}
	TBool     = &Type{Kind: KBool, Name: "bool"}
	TError    = &Type{Kind: KError, Name: "Error"}
	TJsonVal  = &Type{Kind: KJsonVal, Name: "JsonVal"}
	TJsonView = &Type{Kind: KJsonView, Name: "JsonView"}
	TBytes    = &Type{Kind: KBytes, Name: "bytes"}
	TUint64   = &Type{Kind: KUint64, Name: "uint64"}
)

// IsCloneableOpaquePtr reports whether *goPkg.goType has a verified deep-copy clone hook in sealed.
func IsCloneableOpaquePtr(goPkg, goType string) bool {
	switch goPkg + "." + goType {
	case "math/big.Int", "math/big.Rat", "math/big.Float", "regexp.Regexp":
		return true
	}
	return false
}

func Option(elem *Type) *Type { return &Type{Kind: KOption, Elem: elem} }
func Result(ok *Type) *Type   { return &Type{Kind: KResult, Elem: ok} }
func List(elem *Type) *Type   { return &Type{Kind: KList, Elem: elem} }
func Map(val *Type) *Type     { return &Type{Kind: KMap, Elem: val} }

func (t *Type) String() string {
	if t == nil {
		return "<nil>"
	}
	switch t.Kind {
	case KInvalid, KUnit, KString, KInt, KFloat, KBool, KError, KJsonVal, KJsonView, KBytes, KUint64, KNamed, KStruct, KOpaque:
		return t.Name
	case KOption:
		return t.Elem.String() + "?"
	case KResult:
		return "Result<" + t.Elem.String() + ", Error>"
	case KList:
		return "List<" + t.Elem.String() + ">"
	case KMap:
		return "Map<string, " + t.Elem.String() + ">"
	default:
		return "<unknown>"
	}
}

func (t *Type) PrimitiveKind() Kind {
	if t == nil {
		return KInvalid
	}
	if t.Kind == KNamed {
		return t.Base
	}
	return t.Kind
}

func Equal(a, b *Type) bool {
	if a == nil || b == nil {
		return false
	}
	if a.Kind != b.Kind {
		return false
	}
	switch a.Kind {
	case KNamed, KStruct, KOpaque:
		return a.Name == b.Name
	case KOption, KResult, KList, KMap:
		return Equal(a.Elem, b.Elem)
	default:
		return true
	}
}

// DescribeRule renders a deterministic human- and diff-friendly summary of a KNamed type.
func (t *Type) DescribeRule() string {
	if t.Kind != KNamed {
		return t.String()
	}
	if t.IsUnion {
		parts := make([]string, len(t.Literals))
		for i, l := range t.Literals {
			parts[i] = FormatLiteral(l)
		}
		return strings.Join(parts, " | ")
	}
	base := PrimitiveName(t.Base)
	if len(t.Constraints) == 0 {
		return base
	}
	parts := make([]string, len(t.Constraints))
	for i, c := range t.Constraints {
		parts[i] = FormatConstraint(c)
	}
	return base + " where " + strings.Join(parts, ", ")
}

func PrimitiveName(k Kind) string {
	switch k {
	case KString:
		return "string"
	case KInt:
		return "int"
	case KFloat:
		return "float64"
	case KBool:
		return "bool"
	default:
		return "<unknown>"
	}
}

func FormatLiteral(l ast.Literal) string {
	switch l.Kind {
	case ast.LitString:
		return strconv.Quote(l.Str)
	case ast.LitInt:
		return strconv.FormatInt(l.Int, 10)
	case ast.LitFloat:
		if l.Raw != "" {
			return l.Raw
		}
		return strconv.FormatFloat(l.Float, 'g', -1, 64)
	case ast.LitBool:
		return strconv.FormatBool(l.Bool)
	default:
		return ""
	}
}

func FormatConstraint(c ast.Constraint) string {
	switch c.Kind {
	case "nonempty":
		return "nonempty"
	case "len":
		return fmt.Sprintf("len(%d..%d)", c.MinInt, c.MaxInt)
	case "range":
		if c.IsFloat {
			return fmt.Sprintf("%g..%g", c.MinFlt, c.MaxFlt)
		}
		return fmt.Sprintf("%d..%d", c.MinInt, c.MaxInt)
	case "min_len":
		return fmt.Sprintf("min_len(%d)", c.MinInt)
	case "max_len":
		return fmt.Sprintf("max_len(%d)", c.MaxInt)
	case "pattern", "contains", "prefix", "suffix":
		return fmt.Sprintf("%s(%s)", c.Kind, strconv.Quote(c.Arg))
	default:
		return c.Kind
	}
}

// CheckString validates s against a KNamed string union/refined type.
func (t *Type) CheckString(s string) (bool, string) {
	if t.Kind != KNamed || t.Base != KString {
		return false, fmt.Sprintf("expected %s, got string", t.String())
	}
	if t.IsUnion {
		for _, l := range t.Literals {
			if l.Str == s {
				return true, ""
			}
		}
		return false, fmt.Sprintf("%q is not in %s (%s)", s, t.Name, t.DescribeRule())
	}
	runeLen := int64(utf8.RuneCountInString(s))
	for i, c := range t.Constraints {
		switch c.Kind {
		case "nonempty":
			if s == "" {
				return false, fmt.Sprintf("empty string violates %s", t.Name)
			}
		case "len":
			if runeLen < c.MinInt || runeLen > c.MaxInt {
				return false, fmt.Sprintf("string length %d violates %s (%s)", runeLen, t.Name, FormatConstraint(c))
			}
		case "min_len":
			if runeLen < c.MinInt {
				return false, fmt.Sprintf("string length %d violates %s (%s)", runeLen, t.Name, FormatConstraint(c))
			}
		case "max_len":
			if runeLen > c.MaxInt {
				return false, fmt.Sprintf("string length %d violates %s (%s)", runeLen, t.Name, FormatConstraint(c))
			}
		case "pattern":
			re := t.CompiledRE[i]
			if re == nil || !re.MatchString(s) {
				return false, fmt.Sprintf("%q violates %s (%s)", s, t.Name, FormatConstraint(c))
			}
		case "contains":
			if !strings.Contains(s, c.Arg) {
				return false, fmt.Sprintf("%q violates %s (%s)", s, t.Name, FormatConstraint(c))
			}
		case "prefix":
			if !strings.HasPrefix(s, c.Arg) {
				return false, fmt.Sprintf("%q violates %s (%s)", s, t.Name, FormatConstraint(c))
			}
		case "suffix":
			if !strings.HasSuffix(s, c.Arg) {
				return false, fmt.Sprintf("%q violates %s (%s)", s, t.Name, FormatConstraint(c))
			}
		}
	}
	return true, ""
}

// CheckInt validates v against a KNamed int (or float64) union/refined type.
func (t *Type) CheckInt(v int64) (bool, string) {
	if t.Kind != KNamed {
		return false, fmt.Sprintf("expected %s, got int", t.String())
	}
	if t.Base == KFloat {
		return t.CheckFloat(float64(v))
	}
	if t.Base != KInt {
		return false, fmt.Sprintf("expected %s, got int", t.String())
	}
	if t.IsUnion {
		for _, l := range t.Literals {
			if l.Int == v {
				return true, ""
			}
		}
		return false, fmt.Sprintf("%d is not in %s (%s)", v, t.Name, t.DescribeRule())
	}
	for _, c := range t.Constraints {
		if c.Kind == "range" {
			if v < c.MinInt || v > c.MaxInt {
				return false, fmt.Sprintf("%d is outside %s (%s)", v, t.Name, FormatConstraint(c))
			}
		}
	}
	return true, ""
}

// CheckFloat validates v against a KNamed float64 refined type.
func (t *Type) CheckFloat(v float64) (bool, string) {
	if t.Kind != KNamed || t.Base != KFloat {
		return false, fmt.Sprintf("expected %s, got float64", t.String())
	}
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return false, fmt.Sprintf("%g is not a finite float64 for %s", v, t.Name)
	}
	for _, c := range t.Constraints {
		if c.Kind == "range" {
			if math.IsNaN(v) || v < c.MinFlt || v > c.MaxFlt {
				return false, fmt.Sprintf("%g is outside %s (%s)", v, t.Name, FormatConstraint(c))
			}
		}
	}
	return true, ""
}

// CheckBool validates v against a KNamed bool union/refined type.
func (t *Type) CheckBool(v bool) (bool, string) {
	if t.Kind != KNamed || t.Base != KBool {
		return false, fmt.Sprintf("expected %s, got bool", t.String())
	}
	if t.IsUnion {
		for _, l := range t.Literals {
			if l.Bool == v {
				return true, ""
			}
		}
		return false, fmt.Sprintf("%v is not in %s (%s)", v, t.Name, t.DescribeRule())
	}
	return true, ""
}

// IsOnlyNonEmpty reports whether t is a refined string whose sole constraint is nonempty.
func (t *Type) IsOnlyNonEmpty() bool {
	return t != nil && t.Kind == KNamed && t.Base == KString && !t.IsUnion &&
		len(t.Constraints) == 1 && t.Constraints[0].Kind == "nonempty"
}

// GuaranteesNonEmpty reports whether every valid inhabitant of t is a non-empty string.
func (t *Type) GuaranteesNonEmpty() bool {
	if t == nil || t.Kind != KNamed || t.Base != KString {
		return false
	}
	if t.IsUnion {
		for _, l := range t.Literals {
			if l.Str == "" {
				return false
			}
		}
		return len(t.Literals) > 0
	}
	for _, c := range t.Constraints {
		if c.Kind == "nonempty" || (c.Kind == "len" && c.MinInt >= 1) ||
			((c.Kind == "contains" || c.Kind == "prefix" || c.Kind == "suffix") && c.Arg != "") {
			return true
		}
	}
	return false
}
