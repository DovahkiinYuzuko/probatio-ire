package eval

import (
	"bytes"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"path"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

type externFn func(ei *checker.ExternInfo, args []any) (any, error)

var builtinExterns = map[string]externFn{
	// bytes
	"bytes.Contains": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.Contains(a[0].([]byte), a[1].([]byte)), nil
	},
	"bytes.Count": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(bytes.Count(a[0].([]byte), a[1].([]byte))), nil
	},
	"bytes.HasPrefix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.HasPrefix(a[0].([]byte), a[1].([]byte)), nil
	},
	"bytes.HasSuffix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.HasSuffix(a[0].([]byte), a[1].([]byte)), nil
	},
	"bytes.Index": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(bytes.Index(a[0].([]byte), a[1].([]byte))), nil
	},
	"bytes.LastIndex": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(bytes.LastIndex(a[0].([]byte), a[1].([]byte))), nil
	},
	"bytes.Repeat": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.Repeat(a[0].([]byte), int(asInt64(a[1]))), nil
	},
	"bytes.Replace": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.Replace(a[0].([]byte), a[1].([]byte), a[2].([]byte), int(asInt64(a[3]))), nil
	},
	"bytes.ReplaceAll": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.ReplaceAll(a[0].([]byte), a[1].([]byte), a[2].([]byte)), nil
	},
	"bytes.ToLower": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.ToLower(a[0].([]byte)), nil
	},
	"bytes.ToUpper": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.ToUpper(a[0].([]byte)), nil
	},
	"bytes.Trim": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.Trim(a[0].([]byte), asString(a[1])), nil
	},
	"bytes.TrimPrefix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.TrimPrefix(a[0].([]byte), a[1].([]byte)), nil
	},
	"bytes.TrimSpace": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.TrimSpace(a[0].([]byte)), nil
	},
	"bytes.TrimSuffix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bytes.TrimSuffix(a[0].([]byte), a[1].([]byte)), nil
	},

	// math
	"math.Abs": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Abs(asFloat64(a[0])), nil
	},
	"math.Ceil": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Ceil(asFloat64(a[0])), nil
	},
	"math.Floor": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Floor(asFloat64(a[0])), nil
	},
	"math.Max": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Max(asFloat64(a[0]), asFloat64(a[1])), nil
	},
	"math.Min": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Min(asFloat64(a[0]), asFloat64(a[1])), nil
	},
	"math.Mod": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Mod(asFloat64(a[0]), asFloat64(a[1])), nil
	},
	"math.Pow": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Pow(asFloat64(a[0]), asFloat64(a[1])), nil
	},
	"math.Round": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Round(asFloat64(a[0])), nil
	},
	"math.RoundToEven": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.RoundToEven(asFloat64(a[0])), nil
	},
	"math.Sqrt": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Sqrt(asFloat64(a[0])), nil
	},
	"math.Trunc": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.Trunc(asFloat64(a[0])), nil
	},
	"math.IsNaN": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.IsNaN(asFloat64(a[0])), nil
	},
	"math.IsInf": func(_ *checker.ExternInfo, a []any) (any, error) {
		return math.IsInf(asFloat64(a[0]), int(asInt64(a[1]))), nil
	},

	// math/big
	"math/big.NewInt": func(_ *checker.ExternInfo, a []any) (any, error) {
		return big.NewInt(asInt64(a[0])), nil
	},
	"math/big.NewRat": func(_ *checker.ExternInfo, a []any) (any, error) {
		return big.NewRat(asInt64(a[0]), asInt64(a[1])), nil
	},

	// math/bits
	"math/bits.OnesCount64": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(bits.OnesCount64(a[0].(uint64))), nil
	},
	"math/bits.LeadingZeros64": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(bits.LeadingZeros64(a[0].(uint64))), nil
	},
	"math/bits.TrailingZeros64": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(bits.TrailingZeros64(a[0].(uint64))), nil
	},
	"math/bits.Len64": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(bits.Len64(a[0].(uint64))), nil
	},
	"math/bits.Reverse64": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bits.Reverse64(a[0].(uint64)), nil
	},
	"math/bits.ReverseBytes64": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bits.ReverseBytes64(a[0].(uint64)), nil
	},
	"math/bits.RotateLeft64": func(_ *checker.ExternInfo, a []any) (any, error) {
		return bits.RotateLeft64(a[0].(uint64), int(asInt64(a[1]))), nil
	},

	// path
	"path.Base": func(_ *checker.ExternInfo, a []any) (any, error) {
		return path.Base(asString(a[0])), nil
	},
	"path.Clean": func(_ *checker.ExternInfo, a []any) (any, error) {
		return path.Clean(asString(a[0])), nil
	},
	"path.Dir": func(_ *checker.ExternInfo, a []any) (any, error) {
		return path.Dir(asString(a[0])), nil
	},
	"path.Ext": func(_ *checker.ExternInfo, a []any) (any, error) {
		return path.Ext(asString(a[0])), nil
	},
	"path.IsAbs": func(_ *checker.ExternInfo, a []any) (any, error) {
		return path.IsAbs(asString(a[0])), nil
	},
	"path.Match": func(_ *checker.ExternInfo, a []any) (any, error) {
		return path.Match(asString(a[0]), asString(a[1]))
	},

	// regexp
	"regexp.Compile": func(_ *checker.ExternInfo, a []any) (any, error) {
		return regexp.Compile(asString(a[0]))
	},
	"regexp.MatchString": func(_ *checker.ExternInfo, a []any) (any, error) {
		return regexp.MatchString(asString(a[0]), asString(a[1]))
	},

	// strconv
	"strconv.Atoi": func(_ *checker.ExternInfo, a []any) (any, error) {
		v, err := strconv.Atoi(asString(a[0]))
		return int64(v), err
	},
	"strconv.Itoa": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.Itoa(int(asInt64(a[0]))), nil
	},
	"strconv.ParseInt": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.ParseInt(asString(a[0]), int(asInt64(a[1])), int(asInt64(a[2])))
	},
	"strconv.FormatInt": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.FormatInt(asInt64(a[0]), int(asInt64(a[1]))), nil
	},
	"strconv.ParseUint": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.ParseUint(asString(a[0]), int(asInt64(a[1])), int(asInt64(a[2])))
	},
	"strconv.FormatUint": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.FormatUint(a[0].(uint64), int(asInt64(a[1]))), nil
	},
	"strconv.ParseFloat": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.ParseFloat(asString(a[0]), int(asInt64(a[1])))
	},
	"strconv.ParseBool": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.ParseBool(asString(a[0]))
	},
	"strconv.FormatBool": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.FormatBool(asBool(a[0])), nil
	},
	"strconv.Quote": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.Quote(asString(a[0])), nil
	},
	"strconv.Unquote": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strconv.Unquote(asString(a[0]))
	},

	// strings
	"strings.Contains": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.Contains(asString(a[0]), asString(a[1])), nil
	},
	"strings.Count": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(strings.Count(asString(a[0]), asString(a[1]))), nil
	},
	"strings.HasPrefix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.HasPrefix(asString(a[0]), asString(a[1])), nil
	},
	"strings.HasSuffix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.HasSuffix(asString(a[0]), asString(a[1])), nil
	},
	"strings.Index": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(strings.Index(asString(a[0]), asString(a[1]))), nil
	},
	"strings.LastIndex": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(strings.LastIndex(asString(a[0]), asString(a[1]))), nil
	},
	"strings.Join": func(_ *checker.ExternInfo, a []any) (any, error) {
		lv := a[0].(ListVal)
		ss := make([]string, len(lv.Items))
		for i, it := range lv.Items {
			ss[i] = asString(it)
		}
		return strings.Join(ss, asString(a[1])), nil
	},
	"strings.Repeat": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.Repeat(asString(a[0]), int(asInt64(a[1]))), nil
	},
	"strings.Replace": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.Replace(asString(a[0]), asString(a[1]), asString(a[2]), int(asInt64(a[3]))), nil
	},
	"strings.ReplaceAll": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.ReplaceAll(asString(a[0]), asString(a[1]), asString(a[2])), nil
	},
	"strings.Split": func(_ *checker.ExternInfo, a []any) (any, error) {
		parts := strings.Split(asString(a[0]), asString(a[1]))
		items := make([]any, len(parts))
		for i, p := range parts {
			items[i] = p
		}
		return NewListVal(types.TString, items...), nil
	},
	"strings.SplitN": func(_ *checker.ExternInfo, a []any) (any, error) {
		parts := strings.SplitN(asString(a[0]), asString(a[1]), int(asInt64(a[2])))
		items := make([]any, len(parts))
		for i, p := range parts {
			items[i] = p
		}
		return NewListVal(types.TString, items...), nil
	},
	"strings.ToLower": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.ToLower(asString(a[0])), nil
	},
	"strings.ToUpper": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.ToUpper(asString(a[0])), nil
	},
	"strings.Trim": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.Trim(asString(a[0]), asString(a[1])), nil
	},
	"strings.TrimLeft": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.TrimLeft(asString(a[0]), asString(a[1])), nil
	},
	"strings.TrimPrefix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.TrimPrefix(asString(a[0]), asString(a[1])), nil
	},
	"strings.TrimRight": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.TrimRight(asString(a[0]), asString(a[1])), nil
	},
	"strings.TrimSpace": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.TrimSpace(asString(a[0])), nil
	},
	"strings.TrimSuffix": func(_ *checker.ExternInfo, a []any) (any, error) {
		return strings.TrimSuffix(asString(a[0]), asString(a[1])), nil
	},

	// unicode/utf8
	"unicode/utf8.RuneCount": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(utf8.RuneCount(a[0].([]byte))), nil
	},
	"unicode/utf8.RuneCountInString": func(_ *checker.ExternInfo, a []any) (any, error) {
		return int64(utf8.RuneCountInString(asString(a[0]))), nil
	},
	"unicode/utf8.Valid": func(_ *checker.ExternInfo, a []any) (any, error) {
		return utf8.Valid(a[0].([]byte)), nil
	},
	"unicode/utf8.ValidString": func(_ *checker.ExternInfo, a []any) (any, error) {
		return utf8.ValidString(asString(a[0])), nil
	},
	"unicode/utf8.ValidRune": func(_ *checker.ExternInfo, a []any) (any, error) {
		return utf8.ValidRune(rune(asInt64(a[0]))), nil
	},
}

// CanInterpret reports whether cp can be directly executed by the Core IR interpreter
// without falling back to `go build`. When false, unsupported lists the Go extern
// symbols referenced by the program that are not registered in builtinExterns.
func CanInterpret(cp *checker.CheckedProgram) (bool, []string) {
	if cp == nil || cp.Core == nil {
		return false, []string{"<missing CoreProgram>"}
	}
	used := make(map[string]bool)
	var walk func([]checker.CoreStmt)
	walk = func(stmts []checker.CoreStmt) {
		for i := range stmts {
			st := &stmts[i]
			if st.Op == checker.CoreOpCall && st.CallKind == checker.CoreCallExtern {
				used[st.Text] = true
			}
			walk(st.RHSPrep)
			walk(st.LoopPrep)
			walk(st.Body)
			walk(st.Else)
			for j := range st.Branches {
				walk(st.Branches[j].Prep)
				walk(st.Branches[j].Body)
			}
			for j := range st.Arms {
				walk(st.Arms[j].Body)
			}
		}
	}
	for _, fn := range cp.Core.FuncOrder {
		if cf := cp.Core.Funcs[fn]; cf != nil {
			walk(cf.Body)
		}
	}
	var unsupported []string
	for localName := range used {
		ei, ok := cp.Externs[localName]
		if !ok || ei == nil || ei.Decl == nil {
			unsupported = append(unsupported, localName)
			continue
		}
		key := ei.Decl.GoPkg + "." + ei.Decl.GoSymbol
		if _, found := builtinExterns[key]; !found {
			unsupported = append(unsupported, key)
			continue
		}
		// LiftMode "bool" is currently only supported when a handler returns bool-tuple;
		// none of the registered stdlib functions use bool lift mode, so guard explicitly.
		if ei.Decl.LiftMode == "bool" {
			unsupported = append(unsupported, key+" (from bool)")
		}
	}
	if len(unsupported) > 0 {
		sort.Strings(unsupported)
		return false, unsupported
	}
	return true, nil
}

func invokeExtern(ei *checker.ExternInfo, rawArgs []any) any {
	key := ei.Decl.GoPkg + "." + ei.Decl.GoSymbol
	fn, ok := builtinExterns[key]
	if !ok {
		panic(fmt.Sprintf("Probatio Ire eval error: unsupported extern %q", key))
	}
	args := make([]any, len(rawArgs))
	for i, a := range rawArgs {
		goHint := ""
		if i < len(ei.Decl.Params) {
			goHint = ei.Decl.Params[i].GoType
		}
		args[i] = marshalExternArg(a, ei.Params[i], goHint)
	}
	res, err := fn(ei, args)

	switch ei.Decl.LiftMode {
	case "error":
		elem := ei.Return.Elem
		if elem.Kind == types.KUnit {
			if err != nil {
				return ErrVal(err.Error(), elem)
			}
			return OkVal(rt.Unit{}, elem)
		}
		if err != nil {
			return ErrVal(err.Error(), elem)
		}
		if elem.Kind == types.KNamed {
			return parseNamed(elem, res)
		}
		return OkVal(unmarshalExternVal(res, elem), elem)
	default:
		switch ei.Return.Kind {
		case types.KUnit:
			return rt.Unit{}
		case types.KResult:
			nt := ei.Return.Elem
			return parseNamed(nt, res)
		default:
			return unmarshalExternVal(res, ei.Return)
		}
	}
}

func marshalExternArg(v any, pt *types.Type, goHint string) any {
	if pt.Kind == types.KNamed {
		v = v.(NamedVal).Value()
		if pt.Base == types.KInt {
			return checkIntNarrow(asInt64(v), goHint)
		}
		return v
	}
	switch pt.Kind {
	case types.KInt:
		return checkIntNarrow(asInt64(v), goHint)
	case types.KBytes:
		return rt.CopyBytes(v.([]byte))
	case types.KOpaque:
		return v.(OpaqueVal).Unwrap()
	default:
		return cloneValue(v)
	}
}

func checkIntNarrow(n int64, goHint string) int64 {
	switch goHint {
	case "int32", "rune":
		if n < -2147483648 || n > 2147483647 {
			panic("integer overflow converting int64 to " + goHint)
		}
	case "uint8", "byte":
		if n < 0 || n > 255 {
			panic("integer overflow converting int64 to " + goHint)
		}
	}
	return n
}

func unmarshalExternVal(v any, rtT *types.Type) any {
	switch rtT.Kind {
	case types.KBytes:
		return rt.CopyBytes(v.([]byte))
	case types.KOpaque:
		return wrapOpaque(rtT, v)
	default:
		return v
	}
}
