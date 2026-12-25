package rt

import (
	"bytes"
	"fmt"
	"io"
	"math"
	"os"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"
)

// Unit represents Probatio Ire's empty return value.
type Unit struct{}

// Option represents T? with zero raw Go pointers.
type Option[T any] struct {
	Val  T
	Some bool
}

func Some[T any](v T) Option[T] { return Option[T]{Val: v, Some: true} }
func None[T any]() Option[T]    { return Option[T]{} }

func (o Option[T]) Unwrap() T {
	if !o.Some {
		panic("Probatio Ire internal error: unwrap on None Option")
	}
	return o.Val
}

func (o Option[T]) String() string {
	if !o.Some {
		return "None"
	}
	return "Some(" + ToString(o.Val) + ")"
}

// Result represents Result<T, Error>.
type Result[T any] struct {
	Val  T
	Err  string
	IsOk bool
}

func Ok[T any](v T) Result[T]       { return Result[T]{Val: v, IsOk: true} }
func Err[T any](e string) Result[T] { return Result[T]{Err: e, IsOk: false} }

func (r Result[T]) String() string {
	if !r.IsOk {
		return "Err(" + r.Err + ")"
	}
	return "Ok(" + ToString(r.Val) + ")"
}

// List wraps a Go slice safely so indexing returns Option[T] instead of panicking.
type List[T any] struct {
	Items []T
}

func NewList[T any](items ...T) List[T] {
	return List[T]{Items: CopySlice(items)}
}

func (l List[T]) Len() int64 { return int64(len(l.Items)) }

func (l List[T]) Get(idx int64) Option[T] {
	if idx < 0 || idx >= int64(len(l.Items)) {
		return None[T]()
	}
	return Some(l.Items[idx])
}

func (l List[T]) String() string {
	parts := make([]string, len(l.Items))
	for i, it := range l.Items {
		parts[i] = ToString(it)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func (l List[T]) Append(item T) List[T] {
	cp := make([]T, len(l.Items)+1)
	copy(cp, l.Items)
	cp[len(l.Items)] = item
	return List[T]{Items: cp}
}

// Map wraps a string-keyed map with safe copy-on-write Set and Option[V] lookup.
type Map[V any] struct {
	Entries map[string]V
}

func NewMap[V any](entries map[string]V) Map[V] {
	return Map[V]{Entries: CopyMap(entries)}
}

func (m Map[V]) Len() int64 { return int64(len(m.Entries)) }

func (m Map[V]) Get(key string) Option[V] {
	if m.Entries == nil {
		return None[V]()
	}
	v, ok := m.Entries[key]
	if !ok {
		return None[V]()
	}
	return Some(v)
}

func (m Map[V]) Has(key string) bool {
	if m.Entries == nil {
		return false
	}
	_, ok := m.Entries[key]
	return ok
}

func (m Map[V]) String() string {
	keys := make([]string, 0, len(m.Entries))
	for k := range m.Entries {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = strconv.Quote(k) + ": " + ToString(m.Entries[k])
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func (m Map[V]) Set(key string, val V) Map[V] {
	cp := make(map[string]V, len(m.Entries)+1)
	for k, v := range m.Entries {
		cp[k] = v
	}
	cp[key] = val
	return Map[V]{Entries: cp}
}

// JsonVal carries an already-encoded strict RFC 8259 JSON value slice.
type JsonVal struct {
	Raw []byte
}

func JsonStr(s string) JsonVal    { return JsonVal{Raw: EncodeJSONString(s)} }
func JsonInt(n int64) JsonVal     { return JsonVal{Raw: []byte(strconv.FormatInt(n, 10))} }
func JsonFloat(f float64) JsonVal { return JsonVal{Raw: EncodeJSONFloat(f)} }
func JsonBool(b bool) JsonVal     { return JsonVal{Raw: []byte(strconv.FormatBool(b))} }
func JsonNull() JsonVal           { return JsonVal{Raw: []byte("null")} }
func (j JsonVal) String() string  { return string(j.Raw) }

// JsonView holds a projected copy containing ONLY allowlisted JSON dot-paths.
// Disallowed keys are never loaded into the view and read back as None.
type JsonView struct {
	root *JsonNode
}

func (v JsonView) Has(dotKey string) bool {
	if v.root == nil {
		return false
	}
	_, ok := v.root.GetPath(dotKey)
	return ok
}

func (v JsonView) Get(dotKey string) Option[JsonVal] {
	if v.root == nil {
		return None[JsonVal]()
	}
	node, ok := v.root.GetPath(dotKey)
	if !ok {
		return None[JsonVal]()
	}
	raw := node.Bytes()
	cp := make([]byte, len(raw))
	copy(cp, raw)
	return Some(JsonVal{Raw: cp})
}

func (v JsonView) GetString(dotKey string) Option[string] {
	if v.root == nil {
		return None[string]()
	}
	node, ok := v.root.GetPath(dotKey)
	if !ok || node.Kind != JSONString {
		return None[string]()
	}
	return Some(node.Str)
}

func (v JsonView) GetInt(dotKey string) Option[int64] {
	if v.root == nil {
		return None[int64]()
	}
	node, ok := v.root.GetPath(dotKey)
	if !ok || node.Kind != JSONNumber {
		return None[int64]()
	}
	iv, err := strconv.ParseInt(string(node.Raw), 10, 64)
	if err != nil {
		return None[int64]()
	}
	return Some(iv)
}

func (v JsonView) GetBool(dotKey string) Option[bool] {
	if v.root == nil {
		return None[bool]()
	}
	node, ok := v.root.GetPath(dotKey)
	if !ok || node.Kind != JSONBool {
		return None[bool]()
	}
	return Some(node.Bool)
}

func RuneLen(s string) int64 { return int64(utf8.RuneCountInString(s)) }

func ToString(v any) string {
	switch x := v.(type) {
	case string:
		return x
	case int64:
		return strconv.FormatInt(x, 10)
	case uint64:
		return strconv.FormatUint(x, 10)
	case []byte:
		return string(x)
	case float64:
		return strconv.FormatFloat(x, 'g', -1, 64)
	case bool:
		return strconv.FormatBool(x)
	case Unit:
		return "()"
	case JsonVal:
		return string(x.Raw)
	case fmt.Stringer:
		return x.String()
	default:
		return fmt.Sprintf("%v", v)
	}
}

func SafeAdd(a, b int64) int64 {
	if (b > 0 && a > math.MaxInt64-b) || (b < 0 && a < math.MinInt64-b) {
		panic("probatio-ire runtime error: integer addition overflow")
	}
	return a + b
}

func SafeSub(a, b int64) int64 {
	if (b < 0 && a > math.MaxInt64+b) || (b > 0 && a < math.MinInt64+b) {
		panic("probatio-ire runtime error: integer subtraction overflow")
	}
	return a - b
}

func SafeMul(a, b int64) int64 {
	if a == 0 || b == 0 {
		return 0
	}
	if (a == math.MinInt64 && b == -1) || (b == math.MinInt64 && a == -1) {
		panic("probatio-ire runtime error: integer multiplication overflow")
	}
	res := a * b
	if res/a != b {
		panic("probatio-ire runtime error: integer multiplication overflow")
	}
	return res
}

func SafeNeg(a int64) int64 {
	if a == math.MinInt64 {
		panic("probatio-ire runtime error: integer negation overflow")
	}
	return -a
}

func SafeDiv(a, b int64) int64 {
	if b == 0 {
		panic("probatio-ire runtime error: integer division by zero")
	}
	if a == math.MinInt64 && b == -1 {
		panic("probatio-ire runtime error: integer division overflow")
	}
	return a / b
}

func SafeMod(a, b int64) int64 {
	if b == 0 {
		panic("probatio-ire runtime error: integer modulo by zero")
	}
	if a == math.MinInt64 && b == -1 {
		panic("probatio-ire runtime error: integer modulo overflow")
	}
	return a % b
}

var printWriter io.Writer

func PrintLine(v any) Unit {
	if printWriter != nil {
		fmt.Fprintln(printWriter, ToString(v))
		return Unit{}
	}
	fmt.Println(ToString(v))
	return Unit{}
}

// RuntimeFlags holds parsed runtime control flags for compiled Probatio Ire binaries.
type RuntimeFlags struct {
	DryRun    bool
	PlanOut   string
	TraceLock string
	UserArgs  []string
}

// ParseRuntimeFlags strips probatio-ire runner flags (--dry-run, --plan-out <path>,
// --trace-lock <path>) before forwarding remaining positional args to the program.
func ParseRuntimeFlags(argv []string) (RuntimeFlags, error) {
	var rf RuntimeFlags
	for i := 0; i < len(argv); i++ {
		a := argv[i]
		if a == "--" {
			rf.UserArgs = append(rf.UserArgs, argv[i+1:]...)
			break
		}
		if a == "--dry-run" {
			rf.DryRun = true
			continue
		}
		if a == "--plan-out" {
			if i+1 >= len(argv) {
				return rf, fmt.Errorf("--plan-out requires a file path")
			}
			i++
			rf.PlanOut = argv[i]
			rf.DryRun = true
			continue
		}
		if strings.HasPrefix(a, "--plan-out=") {
			rf.PlanOut = strings.TrimPrefix(a, "--plan-out=")
			rf.DryRun = true
			continue
		}
		if a == "--trace-lock" {
			if i+1 >= len(argv) {
				return rf, fmt.Errorf("--trace-lock requires a file path")
			}
			i++
			rf.TraceLock = argv[i]
			continue
		}
		if strings.HasPrefix(a, "--trace-lock=") {
			rf.TraceLock = strings.TrimPrefix(a, "--trace-lock=")
			continue
		}
		rf.UserArgs = append(rf.UserArgs, a)
	}
	return rf, nil
}

var programArgs []string

func SetProgramArgs(args []string) {
	if len(args) == 0 {
		programArgs = nil
		return
	}
	programArgs = CopySlice(args)
}

func EnvArg(idx int64) Option[string] {
	if idx < 0 || idx >= int64(len(programArgs)) {
		return None[string]()
	}
	return Some(programArgs[idx])
}

func EnvArgs() List[string] { return NewList(programArgs...) }

func ExitWithError(msg string) {
	fmt.Fprintln(os.Stderr, "error:", msg)
	os.Exit(1)
}

func CopyBytes(b []byte) []byte {
	if len(b) == 0 {
		return []byte{}
	}
	cp := make([]byte, len(b), len(b))
	copy(cp, b)
	return cp
}

// DeepCloner is implemented by runtime and caller container types that support
// reflect-free deep cloning when copied across runtime or FFI boundaries.
type DeepCloner interface {
	CloneAny() any
}

func (o Option[T]) CloneAny() any {
	if !o.Some {
		return Option[T]{}
	}
	return Option[T]{Val: deepCloneElem(o.Val), Some: true}
}

func (r Result[T]) CloneAny() any {
	if !r.IsOk {
		return Result[T]{Err: r.Err}
	}
	return Result[T]{Val: deepCloneElem(r.Val), IsOk: true}
}

func (l List[T]) CloneAny() any {
	return List[T]{Items: CopySlice(l.Items)}
}

func (m Map[V]) CloneAny() any {
	return Map[V]{Entries: CopyMap(m.Entries)}
}

func (j JsonVal) CloneAny() any {
	return JsonVal{Raw: CopyBytes(j.Raw)}
}

func (v JsonView) CloneAny() any {
	if v.root == nil {
		return JsonView{}
	}
	cloned, err := ParseStrictJSON(v.root.Bytes())
	if err != nil {
		return JsonView{}
	}
	return JsonView{root: cloned}
}

func deepCloneElem[T any](v T) T {
	if dc, ok := any(v).(DeepCloner); ok {
		return dc.CloneAny().(T)
	}
	switch x := any(v).(type) {
	case []byte:
		if x == nil {
			return v
		}
		return any(CopyBytes(x)).(T)
	case []string:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []int64:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []int:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []uint64:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []float64:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []bool:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []Unit:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []JsonVal:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]byte:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]string:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]int64:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]int:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]float64:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]bool:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]uint64:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case [][]JsonVal:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []map[string]string:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []map[string]int64:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []map[string]any:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case []any:
		if x == nil {
			return v
		}
		return any(CopySlice(x)).(T)
	case map[string][]byte:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]string:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]int64:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]int:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]float64:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]bool:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]JsonVal:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][]string:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][]int64:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][]int:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][]float64:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][]bool:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][]uint64:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][]JsonVal:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string][][]byte:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]map[string]string:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]uint64:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	case map[string]any:
		if x == nil {
			return v
		}
		return any(CopyMap(x)).(T)
	default:
		return v
	}
}

// CopySlice returns a capacity-tight copy of s, recursively cloning nested
// runtime containers (List, Map, Option, Result, JsonVal) and standard Go
// slice/map elements without using reflect.
func CopySlice[T any](s []T) []T {
	if len(s) == 0 {
		return []T{}
	}
	cp := make([]T, len(s), len(s))
	for i, v := range s {
		cp[i] = deepCloneElem(v)
	}
	return cp
}

func CopyListToSlice[T any](l List[T]) []T { return CopySlice(l.Items) }
func SliceToList[T any](s []T) List[T]     { return NewList(s...) }

func CopyListIntToGo(l List[int64]) []int {
	cp := make([]int, len(l.Items), len(l.Items))
	for i, v := range l.Items {
		cp[i] = int(v)
	}
	return cp
}

func GoIntSliceToList(s []int) List[int64] {
	cp := make([]int64, len(s), len(s))
	for i, v := range s {
		cp[i] = int64(v)
	}
	return List[int64]{Items: cp}
}

func CopyListBytesToGo(l List[[]byte]) [][]byte {
	cp := make([][]byte, len(l.Items), len(l.Items))
	for i, b := range l.Items {
		cp[i] = CopyBytes(b)
	}
	return cp
}

func GoBytesSliceToList(s [][]byte) List[[]byte] {
	cp := make([][]byte, len(s), len(s))
	for i, b := range s {
		cp[i] = CopyBytes(b)
	}
	return List[[]byte]{Items: cp}
}

// CopyMap returns a fresh copy of m, recursively cloning nested runtime
// containers (List, Map, Option, Result, JsonVal) and standard Go slice/map
// values without using reflect.
func CopyMap[V any](m map[string]V) map[string]V {
	cp := make(map[string]V, len(m))
	for k, v := range m {
		cp[k] = deepCloneElem(v)
	}
	return cp
}

func CopyMapToGo[V any](m Map[V]) map[string]V { return CopyMap(m.Entries) }
func GoToMap[V any](m map[string]V) Map[V]     { return NewMap(m) }

func CopyMapIntToGo(m Map[int64]) map[string]int {
	cp := make(map[string]int, len(m.Entries))
	for k, v := range m.Entries {
		cp[k] = int(v)
	}
	return cp
}

func GoIntMapToMap(m map[string]int) Map[int64] {
	cp := make(map[string]int64, len(m))
	for k, v := range m {
		cp[k] = int64(v)
	}
	return Map[int64]{Entries: cp}
}

func CopyMapBytesToGo(m Map[[]byte]) map[string][]byte {
	cp := make(map[string][]byte, len(m.Entries))
	for k, v := range m.Entries {
		cp[k] = CopyBytes(v)
	}
	return cp
}

func GoBytesMapToMap(m map[string][]byte) Map[[]byte] {
	cp := make(map[string][]byte, len(m))
	for k, v := range m {
		cp[k] = CopyBytes(v)
	}
	return Map[[]byte]{Entries: cp}
}

func StringToBytes(s string) []byte { return CopyBytes([]byte(s)) }
func BytesToString(b []byte) string { return string(b) }
func BytesLen(b []byte) int64       { return int64(len(b)) }
func BytesEqual(a, b []byte) bool   { return bytes.Equal(a, b) }

func IntToUint64(n int64) uint64 {
	if n < 0 {
		panic("probatio-ire runtime error: negative int converted to uint64")
	}
	return uint64(n)
}

func Uint64ToInt(u uint64) int64 {
	if u > math.MaxInt64 {
		panic("probatio-ire runtime error: uint64 overflows int64")
	}
	return int64(u)
}
