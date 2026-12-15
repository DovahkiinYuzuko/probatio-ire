package purity

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestMutualRecursionNoMemoPoisoning(t *testing.T) {
	root := t.TempDir()
	h := writeFile(t, filepath.Join(root, "mutrec", "mutrec.go"), `package mutrec

var counter int

// Alpha order: A visited before B; B's own body only calls A.
func A(n int) int {
	counter++
	if n <= 0 {
		return 0
	}
	return B(n - 1)
}

func B(n int) int {
	if n <= 0 {
		return 0
	}
	return A(n - 1)
}

// Reverse alpha order: M visited before Z; Z mutates global.
func M(n int) int {
	if n <= 0 {
		return 0
	}
	return Z(n - 1)
}

func Z(n int) int {
	counter++
	if n <= 0 {
		return 0
	}
	return M(n - 1)
}

// Parameter permutation in mutual recursion: both params become non-read-only.
func SwapA(a, b []int, n int) {
	if n <= 0 {
		a[0] = 1
		return
	}
	SwapB(b, a, n-1)
}

func SwapB(x, y []int, n int) {
	if n <= 0 {
		return
	}
	SwapA(y, x, n-1)
}

func RotA(a, b []int, n int) {
	if n <= 0 {
		a[0] = 1
		return
	}
	RotB(b, a, n-1)
}

func RotB(x, y []int, n int) {
	if n <= 0 {
		return
	}
	RotA(x, y, n-1)
}

// Leak split across mutually recursive functions: LeakA mutates, LeakB returns alias.
func LeakA(s []int, n int) []int {
	s[0] = 7
	if n <= 0 {
		return nil
	}
	return LeakB(s, n-1)
}

func LeakB(s []int, n int) []int {
	if n > 0 {
		_ = LeakA(s, n-1)
	}
	return s
}

// Pure mutual recursion stays PURE_PARTIAL.
func Even(n int) bool {
	if n == 0 {
		return true
	}
	return Odd(n - 1)
}

func Odd(n int) bool {
	if n == 0 {
		return false
	}
	return Even(n - 1)
}
`)

	waiverPath := filepath.Join(t.TempDir(), "waivers.json")
	wf := WaiverFile{
		Version: 1,
		Waivers: []WaiverEntry{{
			Symbol:        "mutrec.B",
			GoVersion:     "go1.27.4",
			GOOS:          "linux",
			GOARCH:        "amd64",
			Status:        PureTotal,
			FileSHA256:    map[string]string{"mutrec.go": h},
			Justification: "must be rejected because B is mutually recursive with impure A",
		}},
	}
	raw, _ := json.Marshal(wf)
	if err := os.WriteFile(waiverPath, raw, 0o644); err != nil {
		t.Fatal(err)
	}

	lf, err := Scan([]string{"mutrec"}, Options{
		SrcDir:      root,
		GoVersion:   "go1.27.4",
		GOOS:        "linux",
		GOARCH:      "amd64",
		WaiversPath: waiverPath,
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["mutrec"].Symbols
	for _, name := range []string{"A", "B", "M", "Z", "LeakA", "LeakB"} {
		got := syms[name]
		if got == nil || got.Status != Impure {
			t.Errorf("mutrec.%s: got %+v, want IMPURE", name, got)
		}
	}
	if syms["B"].Waived {
		t.Errorf("mutrec.B must not be waived")
	}
	if len(lf.WaiverRejections) == 0 {
		t.Errorf("expected waiver rejection for mutually recursive impure mutrec.B")
	}
	if got := syms["SwapA"]; got == nil || got.Status != PureIsolatedMut || len(got.ReadOnlyParams) != 3 || got.ReadOnlyParams[0] || !got.ReadOnlyParams[1] || !got.ReadOnlyParams[2] {
		t.Errorf("mutrec.SwapA: got %+v, want PURE_ISOLATED_MUT [false true true]", got)
	}
	if got := syms["SwapB"]; got == nil || got.Status != PureIsolatedMut || len(got.ReadOnlyParams) != 3 || !got.ReadOnlyParams[0] || got.ReadOnlyParams[1] || !got.ReadOnlyParams[2] {
		t.Errorf("mutrec.SwapB: got %+v, want PURE_ISOLATED_MUT [true false true]", got)
	}
	for _, name := range []string{"RotA", "RotB"} {
		got := syms[name]
		if got == nil || got.Status != PureIsolatedMut {
			t.Errorf("mutrec.%s: got %+v, want PURE_ISOLATED_MUT", name, got)
			continue
		}
		if len(got.ReadOnlyParams) != 3 || got.ReadOnlyParams[0] || got.ReadOnlyParams[1] || !got.ReadOnlyParams[2] {
			t.Errorf("mutrec.%s: got read_only_params=%v, want [false false true]", name, got.ReadOnlyParams)
		}
	}
	for _, name := range []string{"LeakA", "LeakB"} {
		got := syms[name]
		if len(got.ReadOnlyParams) != 2 || got.ReadOnlyParams[0] {
			t.Errorf("mutrec.%s: got read_only_params=%v, want param 0 false", name, got.ReadOnlyParams)
		}
	}
	for _, name := range []string{"Even", "Odd"} {
		got := syms[name]
		if got == nil || got.Status != PurePartial {
			t.Errorf("mutrec.%s: got %+v, want PURE_PARTIAL", name, got)
		}
	}
}

func TestGo123RangeOverFunc(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "rangefn", "rangefn.go"), `package rangefn

var count int
var globalBuf = []int{1, 2, 3}

func pureSeq(yield func(int) bool) {
	for i := 0; i < 3; i++ {
		if !yield(i) {
			return
		}
	}
}

func impureSeq(yield func(int) bool) {
	count++
	yield(1)
}

func leakGlobalSeq(yield func([]int) bool) {
	yield(globalBuf)
}

func makeSeq() func(func(int) bool) {
	return pureSeq
}

func RangePureStatic() int {
	sum := 0
	for v := range pureSeq {
		sum += v
	}
	return sum
}

func RangeImpureStatic() int {
	sum := 0
	for v := range impureSeq {
		sum += v
	}
	return sum
}

func RangeLeakGlobal() int {
	n := 0
	for b := range leakGlobalSeq {
		n += len(b)
	}
	return n
}

func RangeCallbackParam(seq func(func(int) bool)) int {
	sum := 0
	for v := range seq {
		sum += v
	}
	return sum
}

func RangeDynamicCall() int {
	sum := 0
	for v := range makeSeq() {
		sum += v
	}
	return sum
}

func RangeLitPure() int {
	sum := 0
	for v := range func(yield func(int) bool) {
		yield(10)
	} {
		sum += v
	}
	return sum
}

func RangeLitImpure() int {
	sum := 0
	for v := range func(yield func(int) bool) {
		count++
		yield(10)
	} {
		sum += v
	}
	return sum
}
`)
	lf, err := Scan([]string{"rangefn"}, Options{SrcDir: root, GoVersion: "go1.27.4", GOOS: "linux", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["rangefn"].Symbols
	want := map[string]Status{
		"RangePureStatic":    PureTotal,
		"RangeImpureStatic":  Impure,
		"RangeLeakGlobal":    Impure,
		"RangeCallbackParam": Conditional,
		"RangeDynamicCall":   Inconclusive,
		"RangeLitPure":       PureTotal,
		"RangeLitImpure":     Impure,
	}
	for name, ws := range want {
		if got := syms[name]; got == nil || got.Status != ws {
			t.Errorf("rangefn.%s: got %+v, want %s", name, got, ws)
		}
	}
}

func TestMapIterationNondeterminismAndKeyTaint(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "mapiter", "mapiter.go"), `package mapiter

type keyWrap struct {
	p *int
}

func SumMapValues(m map[string]int) int {
	total := 0
	for _, v := range m {
		total += v
	}
	return total
}

func MutateMapPtrKey(m map[*int]int) {
	for k := range m {
		*k = 99
	}
}

func MutateMapStructKey(m map[keyWrap]int) {
	for k := range m {
		*k.p = 42
	}
}
`)
	lf, err := Scan([]string{"mapiter"}, Options{SrcDir: root, GoVersion: "go1.27.4", GOOS: "linux", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["mapiter"].Symbols
	if got := syms["SumMapValues"]; got == nil || got.Status != Impure || !strings.Contains(got.Reason, "nondeterministic") {
		t.Errorf("SumMapValues: got %+v, want IMPURE with nondeterministic reason", got)
	}
	for _, name := range []string{"MutateMapPtrKey", "MutateMapStructKey"} {
		got := syms[name]
		if got == nil || got.Status != Impure {
			t.Errorf("%s: got %+v, want IMPURE", name, got)
			continue
		}
		if len(got.ReadOnlyParams) != 1 || got.ReadOnlyParams[0] {
			t.Errorf("%s: expected read_only_params=[false], got %v", name, got.ReadOnlyParams)
		}
	}
}

func TestGo126NewExprOriginTracking(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "newexpr", "newexpr.go"), `package newexpr

var globalSlice = []int{1, 2, 3}

func NewSliceMutate(s []int) {
	p := new(s)
	(*p)[0] = 1
}

func NewSliceMutateReturn(s []int) *[]int {
	p := new(s)
	(*p)[0] = 1
	return p
}

func NewPtrMutate(x *int) {
	p := new(x)
	**p = 7
}

func NewGlobalSliceMutate() {
	p := new(globalSlice)
	(*p)[0] = 9
}

func NewTypeAlloc() *int {
	p := new(int)
	*p = 5
	return p
}
`)
	lf, err := Scan([]string{"newexpr"}, Options{SrcDir: root, GoVersion: "go1.27.4", GOOS: "linux", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["newexpr"].Symbols
	for _, name := range []string{"NewSliceMutate", "NewPtrMutate"} {
		got := syms[name]
		if got == nil || got.Status != PureIsolatedMut || len(got.ReadOnlyParams) != 1 || got.ReadOnlyParams[0] {
			t.Errorf("%s: expected PURE_ISOLATED_MUT [false], got %+v", name, got)
		}
	}
	for _, name := range []string{"NewSliceMutateReturn", "NewGlobalSliceMutate"} {
		got := syms[name]
		if got == nil || got.Status != Impure {
			t.Errorf("%s: expected IMPURE, got %+v", name, got)
		}
	}
	if got := syms["NewTypeAlloc"]; got == nil || (got.Status != PureTotal && got.Status != PurePartial) {
		t.Errorf("NewTypeAlloc: expected PURE_TOTAL/PURE_PARTIAL, got %+v", got)
	}
}

func TestGo127GenericMethodsAndTypeParams(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "genpkg", "gen.go"), `package genpkg

var sink int

type Box[T any] struct {
	v T
}

func (b Box[T]) Get() T { return b.v }
func (b Box[T]) Touch() T {
	sink++
	return b.v
}

type Svc struct{}

func (s Svc) Id[T any](x T) T { return x }
func (s Svc) ImpureId[T any](x T) T {
	sink++
	return x
}

func CallBoxGet(x int) int {
	b := Box[int]{v: x}
	return b.Get()
}

func CallBoxTouch(x int) int {
	b := Box[int]{v: x}
	return b.Touch()
}

func CallGenericMethodPure(x int) int {
	var s Svc
	return s.Id[int](x)
}

func CallGenericMethodImpure(x int) int {
	var s Svc
	return s.ImpureId[int](x)
}

func SetFirst[S ~[]E, E any](s S, v E) {
	s[0] = v
}

func RangeMapParam[M ~map[string]int](m M) int {
	n := 0
	for _, v := range m {
		n += v
	}
	return n
}

func (b Box[T]) Map[U any](x U) U { return x }

func CallBoxMap(x int, y string) string {
	b := Box[int]{v: x}
	return b.Map[string](y)
}

func RangeSliceParam[C ~[]byte](c C) int {
	n := 0
	for i := range c {
		n += i
	}
	return n
}
`)
	lf, err := Scan([]string{"genpkg"}, Options{SrcDir: root, GoVersion: "go1.27.4", GOOS: "linux", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["genpkg"].Symbols
	want := map[string]Status{
		"CallBoxGet":             PureTotal,
		"CallBoxTouch":           Impure,
		"CallGenericMethodPure":  PureTotal,
		"CallGenericMethodImpure": Impure,
		"SetFirst":               PureIsolatedMut,
		"CallBoxMap":             PureTotal,
		"RangeMapParam":          Impure,
		"RangeSliceParam":        PureTotal,
	}
	for name, ws := range want {
		if got := syms[name]; got == nil || got.Status != ws {
			t.Errorf("genpkg.%s: got %+v, want %s", name, got, ws)
		}
	}
	if sf := syms["SetFirst"]; sf != nil && (len(sf.ReadOnlyParams) != 2 || sf.ReadOnlyParams[0] || !sf.ReadOnlyParams[1]) {
		t.Errorf("genpkg.SetFirst: expected read_only_params=[false true], got %v", sf.ReadOnlyParams)
	}

	// Verify real stdlib cmp.Less remains pure.
	lfCmp, err := Scan([]string{"cmp"}, Options{})
	if err != nil {
		t.Fatalf("Scan cmp failed: %v", err)
	}
	if got := lfCmp.Packages["cmp"].Symbols["Less"]; got == nil || got.Status != PureTotal {
		t.Errorf("cmp.Less: expected PURE_TOTAL, got %+v", got)
	}
}

func TestWasmExportDirectiveForbidden(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "wasmpkg", "wasm.go"), `package wasmpkg

//go:wasmexport add_wasm
func AddWasm(a, b int32) int32 {
	return a + b
}
`)
	lf, err := Scan([]string{"wasmpkg"}, Options{SrcDir: root, GoVersion: "go1.27.4", GOOS: "wasip1", GOARCH: "wasm"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	got := lf.Packages["wasmpkg"].Symbols["AddWasm"]
	if got == nil || got.Status != Inconclusive || !strings.Contains(got.Reason, "//go:wasmexport") {
		t.Fatalf("AddWasm: expected INCONCLUSIVE with //go:wasmexport reason, got %+v", got)
	}
}

func TestTypeErrorFailClosed(t *testing.T) {
	fakeRoot := t.TempDir()
	writeFile(t, filepath.Join(fakeRoot, "src", "broken", "broken.go"), `package broken

func Good() int { return 1 }
func Bad() int { return doesNotExist }
`)
	lf, err := Scan([]string{"broken"}, Options{GoRoot: fakeRoot, GoVersion: "go1.27.4", GOOS: "linux", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	rep := lf.Packages["broken"]
	if rep.InitPure {
		t.Fatalf("expected InitPure=false for package with type error")
	}
	if !strings.Contains(strings.ToLower(rep.InitReason), "type") {
		t.Fatalf("expected InitReason to mention type error, got %q", rep.InitReason)
	}
	if good := rep.Symbols["Good"]; good != nil && (good.Status == PureTotal || good.Status == PurePartial) {
		t.Fatalf("expected Good not to be pure in package with type error, got %+v", good)
	}
}

func TestHashPackageDirBuildContextFiltering(t *testing.T) {
	dir := t.TempDir()
	writeFile(t, filepath.Join(dir, "common.go"), "package p\n")
	writeFile(t, filepath.Join(dir, "only_linux.go"), "package p\n")
	writeFile(t, filepath.Join(dir, "only_windows.go"), "package p\n")
	writeFile(t, filepath.Join(dir, "tag_linux.go"), "//go:build linux\n\npackage p\n")
	writeFile(t, filepath.Join(dir, "tag_windows.go"), "//go:build windows\n\npackage p\n")
	writeFile(t, filepath.Join(dir, "asm_amd64.s"), "// amd64\n")
	writeFile(t, filepath.Join(dir, "asm_arm64.s"), "// arm64\n")
	writeFile(t, filepath.Join(dir, "defs.h"), "#define OK 1\n")
	writeFile(t, filepath.Join(dir, "defs_linux.h"), "#define LIN 1\n")
	writeFile(t, filepath.Join(dir, "unit_test.go"), "package p\n")
	writeFile(t, filepath.Join(dir, "blob_windows.syso"), "PE")
	writeFile(t, filepath.Join(dir, "blob_linux.syso"), "ELF")

	winFiles, winSyso, err := HashPackageDirContext(dir, newBuildContext("", "windows", "amd64"))
	if err != nil {
		t.Fatalf("windows HashPackageDirContext failed: %v", err)
	}
	if !winSyso {
		t.Errorf("expected winSyso=true")
	}
	for _, want := range []string{"common.go", "only_windows.go", "tag_windows.go", "asm_amd64.s", "defs.h", "blob_windows.syso"} {
		if _, ok := winFiles[want]; !ok {
			t.Errorf("windows hash missing %s (got %v)", want, winFiles)
		}
	}
	for _, unwant := range []string{"only_linux.go", "tag_linux.go", "asm_arm64.s", "defs_linux.h", "unit_test.go", "blob_linux.syso"} {
		if _, ok := winFiles[unwant]; ok {
			t.Errorf("windows hash unexpectedly included %s", unwant)
		}
	}

	linFiles, linSyso, err := HashPackageDirContext(dir, newBuildContext("", "linux", "arm64"))
	if err != nil {
		t.Fatalf("linux HashPackageDirContext failed: %v", err)
	}
	if !linSyso {
		t.Errorf("expected linSyso=true")
	}
	for _, want := range []string{"common.go", "only_linux.go", "tag_linux.go", "asm_arm64.s", "defs.h", "defs_linux.h", "blob_linux.syso"} {
		if _, ok := linFiles[want]; !ok {
			t.Errorf("linux hash missing %s (got %v)", want, linFiles)
		}
	}
	for _, unwant := range []string{"only_windows.go", "tag_windows.go", "asm_amd64.s", "unit_test.go", "blob_windows.syso"} {
		if _, ok := linFiles[unwant]; ok {
			t.Errorf("linux hash unexpectedly included %s", unwant)
		}
	}
}

func TestImmutableSentinelErrorsVsMutableGlobals(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "errdep", "errdep.go"), `package errdep

import (
	"errors"
	"syscall"
)

var ErrFixed = errors.New("fixed sentinel")
var ErrErrno error = syscall.ENOENT
var ErrReassigned = errors.New("mutable")
var ErrInitMut = errors.New("init mutable")
var ErrAddr = errors.New("addr taken")
var dynamicMsg = "dyn"
var ErrDynamic = errors.New(dynamicMsg)
var ErrString = "plain string"

func init() {
	ErrInitMut = errors.New("changed in init")
}

func Mutate() {
	ErrReassigned = errors.New("changed")
}

func AddrOf() *error {
	return &ErrAddr
}

func GetFixed() error      { return ErrFixed }
func GetErrno() error      { return ErrErrno }
func GetReassigned() error { return ErrReassigned }
func GetInitMut() error    { return ErrInitMut }
func GetAddr() error       { return ErrAddr }
func GetDynamic() error    { return ErrDynamic }
func GetString() string    { return ErrString }
`)
	writeFile(t, filepath.Join(root, "errtop", "errtop.go"), `package errtop

import "errdep"

func UseFixed() error      { return errdep.ErrFixed }
func UseReassigned() error { return errdep.ErrReassigned }
`)
	lf, err := Scan([]string{"errdep", "errtop"}, Options{SrcDir: root, GOOS: "linux", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	depSyms := lf.Packages["errdep"].Symbols
	for _, pureName := range []string{"GetFixed", "GetErrno"} {
		if got := depSyms[pureName]; got == nil || got.Status != PureTotal {
			t.Errorf("errdep.%s: expected PURE_TOTAL, got %+v", pureName, got)
		}
	}
	for _, impName := range []string{"GetReassigned", "GetInitMut", "GetAddr", "GetDynamic", "GetString"} {
		if got := depSyms[impName]; got == nil || got.Status != Impure {
			t.Errorf("errdep.%s: expected IMPURE, got %+v", impName, got)
		}
	}
	topSyms := lf.Packages["errtop"].Symbols
	if got := topSyms["UseFixed"]; got == nil || got.Status != PureTotal {
		t.Errorf("errtop.UseFixed: expected PURE_TOTAL, got %+v", got)
	}
	if got := topSyms["UseReassigned"]; got == nil || got.Status != Impure {
		t.Errorf("errtop.UseReassigned: expected IMPURE, got %+v", got)
	}

	// Real stdlib path.Match should no longer be IMPURE because path.ErrBadPattern is an immutable sentinel.
	lfPath, err := Scan([]string{"path"}, Options{})
	if err != nil {
		t.Fatalf("Scan path failed: %v", err)
	}
	if got := lfPath.Packages["path"].Symbols["Match"]; got == nil || got.Status == Impure || strings.Contains(got.Reason, "ErrBadPattern") {
		t.Errorf("path.Match: expected non-IMPURE without ErrBadPattern blocker, got %+v", got)
	}
	lfStrconv, err := Scan([]string{"strconv"}, Options{})
	if err != nil {
		t.Fatalf("Scan strconv failed: %v", err)
	}
	if got := lfStrconv.Packages["strconv"].Symbols["ParseBool"]; got == nil || got.Status == Impure || strings.Contains(got.Reason, "ErrSyntax") {
		t.Errorf("strconv.ParseBool: expected non-IMPURE without ErrSyntax blocker, got %+v", got)
	}
}

func TestStaticCallbackSpecialization(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "cbpkg", "cb.go"), `package cbpkg

var globalHits int

func double(x int) int { return x * 2 }
func bump(x int) int {
	globalHits++
	return x + 1
}

func Apply(x int, fn func(int) int) int {
	return fn(x)
}

func wrap2(x int, fn func(int) int) int {
	return Apply(x, fn)
}

func wrap1(x int, fn func(int) int) int {
	return wrap2(x, fn)
}

func applySlice(s []int, fn func([]int)) {
	fn(s)
}

func CallPureStatic(x int) int  { return Apply(x, double) }
func CallImpureStatic(x int) int { return Apply(x, bump) }
func CallPureMultiHop(x int) int { return wrap1(x, double) }
func CallPureLit(x int) int {
	return Apply(x, func(v int) int { return v + 3 })
}
func CallImpureLit(x int) int {
	return Apply(x, func(v int) int {
		globalHits++
		return v + 3
	})
}
func CallSliceMutLit(s []int) {
	applySlice(s, func(b []int) { b[0] = 9 })
}
func CallSliceReadLit(s []int) int {
	var n int
	applySlice(s, func(b []int) { n = len(b) })
	return n
}
`)
	lf, err := Scan([]string{"cbpkg"}, Options{SrcDir: root, GoVersion: "go1.27.4", GOOS: "linux", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["cbpkg"].Symbols
	want := map[string]Status{
		"Apply":            Conditional,
		"CallPureStatic":   PureTotal,
		"CallImpureStatic": Impure,
		"CallPureMultiHop": PureTotal,
		"CallPureLit":      PureTotal,
		"CallImpureLit":    Impure,
		"CallSliceMutLit":  PureIsolatedMut,
		"CallSliceReadLit": PureTotal,
	}
	for name, ws := range want {
		if got := syms[name]; got == nil || got.Status != ws {
			t.Errorf("cbpkg.%s: got %+v, want %s", name, got, ws)
		}
	}
	if m := syms["CallSliceMutLit"]; m != nil && (len(m.ReadOnlyParams) != 1 || m.ReadOnlyParams[0]) {
		t.Errorf("cbpkg.CallSliceMutLit: expected read_only_params=[false], got %v", m.ReadOnlyParams)
	}
	if r := syms["CallSliceReadLit"]; r != nil && (len(r.ReadOnlyParams) != 1 || !r.ReadOnlyParams[0]) {
		t.Errorf("cbpkg.CallSliceReadLit: expected read_only_params=[true], got %v", r.ReadOnlyParams)
	}
}

func TestMathFloatBitsIntrinsics(t *testing.T) {
	lf, err := Scan([]string{"math"}, Options{})
	if err != nil {
		t.Fatalf("Scan math failed: %v", err)
	}
	syms := lf.Packages["math"].Symbols
	for _, name := range []string{"Float64bits", "Float64frombits", "Float32bits", "Float32frombits", "Abs"} {
		got := syms[name]
		if got == nil || got.Status != PureTotal {
			t.Errorf("math.%s: expected PURE_TOTAL, got %+v", name, got)
		}
		if got != nil && (len(got.ReadOnlyParams) != 1 || !got.ReadOnlyParams[0]) {
			t.Errorf("math.%s: expected read_only_params=[true], got %v", name, got.ReadOnlyParams)
		}
	}

	// Ensure SrcDir cannot spoof math.Float64bits with an impure body.
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "math", "math.go"), `package math
var g uint64
func Float64bits(f float64) uint64 { g++; return g }
`)
	lfSpoof, err := Scan([]string{"math"}, Options{SrcDir: root})
	if err != nil {
		t.Fatalf("Scan spoof math failed: %v", err)
	}
	if got := lfSpoof.Packages["math"].Symbols["Float64bits"]; got == nil || got.Status != Impure {
		t.Errorf("spoof math.Float64bits: expected IMPURE, got %+v", got)
	}
}

func TestCachedExportImporterSyntheticGoRoot(t *testing.T) {
	fakeRoot := t.TempDir()
	writeFile(t, filepath.Join(fakeRoot, "src", "b", "b.go"), `package b
func Inc(x int) int { return x + 1 }
`)
	writeFile(t, filepath.Join(fakeRoot, "src", "a", "a.go"), `package a
import "b"
func Inc2(x int) int { return b.Inc(b.Inc(x)) }
`)
	lf, err := Scan([]string{"a"}, Options{GoRoot: fakeRoot, GoVersion: "go1.27.4", GOOS: "windows", GOARCH: "amd64"})
	if err != nil {
		t.Fatalf("Scan synthetic GOROOT failed: %v", err)
	}
	if got := lf.Packages["a"].Symbols["Inc2"]; got == nil || got.Status != PureTotal {
		t.Fatalf("a.Inc2: expected PURE_TOTAL, got %+v", got)
	}
}
