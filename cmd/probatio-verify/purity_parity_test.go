package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"sort"
	"testing"
)

func writeParityFile(t *testing.T, path, content string) string {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", path, err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
	sum := sha256.Sum256([]byte(content))
	return hex.EncodeToString(sum[:])
}

func buildProbatioIREForParity(t *testing.T) string {
	t.Helper()
	return buildCompiler(t)
}

func boolSlicesEqual(a, b []bool) bool {
	if len(a) == 0 && len(b) == 0 {
		return true
	}
	return reflect.DeepEqual(a, b)
}

func assertLockParity(t *testing.T, lock *purityLock, goRoot string, waivers map[string][]verifyWaiverEntry, checkFiles bool) {
	t.Helper()
	rechecker := newStdlibRechecker(goRoot, lock.GoVersion, lock.GOOS, lock.GOARCH, waivers)
	bctx := newStdlibBuildContext(goRoot, lock.GOOS, lock.GOARCH)

	pkgNames := make([]string, 0, len(lock.Packages))
	for p := range lock.Packages {
		pkgNames = append(pkgNames, p)
	}
	sort.Strings(pkgNames)

	for _, pkgName := range pkgNames {
		lpkg := lock.Packages[pkgName]
		if checkFiles {
			pkgDir := filepath.Join(goRoot, "src", filepath.FromSlash(pkgName))
			gotFiles, _, err := hashStdlibDirContext(pkgDir, bctx)
			if err != nil {
				t.Errorf("%s: hashStdlibDirContext failed: %v", pkgName, err)
			} else if !reflect.DeepEqual(gotFiles, lpkg.Files) {
				t.Errorf("%s: file hash map mismatch:\n  recheck=%v\n  lock   =%v", pkgName, gotFiles, lpkg.Files)
			}
		}

		symNames := make([]string, 0, len(lpkg.Symbols))
		for s := range lpkg.Symbols {
			symNames = append(symNames, s)
		}
		sort.Strings(symNames)
		for _, symName := range symNames {
			want := lpkg.Symbols[symName]
			initPure, _, got, _ := rechecker.verifySymbol(pkgName, symName)
			if initPure != lpkg.InitPure {
				t.Errorf("%s.%s: init_pure mismatch: recheck=%v lock=%v", pkgName, symName, initPure, lpkg.InitPure)
			}
			if got.status != want.Status {
				t.Errorf("%s.%s: status mismatch: recheck=%s (%q) lock=%s (%q)", pkgName, symName, got.status, got.reason, want.Status, want.Reason)
			}
			if !boolSlicesEqual(got.readOnlyParams, want.ReadOnlyParams) {
				t.Errorf("%s.%s: read_only_params mismatch: recheck=%v lock=%v", pkgName, symName, got.readOnlyParams, want.ReadOnlyParams)
			}
			if got.waived != want.Waived {
				t.Errorf("%s.%s: waived mismatch: recheck=%v lock=%v", pkgName, symName, got.waived, want.Waived)
			}
		}
	}
}

func TestPurityParitySyntheticFixtures(t *testing.T) {
	t.Parallel()
	bin := buildProbatioIREForParity(t)
	fakeRoot := t.TempDir()

	// Minimal synthetic errors and syscall packages so fixtures do not depend on host GOROOT.
	writeParityFile(t, filepath.Join(fakeRoot, "src", "errors", "errors.go"), `package errors

type errorString struct{ s string }

func (e *errorString) Error() string { return e.s }

func New(text string) error { return &errorString{text} }
`)
	writeParityFile(t, filepath.Join(fakeRoot, "src", "syscall", "syscall.go"), `package syscall

type Errno uintptr

func (e Errno) Error() string { return "errno" }
`)

	mutRecHash := writeParityFile(t, filepath.Join(fakeRoot, "src", "mutrec", "mutrec.go"), `package mutrec

var counter int

func A(n int) int {
	if n <= 0 {
		counter++
		return counter
	}
	return B(n - 1)
}

func B(n int) int {
	if n <= 0 {
		return 0
	}
	return A(n - 1)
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

	writeParityFile(t, filepath.Join(fakeRoot, "src", "rangefunc", "rf.go"), `package rangefunc

var globalVal int

func pureIter(yield func(int) bool) {
	if !yield(1) {
		return
	}
	_ = yield(2)
}

func impureIter(yield func(int) bool) {
	globalVal++
	_ = yield(globalVal)
}

func RangePureStatic() int {
	sum := 0
	for v := range pureIter {
		sum += v
	}
	return sum
}

func RangeImpureStatic() int {
	sum := 0
	for v := range impureIter {
		sum += v
	}
	return sum
}

func RangeParamCallback(it func(func(int) bool)) int {
	sum := 0
	for v := range it {
		sum += v
	}
	return sum
}

func makeIter() func(func(int) bool) { return pureIter }

func RangeDynamic() int {
	sum := 0
	for v := range makeIter() {
		sum += v
	}
	return sum
}

func RangeLitPure() int {
	sum := 0
	for v := range func(yield func(int) bool) {
		_ = yield(3)
	} {
		sum += v
	}
	return sum
}

func RangeLitImpure() int {
	sum := 0
	for v := range func(yield func(int) bool) {
		globalVal++
		_ = yield(3)
	} {
		sum += v
	}
	return sum
}
`)

	writeParityFile(t, filepath.Join(fakeRoot, "src", "mapcase", "m.go"), `package mapcase

func SumMap(m map[string]int) int {
	total := 0
	for _, v := range m {
		total += v
	}
	return total
}

func MutMapKey(m map[*int]int) {
	for k := range m {
		*k = 1
	}
}
`)

	writeParityFile(t, filepath.Join(fakeRoot, "src", "newexpr", "n.go"), `package newexpr

var globalSlice = []int{1, 2, 3}

func NewSliceMutate(s []int) {
	p := new(s)
	(*p)[0] = 9
}

func NewPtrMutate(x *int) {
	p := new(x)
	**p = 4
}

func NewSliceMutateReturn(s []int) []int {
	p := new(s)
	(*p)[0] = 9
	return *p
}

func NewGlobalMutate() {
	p := new(globalSlice)
	(*p)[0] = 2
}

func NewTypeAlloc() *int {
	p := new(int)
	*p = 5
	return p
}
`)

	writeParityFile(t, filepath.Join(fakeRoot, "src", "genpkg", "g.go"), `package genpkg

var sink int

type Box[T any] struct{ v T }

func (b Box[T]) Get() T { return b.v }
func (b Box[T]) Touch() T {
	sink++
	return b.v
}
func (b Box[T]) Map[U any](x U) U { return x }

type Svc struct{}

func (s Svc) Id[T any](x T) T { return x }
func (s Svc) ImpureId[T any](x T) T {
	sink++
	return x
}

func CallBoxGet(x int) int              { return (Box[int]{v: x}).Get() }
func CallBoxTouch(x int) int            { return (Box[int]{v: x}).Touch() }
func CallBoxMap(x int, y string) string { return (Box[int]{v: x}).Map[string](y) }
func CallGenericPure(x int) int         { var s Svc; return s.Id[int](x) }
func CallGenericImpure(x int) int       { var s Svc; return s.ImpureId[int](x) }
func SetFirst[S ~[]E, E any](s S, v E)  { s[0] = v }
func RangeMapParam[M ~map[string]int](m M) int {
	n := 0
	for _, v := range m {
		n += v
	}
	return n
}
func RangeSliceParam[C ~[]byte](c C) int {
	n := 0
	for i := range c {
		n += i
	}
	return n
}
`)

	writeParityFile(t, filepath.Join(fakeRoot, "src", "wasmexp", "w.go"), `package wasmexp

//go:wasmexport exported_add
func Add(a, b int32) int32 { return a + b }
`)

	writeParityFile(t, filepath.Join(fakeRoot, "src", "broken", "b.go"), `package broken

func Bad(x int) int {
	return x + "nope"
}
`)

	// Platform-filtered package directory parity (.go, .h, .s, *_test.go).
	writeParityFile(t, filepath.Join(fakeRoot, "src", "plat", "common.go"), `package plat

func One() int { return 1 }
`)
	writeParityFile(t, filepath.Join(fakeRoot, "src", "plat", "only_windows.go"), `package plat

func WinOnly() int { return 2 }
`)
	writeParityFile(t, filepath.Join(fakeRoot, "src", "plat", "only_linux.h"), `// linux header
`)
	writeParityFile(t, filepath.Join(fakeRoot, "src", "plat", "only_windows.h"), `// windows header
`)
	writeParityFile(t, filepath.Join(fakeRoot, "src", "plat", "only_arm64.s"), `// arm64 asm
`)
	writeParityFile(t, filepath.Join(fakeRoot, "src", "plat", "common_test.go"), `package plat
`)

	writeParityFile(t, filepath.Join(fakeRoot, "src", "sentinels", "s.go"), `package sentinels

import (
	"errors"
	"syscall"
)

var ErrFixed = errors.New("fixed")
var ErrErrno error = syscall.Errno(13)
var ErrReassigned = errors.New("mutable")
var ErrAddr = errors.New("addr")
var ExportedStr = "boom"

func mutate() { ErrReassigned = errors.New("changed") }
func takeAddr() *error { return &ErrAddr }

func GetFixed() error      { return ErrFixed }
func GetErrno() error      { return ErrErrno }
func GetReassigned() error { return ErrReassigned }
func GetAddr() error       { return ErrAddr }
func GetStr() string       { return ExportedStr }
`)

	writeParityFile(t, filepath.Join(fakeRoot, "src", "cbpkg", "c.go"), `package cbpkg

var hits int

func double(x int) int { return x * 2 }
func bump(x int) int {
	hits++
	return x + 1
}

func apply(x int, fn func(int) int) int { return fn(x) }
func wrap(x int, fn func(int) int) int  { return apply(x, fn) }
func applySlice(s []int, fn func([]int)) {
	fn(s)
}

func CallPure(x int) int   { return wrap(x, double) }
func CallImpure(x int) int { return wrap(x, bump) }
func CallLitPure(x int) int {
	return apply(x, func(v int) int { return v + 10 })
}
func CallLitImpure(x int) int {
	return apply(x, func(v int) int { hits++; return v })
}
func CallLitMut(s []int) {
	applySlice(s, func(a []int) { a[0] = 42 })
}
func CallUnknown(x int, fn func(int) int) int { return apply(x, fn) }
`)

	// Waiver attempting to waive mutually recursive IMPURE mutrec.B (must be rejected in both).
	waiverFilePath := filepath.Join(t.TempDir(), "waivers.json")
	waiverPayload := map[string]any{
		"version": 1,
		"waivers": []map[string]any{{
			"symbol":        "mutrec.B",
			"go_version":    "go1.27.4",
			"goos":          "linux",
			"goarch":        "amd64",
			"status":        "PURE_TOTAL",
			"file_sha256":   map[string]string{"mutrec.go": mutRecHash},
			"justification": "must be rejected after SCC convergence",
		}},
	}
	rawWaiver, err := json.Marshal(waiverPayload)
	if err != nil {
		t.Fatalf("marshal waiver: %v", err)
	}
	if err := os.WriteFile(waiverFilePath, rawWaiver, 0o644); err != nil {
		t.Fatalf("write waiver: %v", err)
	}

	pkgs := []string{"mutrec", "rangefunc", "mapcase", "newexpr", "genpkg", "wasmexp", "broken", "plat", "sentinels", "cbpkg"}
	lockPath := filepath.Join(t.TempDir(), "synthetic.lock.json")
	args := []string{
		"scan-purity",
		"--goroot", fakeRoot,
		"--go-version", "go1.27.4",
		"--goos", "linux",
		"--goarch", "amd64",
		"--waivers", waiverFilePath,
		"--out", lockPath,
	}
	for _, p := range pkgs {
		args = append(args, "--pkg", p)
	}
	cmd := exec.Command(bin, args...)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("scan-purity failed: %v\n%s", err, string(out))
	}

	lock, err := loadPurityLockStrict(lockPath)
	if err != nil {
		t.Fatalf("loadPurityLockStrict failed: %v", err)
	}
	if _, ok := lock.Packages["plat"].Files["only_windows.go"]; ok {
		t.Fatalf("plat.Files unexpectedly included only_windows.go: %v", lock.Packages["plat"].Files)
	}
	if _, ok := lock.Packages["plat"].Files["only_linux.h"]; !ok {
		t.Fatalf("plat.Files missing only_linux.h: %v", lock.Packages["plat"].Files)
	}
	if got := lock.Packages["mutrec"].Symbols["B"]; got.Status != "IMPURE" || got.Waived {
		t.Fatalf("mutrec.B expected unwaived IMPURE, got %+v", got)
	}
	if got := lock.Packages["broken"].Symbols["Bad"]; got.Status != "INCONCLUSIVE" {
		t.Fatalf("broken.Bad expected INCONCLUSIVE, got %+v", got)
	}

	waivers := map[string][]verifyWaiverEntry{
		"mutrec.B": {{
			Symbol:        "mutrec.B",
			GoVersion:     "go1.27.4",
			GOOS:          "linux",
			GOARCH:        "amd64",
			Status:        "PURE_TOTAL",
			FileSHA256:    map[string]string{"mutrec.go": mutRecHash},
			Justification: "must be rejected after SCC convergence",
		}},
	}
	assertLockParity(t, lock, fakeRoot, waivers, true)
}

func TestPurityParityRealStdlib(t *testing.T) {
	t.Parallel()
	bin := buildProbatioIREForParity(t)
	lockPath := filepath.Join(t.TempDir(), "stdlib.lock.json")
	pkgs := []string{"bytes", "cmp", "math", "math/big", "math/bits", "path", "strconv", "strings", "unicode/utf8"}
	args := []string{
		"scan-purity",
		"--goos", "windows",
		"--goarch", "amd64",
		"--out", lockPath,
	}
	for _, p := range pkgs {
		args = append(args, "--pkg", p)
	}
	cmd := exec.Command(bin, args...)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("scan-purity stdlib failed: %v\n%s", err, string(out))
	}

	lock, err := loadPurityLockStrict(lockPath)
	if err != nil {
		t.Fatalf("loadPurityLockStrict failed: %v", err)
	}
	assertLockParity(t, lock, runtime.GOROOT(), nil, true)
}
