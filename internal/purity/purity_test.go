package purity

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func writeFile(t *testing.T, path, content string) string {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256([]byte(content))
	return hex.EncodeToString(sum[:])
}

func TestScanRealStdlib(t *testing.T) {
	lf, err := Scan([]string{"path", "math/bits", "strconv", "unicode/utf8", "os"}, Options{})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	if lf.Version != 1 || lf.GoVersion == "" || lf.GOOS == "" || lf.GOARCH == "" {
		t.Fatalf("unexpected lockfile metadata: %+v", lf)
	}
	// Strict fail-closed transitive init() analysis marks path and strconv init_pure=false on Go 1.27.5
	// because both transitively import errors -> internal/reflectlite -> runtime -> internal/bytealg.
	if rep := lf.Packages["path"]; rep == nil || rep.InitPure || rep.InitReason == "" || len(rep.Files) == 0 {
		t.Fatalf("expected path init_pure=false (transitive impure init) with hashed files, got %+v", rep)
	} else if sym := rep.Symbols["IsAbs"]; sym == nil || (sym.Status != PureTotal && sym.Status != PurePartial) {
		t.Fatalf("expected path.IsAbs pure, got %+v", sym)
	}
	if rep := lf.Packages["strconv"]; rep == nil || rep.InitPure || rep.InitReason == "" {
		t.Fatalf("expected strconv init_pure=false (transitive impure init), got %+v", rep)
	} else if sym := rep.Symbols["CanBackquote"]; sym == nil || (sym.Status != PureTotal && sym.Status != PurePartial) {
		t.Fatalf("expected strconv.CanBackquote pure, got %+v", sym)
	}
	if rep := lf.Packages["unicode/utf8"]; rep == nil || !rep.InitPure || len(rep.Files) == 0 {
		t.Fatalf("expected unicode/utf8 init_pure=true with hashed files, got %+v", rep)
	} else if sym := rep.Symbols["FullRuneInString"]; sym == nil || (sym.Status != PureTotal && sym.Status != PurePartial) {
		t.Fatalf("expected unicode/utf8.FullRuneInString pure, got %+v", sym)
	}
	if rep := lf.Packages["math/bits"]; rep == nil || !rep.InitPure {
		t.Fatalf("expected math/bits init_pure, got %+v", rep)
	} else if sym := rep.Symbols["Reverse8"]; sym == nil || (sym.Status != PureTotal && sym.Status != PurePartial) {
		t.Fatalf("expected math/bits.Reverse8 pure, got %+v", sym)
	}
	if rep := lf.Packages["os"]; rep == nil {
		t.Fatalf("expected os report")
	} else if sym := rep.Symbols["Exit"]; sym != nil && (sym.Status == PureTotal || sym.Status == PurePartial) {
		t.Fatalf("os.Exit must not be classified pure, got %+v", sym)
	}
}

func TestScanSyntheticAdversarialCases(t *testing.T) {
	root := t.TempDir()

	writeFile(t, filepath.Join(root, "extstate", "ext.go"), `package extstate
var Counter int
`)
	writeFile(t, filepath.Join(root, "cases", "cases.go"), `package cases

import (
	"reflect"
	"unsafe"
)

var roTable = [3]int{10, 20, 30}
var roSlice = []byte{1, 2, 3}
var mutGlobal int

type Greeter interface {
	Greet() string
}

func PureAdd(a, b int) int { return a + b }

func ReadROTable(i int) int { return roTable[i] }

func LeakGlobalSlice() []byte { return roSlice }

func WriteGlobal(v int) { mutGlobal = v }

func ReadMutGlobal() int { return mutGlobal }

func MutateSlice(s []byte) { s[0] = 9 }

func MutateSliceAlias(s []byte) {
	a := s
	a[0] = 7
}

func MutateMap(m map[string]int) { delete(m, "k") }

func MutatePtr(p *int) { *p = 42 }

func AppendUncapped(s []byte, b byte) []byte {
	return append(s, b)
}

func AppendFullSlice(s []byte, b byte) []byte {
	return append(s[:len(s):len(s)], b)
}

func UseUnsafe(x *int) uintptr {
	return uintptr(unsafe.Pointer(x))
}

func UseReflect(x any) string {
	return reflect.TypeOf(x).String()
}

func DynamicIface(g Greeter) string {
	return g.Greet()
}

func CallbackParam(x int, fn func(int) int) int {
	return fn(x)
}
`)

	// Dead-branch folding: active branch calls bodyless asm stub -> INCONCLUSIVE.
	writeFile(t, filepath.Join(root, "archon", "arch.go"), `package archon
const haveArchOp = true
func archOp(x int) int
func Compute(x int) int {
	if haveArchOp {
		return archOp(x)
	}
	return x + 1
}
`)

	// Dead-branch folding: dead branch calls bodyless asm stub, live branch is pure Go -> PURE_TOTAL.
	writeFile(t, filepath.Join(root, "archoff", "arch.go"), `package archoff
const haveArchOp = false
func archOp(x int) int
func Compute(x int) int {
	if haveArchOp {
		return archOp(x)
	}
	return x + 1
}
`)

	// //go:linkname directive -> INCONCLUSIVE.
	writeFile(t, filepath.Join(root, "linkpkg", "link.go"), `package linkpkg
import _ "unsafe"
//go:linkname secret runtime.nanotime
func secret() int64
func Now() int64 { return secret() }
`)

	// Precompiled .syso -> init_pure=false and INCONCLUSIVE.
	writeFile(t, filepath.Join(root, "sysopkg", "p.go"), `package sysopkg
func One() int { return 1 }
`)
	writeFile(t, filepath.Join(root, "sysopkg", "blob.syso"), "ELF-stub")

	// Impure init() mutating external global.
	writeFile(t, filepath.Join(root, "badinit", "p.go"), `package badinit
import "extstate"
func init() { extstate.Counter = 99 }
func Pure() int { return 1 }
`)

	// Cgo import "C".
	writeFile(t, filepath.Join(root, "cgopkg", "p.go"), `package cgopkg
import "C"
func One() int { return 1 }
`)

	opts := Options{SrcDir: root, GoVersion: "go1.19.8", GOOS: "linux", GOARCH: "amd64"}
	pkgs := []string{"cases", "archon", "archoff", "linkpkg", "sysopkg", "badinit", "cgopkg"}
	lf, err := Scan(pkgs, opts)
	if err != nil {
		t.Fatalf("Scan synthetic failed: %v", err)
	}

	c := lf.Packages["cases"]
	// cases imports "reflect", whose transitive runtime init reads internal/cpu.X86 under strict fail-closed analysis.
	if c.InitPure || c.InitReason == "" {
		t.Fatalf("expected cases.InitPure=false due to transitive reflect import, got true")
	}
	if !lf.Packages["archoff"].InitPure {
		t.Fatalf("expected archoff.InitPure=true, got false (%s)", lf.Packages["archoff"].InitReason)
	}
	expect := map[string]Status{
		"PureAdd":          PureTotal,
		"ReadROTable":      PurePartial,
		"LeakGlobalSlice":  Impure,
		"WriteGlobal":      Impure,
		"ReadMutGlobal":    Impure,
		"MutateSlice":      PureIsolatedMut,
		"MutateSliceAlias": PureIsolatedMut,
		"MutateMap":        PureIsolatedMut,
		"MutatePtr":        PureIsolatedMut,
		"AppendUncapped":   Impure,
		"UseUnsafe":        Inconclusive,
		"UseReflect":       Inconclusive,
		"DynamicIface":     Inconclusive,
		"CallbackParam":    Conditional,
	}
	for name, want := range expect {
		got := c.Symbols[name]
		if got == nil || got.Status != want {
			t.Errorf("cases.%s: got %+v, want %s", name, got, want)
		}
	}
	if af := c.Symbols["AppendFullSlice"]; af == nil || (af.Status != PureTotal && af.Status != PurePartial) {
		t.Errorf("cases.AppendFullSlice: expected pure, got %+v", af)
	} else if len(af.ReadOnlyParams) < 1 || !af.ReadOnlyParams[0] {
		t.Errorf("cases.AppendFullSlice: expected param 0 read-only, got %+v", af.ReadOnlyParams)
	}
	if ms := c.Symbols["MutateSlice"]; len(ms.ReadOnlyParams) < 1 || ms.ReadOnlyParams[0] {
		t.Errorf("cases.MutateSlice: expected param 0 read_only=false, got %+v", ms.ReadOnlyParams)
	}

	if got := lf.Packages["archon"].Symbols["Compute"]; got == nil || got.Status != Inconclusive {
		t.Errorf("archon.Compute: expected INCONCLUSIVE for live asm stub, got %+v", got)
	}
	if got := lf.Packages["archoff"].Symbols["Compute"]; got == nil || got.Status != PureTotal {
		t.Errorf("archoff.Compute: expected PURE_TOTAL when asm branch is constant-false, got %+v", got)
	}
	if got := lf.Packages["linkpkg"].Symbols["Now"]; got == nil || got.Status != Inconclusive {
		t.Errorf("linkpkg.Now: expected INCONCLUSIVE, got %+v", got)
	}
	if sp := lf.Packages["sysopkg"]; sp.InitPure || sp.Symbols["One"].Status != Inconclusive {
		t.Errorf("sysopkg: expected init_pure=false and One=INCONCLUSIVE, got %+v", sp)
	}
	if bi := lf.Packages["badinit"]; bi.InitPure {
		t.Errorf("badinit: expected init_pure=false")
	}
	if cp := lf.Packages["cgopkg"]; cp.InitPure {
		t.Errorf("cgopkg: expected init_pure=false")
	}
}

func TestLeafWaiverPinnedToDigest(t *testing.T) {
	root := t.TempDir()
	asmHash := writeFile(t, filepath.Join(root, "leaf", "fast_amd64.s"), "// asm stub\n")
	goHash := writeFile(t, filepath.Join(root, "leaf", "leaf.go"), `package leaf
func FastScan(b []byte) int
func Caller(b []byte) int { return FastScan(b) }
`)
	waiverPath := filepath.Join(t.TempDir(), "waivers.json")
	writeWaiver := func(ver, h string) {
		wf := WaiverFile{
			Version: 1,
			Waivers: []WaiverEntry{{
				Symbol:         "leaf.FastScan",
				GoVersion:      ver,
				GOOS:           "linux",
				GOARCH:         "amd64",
				Status:         PureTotal,
				ReadOnlyParams: []bool{true},
				FileSHA256:     map[string]string{"fast_amd64.s": h, "leaf.go": goHash},
				Justification:  "audited read-only scan",
			}},
		}
		raw, _ := json.Marshal(wf)
		if err := os.WriteFile(waiverPath, raw, 0o644); err != nil {
			t.Fatal(err)
		}
	}

	writeWaiver("go1.19.8", asmHash)
	lf, err := Scan([]string{"leaf"}, Options{SrcDir: root, GoVersion: "go1.19.8", GOOS: "linux", GOARCH: "amd64", WaiversPath: waiverPath})
	if err != nil {
		t.Fatalf("Scan with valid waiver failed: %v", err)
	}
	if got := lf.Packages["leaf"].Symbols["Caller"]; got == nil || got.Status != PureTotal {
		t.Fatalf("expected Caller PURE_TOTAL under valid waiver, got %+v", got)
	}
	if !lf.Packages["leaf"].Symbols["FastScan"].Waived {
		t.Fatalf("expected FastScan.Waived=true")
	}

	// Mismatched SHA-256 fails closed.
	writeWaiver("go1.19.8", strings.Repeat("0", 64))
	lfBad, err := Scan([]string{"leaf"}, Options{SrcDir: root, GoVersion: "go1.19.8", GOOS: "linux", GOARCH: "amd64", WaiversPath: waiverPath})
	if err != nil {
		t.Fatalf("Scan with mismatched waiver failed: %v", err)
	}
	if got := lfBad.Packages["leaf"].Symbols["FastScan"]; got == nil || got.Status != Inconclusive || got.Waived {
		t.Fatalf("expected FastScan INCONCLUSIVE on hash mismatch, got %+v", got)
	}
	if len(lfBad.WaiverRejections) == 0 {
		t.Fatalf("expected waiver_rejections entry on hash mismatch")
	}
}
