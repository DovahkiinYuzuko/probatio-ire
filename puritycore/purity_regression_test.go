package puritycore

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"go/build"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func writeRegFile(t *testing.T, path, content string) string {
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

func TestPuritycoreNoInternalImports(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") {
			continue
		}
		af, err := parser.ParseFile(fset, e.Name(), nil, parser.ImportsOnly)
		if err != nil {
			t.Fatalf("parse %s: %v", e.Name(), err)
		}
		for _, imp := range af.Imports {
			p := strings.Trim(imp.Path.Value, `"`)
			if strings.HasPrefix(p, "probatio-ire/internal/") || p == "probatio-ire/internal" {
				t.Errorf("%s imports forbidden internal package %q", e.Name(), p)
			}
		}
	}
}

func TestTransitiveInitPurity(t *testing.T) {
	root := t.TempDir()
	writeRegFile(t, filepath.Join(root, "extstate", "ext.go"), `package extstate
var Counter int
`)
	writeRegFile(t, filepath.Join(root, "badleaf", "bad.go"), `package badleaf
import "extstate"
func init() { extstate.Counter = 1 }
func Helper() int { return 7 }
`)
	writeRegFile(t, filepath.Join(root, "mid", "mid.go"), `package mid
import _ "badleaf"
func Value() int { return 42 }
`)
	writeRegFile(t, filepath.Join(root, "top", "top.go"), `package top
import "mid"
func Answer() int { return mid.Value() }
`)
	writeRegFile(t, filepath.Join(root, "goodleaf", "good.go"), `package goodleaf
const K = 5
func Get() int { return K }
`)
	writeRegFile(t, filepath.Join(root, "goodtop", "goodtop.go"), `package goodtop
import _ "goodleaf"
import _ "unsafe"
func Get() int { return 1 }
`)

	lf, err := Scan([]string{"top", "mid", "badleaf", "goodtop"}, Options{
		SrcDir:    root,
		GoVersion: "go1.27.5",
		GOOS:      "linux",
		GOARCH:    "amd64",
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	for _, pkg := range []string{"badleaf", "mid", "top"} {
		rep := lf.Packages[pkg]
		if rep == nil {
			t.Fatalf("missing report for %s", pkg)
		}
		if rep.InitPure {
			t.Errorf("%s: expected init_pure=false for transitive impure blank import, got true", pkg)
		}
		if rep.InitReason == "" {
			t.Errorf("%s: expected non-empty init_reason", pkg)
		}
	}
	if rep := lf.Packages["goodtop"]; rep == nil || !rep.InitPure {
		t.Errorf("goodtop: expected init_pure=true, got %+v", rep)
	}
}

func TestTypeAssertAndTypeSwitchOriginPropagation(t *testing.T) {
	root := t.TempDir()
	writeRegFile(t, filepath.Join(root, "aliaspkg", "alias.go"), `package aliaspkg

var globSlice = []int{1, 2, 3}
var globAny any = globSlice

func MutateViaTypeAssert(x any) {
	s := x.([]int)
	s[0] = 99
}

func MutateViaTypeSwitch(x any) {
	switch v := x.(type) {
	case []int:
		v[0] = 88
	}
}

func MutateGlobalViaTypeAssert() {
	s := globAny.([]int)
	s[0] = 77
}

func MutateGlobalViaTypeSwitch() {
	switch v := globAny.(type) {
	case []int:
		v[0] = 66
	}
}

func LeakGlobalViaTypeAssert() []int {
	return globAny.([]int)
}
`)
	lf, err := Scan([]string{"aliaspkg"}, Options{
		SrcDir:    root,
		GoVersion: "go1.27.5",
		GOOS:      "linux",
		GOARCH:    "amd64",
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["aliaspkg"].Symbols
	for _, fn := range []string{"MutateViaTypeAssert", "MutateViaTypeSwitch"} {
		rep := syms[fn]
		if rep == nil {
			t.Fatalf("missing %s", fn)
		}
		if len(rep.ReadOnlyParams) < 1 || rep.ReadOnlyParams[0] {
			t.Errorf("%s: expected param 0 read_only=false, got status=%s ro=%v", fn, rep.Status, rep.ReadOnlyParams)
		}
		if rep.Status == PureTotal || rep.Status == PurePartial {
			t.Errorf("%s: must not be classified %s", fn, rep.Status)
		}
	}
	for _, fn := range []string{"MutateGlobalViaTypeAssert", "MutateGlobalViaTypeSwitch", "LeakGlobalViaTypeAssert"} {
		rep := syms[fn]
		if rep == nil || rep.Status != Impure {
			t.Errorf("%s: expected IMPURE, got %+v", fn, rep)
		}
	}
}

func TestNonIdentLHSAliasPropagation(t *testing.T) {
	root := t.TempDir()
	writeRegFile(t, filepath.Join(root, "lhspkg", "lhs.go"), `package lhspkg

type box struct{ p *int }

var gVal = 1
var gPtr = &gVal

func MutViaStructField(p *int) {
	var b box
	b.p = p
	*b.p = 1
}

func MutViaArrayElem(p *int) {
	var arr [1]*int
	arr[0] = p
	*arr[0] = 2
}

func MutViaMapElem(p *int) {
	m := make(map[int]*int)
	m[0] = p
	*m[0] = 3
}

func MutViaPtrToPtr(p *int) {
	var q *int
	pp := &q
	*pp = p
	*q = 4
}

func MutGlobalViaStructField() {
	var b box
	b.p = gPtr
	*b.p = 5
}

func MutGlobalViaPtrToPtr() {
	var q *int
	pp := &q
	*pp = gPtr
	*q = 6
}
`)
	lf, err := Scan([]string{"lhspkg"}, Options{
		SrcDir:    root,
		GoVersion: "go1.27.5",
		GOOS:      "linux",
		GOARCH:    "amd64",
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["lhspkg"].Symbols
	for _, fn := range []string{"MutViaStructField", "MutViaArrayElem", "MutViaMapElem", "MutViaPtrToPtr"} {
		rep := syms[fn]
		if rep == nil {
			t.Fatalf("missing %s", fn)
		}
		if len(rep.ReadOnlyParams) < 1 || rep.ReadOnlyParams[0] {
			t.Errorf("%s: expected param 0 read_only=false, got status=%s ro=%v reason=%s", fn, rep.Status, rep.ReadOnlyParams, rep.Reason)
		}
	}
	for _, fn := range []string{"MutGlobalViaStructField", "MutGlobalViaPtrToPtr"} {
		rep := syms[fn]
		if rep == nil || rep.Status != Impure {
			t.Errorf("%s: expected IMPURE, got %+v", fn, rep)
		}
	}
}

func TestWaiversRequireExplicitReadOnlyParams(t *testing.T) {
	root := t.TempDir()
	asmHash := writeRegFile(t, filepath.Join(root, "wleaf", "stub_amd64.s"), "// asm\n")
	goHash := writeRegFile(t, filepath.Join(root, "wleaf", "w.go"), `package wleaf
func OneParam(b []byte) int
func ZeroParam() int
`)
	writeWaiverRaw := func(raw string) string {
		p := filepath.Join(t.TempDir(), "waivers.json")
		if err := os.WriteFile(p, []byte(raw), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	digests, _ := json.Marshal(map[string]string{"stub_amd64.s": asmHash, "w.go": goHash})

	// Missing read_only_params rejected for both 1-param and 0-param.
	missingPath := writeWaiverRaw(`{"version":1,"waivers":[` +
		`{"symbol":"wleaf.OneParam","go_version":"go1.27.5","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","file_sha256":` + string(digests) + `,"justification":"test"},` +
		`{"symbol":"wleaf.ZeroParam","go_version":"go1.27.5","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","file_sha256":` + string(digests) + `,"justification":"test"}]}`)
	lfMissing, err := Scan([]string{"wleaf"}, Options{SrcDir: root, GoVersion: "go1.27.5", GOOS: "linux", GOARCH: "amd64", WaiversPath: missingPath})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	if lfMissing.Packages["wleaf"].Symbols["OneParam"].Waived {
		t.Errorf("OneParam waiver without read_only_params must be rejected")
	}
	if lfMissing.Packages["wleaf"].Symbols["ZeroParam"].Waived {
		t.Errorf("ZeroParam waiver without read_only_params must be rejected")
	}

	// Empty read_only_params rejected for 1-param, accepted for 0-param.
	emptyPath := writeWaiverRaw(`{"version":1,"waivers":[` +
		`{"symbol":"wleaf.OneParam","go_version":"go1.27.5","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","read_only_params":[],"file_sha256":` + string(digests) + `,"justification":"test"},` +
		`{"symbol":"wleaf.ZeroParam","go_version":"go1.27.5","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","read_only_params":[],"file_sha256":` + string(digests) + `,"justification":"test"}]}`)
	lfEmpty, err := Scan([]string{"wleaf"}, Options{SrcDir: root, GoVersion: "go1.27.5", GOOS: "linux", GOARCH: "amd64", WaiversPath: emptyPath})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	if lfEmpty.Packages["wleaf"].Symbols["OneParam"].Waived {
		t.Errorf("OneParam waiver with empty read_only_params must be rejected")
	}
	if !lfEmpty.Packages["wleaf"].Symbols["ZeroParam"].Waived {
		t.Errorf("ZeroParam waiver with explicit [] read_only_params should be accepted, rejections=%v", lfEmpty.WaiverRejections)
	}
}

func TestBuildContextHashExtensionsAndIsolatedEnv(t *testing.T) {
	origTags := build.Default.BuildTags
	build.Default.BuildTags = []string{"ambient_tag"}
	defer func() { build.Default.BuildTags = origTags }()

	bctx := NewBuildContext("/fake/goroot", "linux", "amd64")
	if len(bctx.BuildTags) != 0 {
		t.Fatalf("expected ambient BuildTags cleared, got %v", bctx.BuildTags)
	}
	if bctx.CgoEnabled {
		t.Fatalf("expected CgoEnabled=false")
	}

	dir := t.TempDir()
	for _, name := range []string{"a.go", "b.s", "c.S", "d.h", "e.c", "f.cc", "g.cpp"} {
		writeRegFile(t, filepath.Join(dir, name), "package x\n")
	}
	writeRegFile(t, filepath.Join(dir, "win_windows.c"), "// excluded\n")
	got, hasSyso, err := HashPackageDirContext(dir, bctx)
	if err != nil {
		t.Fatalf("HashPackageDirContext failed: %v", err)
	}
	if hasSyso {
		t.Errorf("unexpected hasSyso=true")
	}
	for _, want := range []string{"a.go", "b.s", "c.S", "d.h", "e.c", "f.cc", "g.cpp"} {
		if _, ok := got[want]; !ok {
			t.Errorf("expected %s to be hashed, got keys %v", want, got)
		}
	}
	if _, ok := got["win_windows.c"]; ok {
		t.Errorf("expected win_windows.c excluded on linux/amd64")
	}

	env := WithIsolatedGoEnv([]string{"PATH=/usr/bin", "GOWORK=/evil/go.work", "GOTOOLCHAIN=auto", "GOFLAGS=-tags=evil"})
	m := make(map[string]string)
	for _, kv := range env {
		k, v, ok := strings.Cut(kv, "=")
		if ok {
			m[k] = v
		}
	}
	if m["GOWORK"] != "off" || m["GOTOOLCHAIN"] != "local" {
		t.Errorf("expected GOWORK=off and GOTOOLCHAIN=local, got %v", m)
	}
	if _, hasFlags := m["GOFLAGS"]; hasFlags {
		t.Errorf("expected GOFLAGS stripped, got %q", m["GOFLAGS"])
	}
}

func TestIssue6PuritySoundnessHoles(t *testing.T) {
	root := t.TempDir()
	writeRegFile(t, filepath.Join(root, "holepkg", "holes.go"), `package holepkg

type counter struct{ n int }

func (c *counter) inc() { c.n++ }

var valGlob counter

func CallValGlobPtrMethod() { valGlob.inc() }
func ReadValGlob() int      { return valGlob.n }

var sliceGlob = []int{1, 2, 3}

func helperWrite(s []int)   { s[0] = 42 }
func MutateSliceViaHelper() { helperWrite(sliceGlob) }
func ReadSliceGlob() int    { return sliceGlob[0] }

var roSliceGlob = []int{10, 20}

func helperRead(s []int) int { return s[0] }
func ReadOnlySliceGlob() int { return helperRead(roSliceGlob) }

type box struct{ n int }

func (b *box) set(v int) { b.n = v }

var boxGlob box

func MutateViaMethodExprGlobal()      { (*box).set(&boxGlob, 7) }
func MutateViaMethodExprParam(b *box) { (*box).set(b, 7) }

var appGlob = []int{1, 2}

func MutateZeroAppendGlobal() {
	s := append(appGlob[:len(appGlob):len(appGlob)])
	s[0] = 9
}

func MutateVariadicEmptyAppendParam(p []int, extra []int) {
	s := append(p[:len(p):len(p)], extra...)
	s[0] = 9
}

var loopGlob = []int{1, 2}

func MutateLoopBackEdgeParam(p []int) {
	var alias []int
	for i := 0; i < 2; i++ {
		if alias != nil {
			alias[0] = 99
		}
		alias = p
	}
}

func MutateLoopBackEdgeGlobal() {
	var alias []int
	for i := 0; i < 2; i++ {
		if alias != nil {
			alias[0] = 99
		}
		alias = loopGlob
	}
}
`)
	lf, err := Scan([]string{"holepkg"}, Options{
		SrcDir:    root,
		GoVersion: "go1.27.5",
		GOOS:      "linux",
		GOARCH:    "amd64",
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	syms := lf.Packages["holepkg"].Symbols

	// 1. Value global pointer-receiver method call
	if rep := syms["CallValGlobPtrMethod"]; rep == nil || rep.Status != Impure {
		t.Errorf("CallValGlobPtrMethod: expected IMPURE, got %+v", rep)
	}
	if rep := syms["ReadValGlob"]; rep == nil || rep.Status != Impure {
		t.Errorf("ReadValGlob: expected IMPURE (valGlob mutated via pointer method), got %+v", rep)
	}

	// 2. Non-builtin function global write (+ read-only helper negative control)
	if rep := syms["MutateSliceViaHelper"]; rep == nil || rep.Status != Impure {
		t.Errorf("MutateSliceViaHelper: expected IMPURE, got %+v", rep)
	}
	if rep := syms["ReadSliceGlob"]; rep == nil || rep.Status != Impure {
		t.Errorf("ReadSliceGlob: expected IMPURE (sliceGlob mutated via helperWrite), got %+v", rep)
	}
	if rep := syms["ReadOnlySliceGlob"]; rep == nil || rep.Status == Impure {
		t.Errorf("ReadOnlySliceGlob: expected pure (roSliceGlob never mutated), got %+v", rep)
	}

	// 3. Method expression argument alignment
	if rep := syms["MutateViaMethodExprGlobal"]; rep == nil || rep.Status != Impure {
		t.Errorf("MutateViaMethodExprGlobal: expected IMPURE, got %+v", rep)
	}
	if rep := syms["MutateViaMethodExprParam"]; rep == nil || len(rep.ReadOnlyParams) < 1 || rep.ReadOnlyParams[0] {
		t.Errorf("MutateViaMethodExprParam: expected param 0 read_only=false, got %+v", rep)
	}

	// 4. Zero-element / variadic append alias preservation
	if rep := syms["MutateZeroAppendGlobal"]; rep == nil || rep.Status != Impure {
		t.Errorf("MutateZeroAppendGlobal: expected IMPURE, got %+v", rep)
	}
	if rep := syms["MutateVariadicEmptyAppendParam"]; rep == nil || len(rep.ReadOnlyParams) < 1 || rep.ReadOnlyParams[0] {
		t.Errorf("MutateVariadicEmptyAppendParam: expected param 0 read_only=false, got %+v", rep)
	}

	// 5. Loop back-edge alias propagation
	if rep := syms["MutateLoopBackEdgeParam"]; rep == nil || len(rep.ReadOnlyParams) < 1 || rep.ReadOnlyParams[0] {
		t.Errorf("MutateLoopBackEdgeParam: expected param 0 read_only=false, got %+v", rep)
	}
	if rep := syms["MutateLoopBackEdgeGlobal"]; rep == nil || rep.Status != Impure {
		t.Errorf("MutateLoopBackEdgeGlobal: expected IMPURE, got %+v", rep)
	}
}
