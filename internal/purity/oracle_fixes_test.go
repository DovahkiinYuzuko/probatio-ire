package purity

import (
	"encoding/json"
	"path/filepath"
	"testing"
)

func TestOracleB9CompositeLitAndStructRefAliasing(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "aliaspkg", "alias.go"), `package aliaspkg

var globalSlice = []int{1, 2, 3}

type box struct {
	data []int
}

func (b box) touch() {
	b.data[0] = 99
}

func MutateViaStructMethod(s []int) {
	b := box{data: s}
	b.touch()
}

func MutateViaArrayLit(s []int) {
	arr := [1][]int{s}
	arr[0][0] = 55
}

func MutateViaNestedSliceLit(s []int) {
	ss := [][]int{s}
	ss[0][0] = 77
}

func MutateViaMapLit(s []int) {
	m := map[int][]int{0: s}
	m[0][0] = 88
}

func MutateGlobalViaArrayLit() {
	arr := [1][]int{globalSlice}
	arr[0][0] = 44
}

func ReadOnlyViaStruct(s []int) int {
	b := box{data: s}
	return len(b.data)
}
`)
	lf, err := Scan([]string{"aliaspkg"}, Options{
		SrcDir:    root,
		GoVersion: "go1.19.8",
		GOOS:      "linux",
		GOARCH:    "amd64",
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	pkg := lf.Packages["aliaspkg"]
	for _, name := range []string{
		"MutateViaStructMethod",
		"MutateViaArrayLit",
		"MutateViaNestedSliceLit",
		"MutateViaMapLit",
	} {
		sym := pkg.Symbols[name]
		if sym == nil || sym.Status != PureIsolatedMut || len(sym.ReadOnlyParams) != 1 || sym.ReadOnlyParams[0] {
			t.Errorf("%s: expected PURE_ISOLATED_MUT with read_only_params=[false], got %+v", name, sym)
		}
	}
	if sym := pkg.Symbols["MutateGlobalViaArrayLit"]; sym == nil || sym.Status != Impure {
		t.Errorf("MutateGlobalViaArrayLit: expected IMPURE, got %+v", sym)
	}
	if ro := pkg.Symbols["ReadOnlyViaStruct"]; ro == nil || ro.Status != PureTotal {
		t.Errorf("ReadOnlyViaStruct: expected PURE_TOTAL, got %+v", ro)
	}
}

func TestOracleG4WaiverHardening(t *testing.T) {
	root := t.TempDir()
	h1 := writeFile(t, filepath.Join(root, "wpkg", "a.go"), `package wpkg
var counter int
func AsmLeaf(x int) int
func ImpureLeaf() { counter = 42 }
`)
	h2 := writeFile(t, filepath.Join(root, "wpkg", "b.go"), `package wpkg
func Helper(x int) int { return x }
`)
	optsBase := Options{SrcDir: root, GoVersion: "go1.19.8", GOOS: "linux", GOARCH: "amd64"}

	// 1. Duplicate JSON key in waiver rejected at load time.
	dupPath := filepath.Join(t.TempDir(), "dup.json")
	writeFile(t, dupPath, `{"version":1,"waivers":[{"symbol":"wpkg.AsmLeaf","symbol":"wpkg.AsmLeaf","go_version":"go1.19.8","goos":"linux","goarch":"amd64","status":"PURE_TOTAL","file_sha256":{"a.go":"`+h1+`","b.go":"`+h2+`"},"justification":"ok"}]}`)
	optsDup := optsBase
	optsDup.WaiversPath = dupPath
	if _, err := Scan([]string{"wpkg"}, optsDup); err == nil {
		t.Fatalf("expected duplicate JSON key in waiver to return error")
	}

	writeWF := func(entry WaiverEntry) string {
		p := filepath.Join(t.TempDir(), "w.json")
		b, err := json.Marshal(WaiverFile{Version: 1, Waivers: []WaiverEntry{entry}})
		if err != nil {
			t.Fatal(err)
		}
		writeFile(t, p, string(b))
		return p
	}

	// 2. Partial file_sha256 rejected.
	optsPartial := optsBase
	optsPartial.WaiversPath = writeWF(WaiverEntry{
		Symbol:        "wpkg.AsmLeaf",
		GoVersion:     "go1.19.8",
		GOOS:          "linux",
		GOARCH:        "amd64",
		Status:        PureTotal,
		FileSHA256:    map[string]string{"a.go": h1},
		Justification: "missing b.go",
	})
	lfP, err := Scan([]string{"wpkg"}, optsPartial)
	if err != nil {
		t.Fatal(err)
	}
	if lfP.Packages["wpkg"].Symbols["AsmLeaf"].Status != Inconclusive {
		t.Fatalf("expected partial file_sha256 waiver rejected, got %+v", lfP.Packages["wpkg"].Symbols["AsmLeaf"])
	}

	// 3. Empty justification rejected.
	optsEmptyJ := optsBase
	optsEmptyJ.WaiversPath = writeWF(WaiverEntry{
		Symbol:        "wpkg.AsmLeaf",
		GoVersion:     "go1.19.8",
		GOOS:          "linux",
		GOARCH:        "amd64",
		Status:        PureTotal,
		FileSHA256:    map[string]string{"a.go": h1, "b.go": h2},
		Justification: "   ",
	})
	lfJ, err := Scan([]string{"wpkg"}, optsEmptyJ)
	if err != nil {
		t.Fatal(err)
	}
	if lfJ.Packages["wpkg"].Symbols["AsmLeaf"].Status != Inconclusive {
		t.Fatalf("expected blank justification waiver rejected, got %+v", lfJ.Packages["wpkg"].Symbols["AsmLeaf"])
	}

	// 4. Cannot waive definitively IMPURE symbol.
	optsImp := optsBase
	optsImp.WaiversPath = writeWF(WaiverEntry{
		Symbol:        "wpkg.ImpureLeaf",
		GoVersion:     "go1.19.8",
		GOOS:          "linux",
		GOARCH:        "amd64",
		Status:        PureTotal,
		FileSHA256:    map[string]string{"a.go": h1, "b.go": h2},
		Justification: "should not waive impure write",
	})
	lfI, err := Scan([]string{"wpkg"}, optsImp)
	if err != nil {
		t.Fatal(err)
	}
	if lfI.Packages["wpkg"].Symbols["ImpureLeaf"].Status != Impure {
		t.Fatalf("expected IMPURE symbol waiver rejected, got %+v", lfI.Packages["wpkg"].Symbols["ImpureLeaf"])
	}
}
