package purity

import (
	"os"
	"path/filepath"
	"testing"
)

func TestWave1HardeningPurityFixes(t *testing.T) {
	root := t.TempDir()
	write := func(rel, body string) {
		t.Helper()
		full := filepath.Join(root, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	write("p1/p1.go", `package p1

func CapCappedWrite(p []byte) int {
	s := p[0:1:1]
	s[0] = 42
	return len(s)
}

func CapCappedCopy(p []byte, src []byte) int {
	s := p[0:1:1]
	return copy(s, src)
}

func CapCappedAppendOnly(p []byte) int {
	s := append(p[0:1:1], 7)
	return len(s)
}
`)

	write("p2/p2.go", `package p2

var gSlice = []byte{1, 2, 3}

func NakedEscapeGlobal() (out []byte) {
	out = gSlice
	return
}

func NakedMutParam(p []byte) (out []byte) {
	p[0] = 9
	out = p
	return
}
`)

	write("p3/p3.go", `package p3

func sideEffect() int {
	println("boom")
	return 1
}

var _ = sideEffect()

func PureFn(x int) int { return x + 1 }
`)

	write("p4/p4.go", `package p4

var mClear = map[string]int{"a": 1}
var sInitClosure = []int{1, 2}
var sAlias = []int{1, 2}
var sRebind = []int{1, 2}
var sink func()

func init() {
	sink = func() {
		sInitClosure[0] = 99
	}
}

func ClearGlobal() {
	clear(mClear)
}

func ReadInitClosureGlobal() int {
	return sInitClosure[0]
}

func MutateViaAlias() {
	local := sAlias
	local[0] = 7
}

func ReadAliasGlobal() int {
	return sAlias[0]
}

func ReadOnlyRebind() int {
	local := sRebind
	local = local[1:]
	return local[0]
}
`)

	write("p5/p5.go", `package p5

type Buf struct{ data []byte }

func (b *Buf) Bytes() []byte { return b.data }

func MutViaMethodRecv(b *Buf) {
	s := b.Bytes()
	s[0] = 1
}

type myBytes []byte

var gBytes = []byte{1, 2, 3}

func ReturnConvertedGlobal() []byte {
	c := myBytes(gBytes)
	return []byte(c)
}

func MultiAliasOverwrite(a []byte) []byte {
	x := gBytes
	x = a
	return x
}

func pair(a []byte) (int, []byte) {
	return len(a), a
}

func MultiReturnSecondSlot(p []byte) {
	_, s := pair(p)
	s[0] = 5
}

func writeSecond(_ int, b []byte) {
	b[0] = 3
}

func MultiReturnForward(p []byte) {
	writeSecond(pair(p))
}
`)

	write("p6/p6.go", `package p6

type Holder struct {
	arr [4]int
}

func MutFixedArrayViaPtr(h *Holder) {
	h.arr[0] = 11
}

func MutParenPtr(p *int) {
	(*p) = 22
}

func impurePtr() *int {
	println("lhs side effect")
	x := 1
	return &x
}

func ImpureLHSDeref() {
	*impurePtr() = 33
}

func MutValueArrayCopy(h Holder) int {
	h.arr[0] = 44
	return h.arr[0]
}
`)

	write("p7/p7.go", `package p7

import "unsafe"

type UP = unsafe.Pointer

func ConvertAlias(p *int) uintptr {
	return uintptr(UP(p))
}

func id[T any](x T) T { return x }

func GenericAlias(x UP) UP {
	return id[UP](x)
}
`)

	write("p11/p11.go", `package p11

func ConstSwitchFallthrough() int {
	switch 1 {
	case 1:
		fallthrough
	case 2:
		println("fell through")
		return 2
	default:
		return 0
	}
}
`)

	write("certpkg/certpkg.go", `package certpkg

func helper(x int) int { return x * 2 }

func Entry(x int) int {
	return helper(x) + 1
}
`)

	lf, err := Scan([]string{"p1", "p2", "p3", "p4", "p5", "p6", "p7", "p11", "certpkg"}, Options{SrcDir: root})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}

	assertRO := func(pkg, sym string, idx int, want bool) {
		t.Helper()
		sr := lf.Packages[pkg].Symbols[sym]
		if sr == nil {
			t.Fatalf("%s.%s missing", pkg, sym)
		}
		if idx >= len(sr.ReadOnlyParams) || sr.ReadOnlyParams[idx] != want {
			t.Errorf("%s.%s readOnlyParams[%d] = %v, want %v (status=%s reason=%q)", pkg, sym, idx, sr.ReadOnlyParams, want, sr.Status, sr.Reason)
		}
	}
	assertStatus := func(pkg, sym string, want Status) {
		t.Helper()
		sr := lf.Packages[pkg].Symbols[sym]
		if sr == nil {
			t.Fatalf("%s.%s missing", pkg, sym)
		}
		if sr.Status != want {
			t.Errorf("%s.%s status = %s, want %s (reason=%q ro=%v)", pkg, sym, sr.Status, want, sr.Reason, sr.ReadOnlyParams)
		}
	}

	// P1
	assertRO("p1", "CapCappedWrite", 0, false)
	assertStatus("p1", "CapCappedWrite", PureIsolatedMut)
	assertRO("p1", "CapCappedCopy", 0, false)
	assertStatus("p1", "CapCappedCopy", PureIsolatedMut)
	assertRO("p1", "CapCappedAppendOnly", 0, true)
	assertStatus("p1", "CapCappedAppendOnly", PurePartial)

	// P2
	assertStatus("p2", "NakedEscapeGlobal", Impure)
	if !lf.Packages["p2"].Symbols["NakedEscapeGlobal"].Cert.EscapesGlobals {
		t.Errorf("p2.NakedEscapeGlobal cert expected EscapesGlobals=true")
	}
	assertStatus("p2", "NakedMutParam", Impure)

	// P3
	if lf.Packages["p3"].InitPure {
		t.Errorf("p3 expected InitPure=false for var _ = sideEffect()")
	}

	// P4
	assertStatus("p4", "ClearGlobal", Impure)
	if !lf.Packages["p4"].Symbols["ClearGlobal"].Cert.MutatesGlobals {
		t.Errorf("p4.ClearGlobal cert expected MutatesGlobals=true")
	}
	assertStatus("p4", "ReadInitClosureGlobal", Impure)
	assertStatus("p4", "ReadAliasGlobal", Impure)
	assertStatus("p4", "ReadOnlyRebind", PurePartial)

	// P5
	assertRO("p5", "MutViaMethodRecv", 0, false)
	assertStatus("p5", "MutViaMethodRecv", PureIsolatedMut)
	assertStatus("p5", "ReturnConvertedGlobal", Impure)
	assertStatus("p5", "MultiAliasOverwrite", Impure)
	assertRO("p5", "MultiReturnSecondSlot", 0, false)
	assertStatus("p5", "MultiReturnSecondSlot", PureIsolatedMut)
	assertStatus("p5", "MultiReturnForward", Inconclusive)

	// P6
	assertRO("p6", "MutFixedArrayViaPtr", 0, false)
	assertStatus("p6", "MutFixedArrayViaPtr", PureIsolatedMut)
	assertRO("p6", "MutParenPtr", 0, false)
	assertStatus("p6", "MutParenPtr", PureIsolatedMut)
	assertStatus("p6", "ImpureLHSDeref", Impure)
	assertRO("p6", "MutValueArrayCopy", 0, true)

	// P7
	assertStatus("p7", "ConvertAlias", Inconclusive)
	assertStatus("p7", "GenericAlias", Inconclusive)

	// P11
	assertStatus("p11", "ConstSwitchFallthrough", Impure)

	// PurityCert determinism and content
	entry := lf.Packages["certpkg"].Symbols["Entry"]
	if entry == nil || entry.Cert == nil {
		t.Fatalf("certpkg.Entry missing cert")
	}
	if entry.Cert.Version != PurityCertVersion {
		t.Errorf("cert version = %d, want %d", entry.Cert.Version, PurityCertVersion)
	}
	if entry.Cert.Status != string(PureTotal) {
		t.Errorf("cert status = %s, want PURE_TOTAL", entry.Cert.Status)
	}
	if len(entry.Cert.DirectCallees) != 1 || entry.Cert.DirectCallees[0] != "certpkg.helper" {
		t.Errorf("cert direct_callees = %v, want [certpkg.helper]", entry.Cert.DirectCallees)
	}
	if got, want := entry.Cert.SummarySHA256, entry.Cert.ComputeSummarySHA256(); got != want || len(got) != 64 {
		t.Errorf("cert digest mismatch: got=%q want=%q", got, want)
	}
	tampered := *entry.Cert
	tampered.Status = string(Impure)
	if tampered.ComputeSummarySHA256() == entry.Cert.SummarySHA256 {
		t.Errorf("tampered cert produced identical digest")
	}
}
