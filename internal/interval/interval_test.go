package interval_test

import (
	"math"
	"math/big"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/interval"
	"probatio-ire/internal/types"
)

func TestIntervalExactInt64Boundaries(t *testing.T) {
	// Bounded addition fits int64
	r, st := interval.Add(interval.Range(0, 100), interval.Range(0, 100))
	if st != interval.StatusProved || !r.Equal(interval.Range(0, 200)) {
		t.Fatalf("Add [0,100]+[0,100] = (%s, %s)", r, st)
	}
	// Guaranteed overflow
	_, st = interval.Add(interval.Const(math.MaxInt64), interval.Const(1))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Add MaxInt64+1 expected ALWAYS_OVERFLOW, got %s", st)
	}
	_, st = interval.Sub(interval.Const(math.MinInt64), interval.Const(1))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Sub MinInt64-1 expected ALWAYS_OVERFLOW, got %s", st)
	}
	_, st = interval.Neg(interval.Const(math.MinInt64))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Neg MinInt64 expected ALWAYS_OVERFLOW, got %s", st)
	}
	// Straddling addition clamps to int64 and reports RUNTIME_CHECKED
	r, st = interval.Add(interval.Range(math.MaxInt64-5, math.MaxInt64), interval.Range(0, 10))
	if st != interval.StatusRuntimeChecked || !r.Equal(interval.Range(math.MaxInt64-5, math.MaxInt64)) {
		t.Fatalf("straddling Add = (%s, %s)", r, st)
	}
	// Multiplication with mixed signs
	r, st = interval.Mul(interval.Range(-10, 20), interval.Range(-5, 3))
	if st != interval.StatusProved || !r.Equal(interval.Range(-100, 60)) {
		t.Fatalf("Mul [-10,20]*[-5,3] = (%s, %s)", r, st)
	}
	_, st = interval.Mul(interval.Const(math.MinInt64), interval.Const(-1))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Mul MinInt64*-1 expected ALWAYS_OVERFLOW, got %s", st)
	}
	// Division edge cases
	_, st = interval.Div(interval.Const(42), interval.Const(0))
	if st != interval.StatusAlwaysDivZero {
		t.Fatalf("Div 42/0 expected ALWAYS_DIV_ZERO, got %s", st)
	}
	_, st = interval.Div(interval.Const(math.MinInt64), interval.Const(-1))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Div MinInt64/-1 expected ALWAYS_OVERFLOW, got %s", st)
	}
	r, st = interval.Div(interval.Range(10, 20), interval.Range(-2, 2))
	if st != interval.StatusRuntimeChecked || !r.Equal(interval.Range(-20, 20)) {
		t.Fatalf("Div [10,20]/[-2,2] = (%s, %s)", r, st)
	}
	r, st = interval.Div(interval.Range(-7, -7), interval.Range(2, 2))
	if st != interval.StatusProved || !r.Equal(interval.Const(-3)) {
		t.Fatalf("Div -7/2 expected -3, got (%s, %s)", r, st)
	}
	// Modulo edge cases
	_, st = interval.Mod(interval.Const(42), interval.Const(0))
	if st != interval.StatusAlwaysDivZero {
		t.Fatalf("Mod 42%%0 expected ALWAYS_DIV_ZERO, got %s", st)
	}
	_, st = interval.Mod(interval.Const(math.MinInt64), interval.Const(-1))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Mod MinInt64%%-1 expected ALWAYS_OVERFLOW, got %s", st)
	}
	r, st = interval.Mod(interval.Range(0, 1000), interval.Range(5, 10))
	if st != interval.StatusProved || !r.Equal(interval.Range(0, 9)) {
		t.Fatalf("Mod [0,1000]%%[5,10] = (%s, %s)", r, st)
	}
	// Threshold widening
	th := interval.SortUniqueThresholds([]*big.Int{big.NewInt(0), big.NewInt(10), big.NewInt(100)})
	w := interval.Widen(interval.Range(0, 1), interval.Range(0, 2), th)
	if !w.Equal(interval.Range(0, 10)) {
		t.Fatalf("Widen expected [0, 10], got %s", w)
	}
	// Union with gap must NOT be satisfied by convex hull [1, 3]
	gapUnion := &types.Type{
		Kind:    types.KNamed,
		Name:    "OneOrThree",
		Base:    types.KInt,
		IsUnion: true,
		Literals: []ast.Literal{
			{Kind: ast.LitInt, Int: 1},
			{Kind: ast.LitInt, Int: 3},
		},
	}
	if interval.SatisfiesType(interval.Range(1, 3), gapUnion) {
		t.Fatalf("convex hull [1, 3] must not satisfy union 1 | 3")
	}
	if !interval.SatisfiesType(interval.Const(3), gapUnion) {
		t.Fatalf("singleton [3, 3] should satisfy union 1 | 3")
	}
	if interval.SatisfiesType(interval.TopInt64(), gapUnion) {
		t.Fatalf("TopInt64 must not satisfy finite union")
	}
}

func TestIntervalInt64FastPathAndFallbackBoundaries(t *testing.T) {
	// Neg straddling MinInt64
	r, st := interval.Neg(interval.Range(math.MinInt64, 5))
	if st != interval.StatusRuntimeChecked || !r.Equal(interval.Range(-5, math.MaxInt64)) {
		t.Fatalf("Neg([MinInt64, 5]) = (%s, %s)", r, st)
	}
	// Sub with y == MinInt64
	_, st = interval.Sub(interval.Const(0), interval.Const(math.MinInt64))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Sub(0, MinInt64) expected ALWAYS_OVERFLOW, got %s", st)
	}
	r, st = interval.Sub(interval.Const(-1), interval.Const(math.MinInt64))
	if st != interval.StatusProved || !r.Equal(interval.Const(math.MaxInt64)) {
		t.Fatalf("Sub(-1, MinInt64) = (%s, %s)", r, st)
	}
	r, st = interval.Sub(interval.Const(math.MinInt64), interval.Const(math.MinInt64))
	if st != interval.StatusProved || !r.Equal(interval.Const(0)) {
		t.Fatalf("Sub(MinInt64, MinInt64) = (%s, %s)", r, st)
	}
	// Mul 128-bit overflow & straddling
	_, st = interval.Mul(interval.Const(math.MinInt64), interval.Const(math.MinInt64))
	if st != interval.StatusAlwaysOverflow {
		t.Fatalf("Mul(MinInt64, MinInt64) expected ALWAYS_OVERFLOW, got %s", st)
	}
	r, st = interval.Mul(interval.Range(-1<<40, 1<<40), interval.Range(-1<<40, 1<<40))
	if st != interval.StatusRuntimeChecked || !r.Equal(interval.TopInt64()) {
		t.Fatalf("Mul straddling 2^80 = (%s, %s)", r, st)
	}
	// Div (MinInt64, -1) soundness corners
	r, st = interval.Div(interval.Range(math.MinInt64, -2), interval.Range(-2, -1))
	if st != interval.StatusRuntimeChecked || !r.Equal(interval.Range(1, math.MaxInt64)) {
		t.Fatalf("Div([MinInt64, -2], [-2, -1]) = (%s, %s), want ([1, MaxInt64], RUNTIME_CHECKED)", r, st)
	}
	r, st = interval.Div(interval.Range(math.MinInt64, math.MinInt64), interval.Range(-1, 1))
	if st != interval.StatusRuntimeChecked || !r.Equal(interval.TopInt64()) {
		t.Fatalf("Div([MinInt64, MinInt64], [-1, 1]) = (%s, %s), want (TopInt64, RUNTIME_CHECKED)", r, st)
	}
	// Mod with MinInt64 divisor
	r, st = interval.Mod(interval.Range(math.MinInt64, 0), interval.Const(math.MinInt64))
	if st != interval.StatusProved || !r.Equal(interval.Range(math.MinInt64+1, 0)) {
		t.Fatalf("Mod([MinInt64, 0], [MinInt64, MinInt64]) = (%s, %s)", r, st)
	}
	// NarrowCompare at MinInt64 / MaxInt64 boundaries
	tl, tr, fl, fr := interval.NarrowCompare("<", interval.Const(math.MaxInt64), interval.TopInt64())
	if !tl.Bottom || !tr.Bottom || !fl.Equal(interval.Const(math.MaxInt64)) || !fr.Equal(interval.TopInt64()) {
		t.Fatalf("NarrowCompare(<, MaxInt64, Top) = (%s, %s, %s, %s)", tl, tr, fl, fr)
	}
	tl, tr, fl, fr = interval.NarrowCompare("!=", interval.Range(0, math.MaxInt64), interval.Const(math.MaxInt64))
	if !tl.Equal(interval.Range(0, math.MaxInt64-1)) || !tr.Equal(interval.Const(math.MaxInt64)) || !fl.Equal(interval.Const(math.MaxInt64)) || !fr.Equal(interval.Const(math.MaxInt64)) {
		t.Fatalf("NarrowCompare(!=, [0, MaxInt64], MaxInt64) = (%s, %s, %s, %s)", tl, tr, fl, fr)
	}
	// BigRange out-of-int64 fallback + ContainsInt64
	huge := new(big.Int).Lsh(big.NewInt(1), 80)
	negHuge := new(big.Int).Neg(huge)
	bigIV := interval.BigRange(negHuge, huge)
	if bigIV.FitsInt64() || !bigIV.ContainsInt64(0) || !bigIV.ContainsInt64(math.MinInt64) || !bigIV.ContainsInt64(math.MaxInt64) {
		t.Fatalf("BigRange ContainsInt64 failed for %s", bigIV)
	}
	// Widen sort.Search boundary checks
	th := interval.SortUniqueThresholds([]*big.Int{big.NewInt(-10), big.NewInt(0), big.NewInt(10), big.NewInt(100)})
	if w := interval.Widen(interval.Range(0, 5), interval.Range(-1, 10), th); !w.Equal(interval.Range(-10, 10)) {
		t.Fatalf("Widen exact/below threshold got %s, want [-10, 10]", w)
	}
	if w := interval.Widen(interval.Range(0, 5), interval.Range(-100, 101), th); !w.Equal(interval.TopInt64()) {
		t.Fatalf("Widen beyond thresholds got %s, want TopInt64", w)
	}
}

func BenchmarkIntervalOps(b *testing.B) {
	a := interval.Range(-1000, 5000)
	c := interval.Range(1, 100)
	th := interval.SortUniqueThresholds([]*big.Int{
		big.NewInt(-10000), big.NewInt(-100), big.NewInt(0), big.NewInt(100), big.NewInt(10000),
	})
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		r1, _ := interval.Add(a, c)
		r2, _ := interval.Sub(r1, c)
		r3, _ := interval.Mul(r2, interval.Range(-2, 3))
		r4, _ := interval.Div(r3, c)
		r5, _ := interval.Mod(r4, c)
		_ = interval.Widen(a, r5, th)
	}
}
