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
}
