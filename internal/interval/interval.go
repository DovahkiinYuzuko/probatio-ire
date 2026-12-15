// Package interval implements exact arbitrary-precision (math/big.Int) interval
// arithmetic for Probatio Ire's trapping signed 64-bit integer semantics.
package interval

import (
	"fmt"
	"math"
	"math/big"
	"sort"

	"probatio-ire/internal/types"
)

var (
	minI64 = big.NewInt(math.MinInt64)
	maxI64 = big.NewInt(math.MaxInt64)
	zero   = big.NewInt(0)
	one    = big.NewInt(1)
	negOne = big.NewInt(-1)
)

// MinInt64Big returns a copy of -2^63.
func MinInt64Big() *big.Int { return new(big.Int).Set(minI64) }

// MaxInt64Big returns a copy of 2^63 - 1.
func MaxInt64Big() *big.Int { return new(big.Int).Set(maxI64) }

// OpStatus classifies the overflow / zero-divisor safety of an int64 operation.
type OpStatus string

const (
	StatusProved         OpStatus = "PROVED"
	StatusRuntimeChecked OpStatus = "RUNTIME_CHECKED"
	StatusAlwaysOverflow OpStatus = "ALWAYS_OVERFLOW"
	StatusAlwaysDivZero  OpStatus = "ALWAYS_DIV_ZERO"
)

// Interval represents a closed integer interval [Lo, Hi] over mathematical Z,
// or the empty interval when Bottom is true.
type Interval struct {
	Lo     *big.Int
	Hi     *big.Int
	Bottom bool
}

func cloneBig(x *big.Int) *big.Int {
	if x == nil {
		return nil
	}
	return new(big.Int).Set(x)
}

// Bot returns the empty (unreachable) interval.
func Bot() Interval { return Interval{Bottom: true} }

// TopInt64 returns [-2^63, 2^63 - 1].
func TopInt64() Interval {
	return Interval{Lo: cloneBig(minI64), Hi: cloneBig(maxI64)}
}

// Const returns the singleton interval [v, v].
func Const(v int64) Interval {
	b := big.NewInt(v)
	return Interval{Lo: b, Hi: cloneBig(b)}
}

// Range returns [lo, hi], or Bot if lo > hi.
func Range(lo, hi int64) Interval {
	if lo > hi {
		return Bot()
	}
	return Interval{Lo: big.NewInt(lo), Hi: big.NewInt(hi)}
}

// BigRange returns [lo, hi] (copying endpoints), or Bot if lo > hi.
func BigRange(lo, hi *big.Int) Interval {
	if lo == nil || hi == nil || lo.Cmp(hi) > 0 {
		return Bot()
	}
	return Interval{Lo: cloneBig(lo), Hi: cloneBig(hi)}
}

// Clone returns a deep copy of iv.
func (iv Interval) Clone() Interval {
	if iv.Bottom {
		return Bot()
	}
	return Interval{Lo: cloneBig(iv.Lo), Hi: cloneBig(iv.Hi)}
}

// String renders the interval in standard bracket notation.
func (iv Interval) String() string {
	if iv.Bottom {
		return "⊥"
	}
	return fmt.Sprintf("[%s, %s]", iv.Lo.String(), iv.Hi.String())
}

// Equal reports whether iv and other represent the same set of integers.
func (iv Interval) Equal(other Interval) bool {
	if iv.Bottom && other.Bottom {
		return true
	}
	if iv.Bottom != other.Bottom {
		return false
	}
	return iv.Lo.Cmp(other.Lo) == 0 && iv.Hi.Cmp(other.Hi) == 0
}

// ContainsBig reports whether x is inside iv.
func (iv Interval) ContainsBig(x *big.Int) bool {
	if iv.Bottom || x == nil {
		return false
	}
	return iv.Lo.Cmp(x) <= 0 && x.Cmp(iv.Hi) <= 0
}

// ContainsInt64 reports whether v is inside iv.
func (iv Interval) ContainsInt64(v int64) bool {
	return iv.ContainsBig(big.NewInt(v))
}

// IsSingletonBig reports whether iv == [x, x].
func (iv Interval) IsSingletonBig(x *big.Int) bool {
	if iv.Bottom || x == nil {
		return false
	}
	return iv.Lo.Cmp(x) == 0 && iv.Hi.Cmp(x) == 0
}

// FitsInt64 reports whether iv is empty or wholly contained within [-2^63, 2^63 - 1].
func (iv Interval) FitsInt64() bool {
	if iv.Bottom {
		return true
	}
	return iv.Lo.Cmp(minI64) >= 0 && iv.Hi.Cmp(maxI64) <= 0
}

// FromType derives the tight sound int64 interval enclosing all valid inhabitants of t.
// Non-integer types return (Bot(), false).
func FromType(t *types.Type) (Interval, bool) {
	if t == nil {
		return Bot(), false
	}
	if t.Kind == types.KInt {
		return TopInt64(), true
	}
	if t.Kind == types.KNamed && t.Base == types.KInt {
		if t.IsUnion {
			if len(t.Literals) == 0 {
				return Bot(), true
			}
			iv := Const(t.Literals[0].Int)
			for _, l := range t.Literals[1:] {
				iv = Join(iv, Const(l.Int))
			}
			return iv, true
		}
		iv := TopInt64()
		for _, c := range t.Constraints {
			if c.Kind == "range" && !c.IsFloat {
				iv = Meet(iv, Range(c.MinInt, c.MaxInt))
			}
		}
		return iv, true
	}
	return Bot(), false
}

// SatisfiesType reports whether every integer in iv is guaranteed to inhabit the refined int type t.
func SatisfiesType(iv Interval, t *types.Type) bool {
	if t == nil || t.Kind != types.KNamed || t.Base != types.KInt || iv.Bottom || !iv.FitsInt64() {
		return false
	}
	if t.IsUnion {
		allowed := make(map[int64]bool, len(t.Literals))
		for _, l := range t.Literals {
			allowed[l.Int] = true
		}
		span := new(big.Int).Sub(iv.Hi, iv.Lo)
		span.Add(span, big.NewInt(1))
		if span.Cmp(big.NewInt(int64(len(allowed)))) > 0 {
			return false
		}
		lo := iv.Lo.Int64()
		hi := iv.Hi.Int64()
		for v := lo; ; v++ {
			if !allowed[v] {
				return false
			}
			if v == hi {
				break
			}
		}
		return true
	}
	lo := iv.Lo.Int64()
	hi := iv.Hi.Int64()
	for _, c := range t.Constraints {
		if c.Kind == "range" && !c.IsFloat {
			if lo < c.MinInt || hi > c.MaxInt {
				return false
			}
		} else {
			return false
		}
	}
	return true
}

func bigMin(xs ...*big.Int) *big.Int {
	m := xs[0]
	for _, x := range xs[1:] {
		if x.Cmp(m) < 0 {
			m = x
		}
	}
	return cloneBig(m)
}

func bigMax(xs ...*big.Int) *big.Int {
	m := xs[0]
	for _, x := range xs[1:] {
		if x.Cmp(m) > 0 {
			m = x
		}
	}
	return cloneBig(m)
}

// Join returns the convex hull of a and b.
func Join(a, b Interval) Interval {
	if a.Bottom {
		return b.Clone()
	}
	if b.Bottom {
		return a.Clone()
	}
	return Interval{Lo: bigMin(a.Lo, b.Lo), Hi: bigMax(a.Hi, b.Hi)}
}

// Meet returns the intersection of a and b.
func Meet(a, b Interval) Interval {
	if a.Bottom || b.Bottom {
		return Bot()
	}
	return BigRange(bigMax(a.Lo, b.Lo), bigMin(a.Hi, b.Hi))
}

// Widen applies threshold widening bounded by [MinInt64, MaxInt64].
// thresholds must be sorted in ascending order.
func Widen(prev, next Interval, thresholds []*big.Int) Interval {
	if prev.Bottom {
		return next.Clone()
	}
	if next.Bottom {
		return prev.Clone()
	}
	lo := cloneBig(prev.Lo)
	if next.Lo.Cmp(prev.Lo) < 0 {
		chosen := cloneBig(minI64)
		for i := len(thresholds) - 1; i >= 0; i-- {
			if thresholds[i].Cmp(next.Lo) <= 0 {
				chosen = cloneBig(thresholds[i])
				break
			}
		}
		lo = chosen
	}
	hi := cloneBig(prev.Hi)
	if next.Hi.Cmp(prev.Hi) > 0 {
		chosen := cloneBig(maxI64)
		for _, th := range thresholds {
			if th.Cmp(next.Hi) >= 0 {
				chosen = cloneBig(th)
				break
			}
		}
		hi = chosen
	}
	return Meet(BigRange(lo, hi), TopInt64())
}

// SortUniqueThresholds sorts and deduplicates threshold constants within int64.
func SortUniqueThresholds(raw []*big.Int) []*big.Int {
	if len(raw) == 0 {
		return nil
	}
	cp := make([]*big.Int, 0, len(raw))
	for _, x := range raw {
		if x != nil && x.Cmp(minI64) >= 0 && x.Cmp(maxI64) <= 0 {
			cp = append(cp, cloneBig(x))
		}
	}
	sort.Slice(cp, func(i, j int) bool { return cp[i].Cmp(cp[j]) < 0 })
	out := cp[:0]
	for _, x := range cp {
		if len(out) == 0 || out[len(out)-1].Cmp(x) != 0 {
			out = append(out, x)
		}
	}
	return out
}

func classifyInt64(raw Interval) (Interval, OpStatus) {
	if raw.Bottom {
		return Bot(), StatusProved
	}
	if raw.Hi.Cmp(minI64) < 0 || raw.Lo.Cmp(maxI64) > 0 {
		return Bot(), StatusAlwaysOverflow
	}
	if raw.Lo.Cmp(minI64) >= 0 && raw.Hi.Cmp(maxI64) <= 0 {
		return raw, StatusProved
	}
	// Trapping semantics: execution only proceeds along values that fit in int64.
	return Meet(raw, TopInt64()), StatusRuntimeChecked
}

// Neg computes unary -a under trapping int64 arithmetic.
func Neg(a Interval) (Interval, OpStatus) {
	if a.Bottom {
		return Bot(), StatusProved
	}
	raw := Interval{
		Lo: new(big.Int).Neg(a.Hi),
		Hi: new(big.Int).Neg(a.Lo),
	}
	return classifyInt64(raw)
}

// Add computes a + b under trapping int64 arithmetic.
func Add(a, b Interval) (Interval, OpStatus) {
	if a.Bottom || b.Bottom {
		return Bot(), StatusProved
	}
	raw := Interval{
		Lo: new(big.Int).Add(a.Lo, b.Lo),
		Hi: new(big.Int).Add(a.Hi, b.Hi),
	}
	return classifyInt64(raw)
}

// Sub computes a - b under trapping int64 arithmetic.
func Sub(a, b Interval) (Interval, OpStatus) {
	if a.Bottom || b.Bottom {
		return Bot(), StatusProved
	}
	raw := Interval{
		Lo: new(big.Int).Sub(a.Lo, b.Hi),
		Hi: new(big.Int).Sub(a.Hi, b.Lo),
	}
	return classifyInt64(raw)
}

// Mul computes a * b under trapping int64 arithmetic.
func Mul(a, b Interval) (Interval, OpStatus) {
	if a.Bottom || b.Bottom {
		return Bot(), StatusProved
	}
	p1 := new(big.Int).Mul(a.Lo, b.Lo)
	p2 := new(big.Int).Mul(a.Lo, b.Hi)
	p3 := new(big.Int).Mul(a.Hi, b.Lo)
	p4 := new(big.Int).Mul(a.Hi, b.Hi)
	raw := Interval{Lo: bigMin(p1, p2, p3, p4), Hi: bigMax(p1, p2, p3, p4)}
	return classifyInt64(raw)
}

func divNonZeroRaw(a, b Interval) Interval {
	q1 := new(big.Int).Quo(a.Lo, b.Lo)
	q2 := new(big.Int).Quo(a.Lo, b.Hi)
	q3 := new(big.Int).Quo(a.Hi, b.Lo)
	q4 := new(big.Int).Quo(a.Hi, b.Hi)
	return Interval{Lo: bigMin(q1, q2, q3, q4), Hi: bigMax(q1, q2, q3, q4)}
}

// Div computes Go truncated-toward-zero a / b under trapping int64 arithmetic
// (panicking on b == 0 or a == MinInt64 && b == -1).
func Div(a, b Interval) (Interval, OpStatus) {
	if a.Bottom || b.Bottom {
		return Bot(), StatusProved
	}
	if b.IsSingletonBig(zero) {
		return Bot(), StatusAlwaysDivZero
	}
	if !b.ContainsBig(zero) {
		return classifyInt64(divNonZeroRaw(a, b))
	}
	acc := Bot()
	if b.Lo.Cmp(negOne) <= 0 {
		negPart := Interval{Lo: cloneBig(b.Lo), Hi: cloneBig(negOne)}
		acc = Join(acc, divNonZeroRaw(a, negPart))
	}
	if b.Hi.Cmp(one) >= 0 {
		posPart := Interval{Lo: cloneBig(one), Hi: cloneBig(b.Hi)}
		acc = Join(acc, divNonZeroRaw(a, posPart))
	}
	return Meet(acc, TopInt64()), StatusRuntimeChecked
}

// Mod computes Go truncated remainder a % b under trapping int64 arithmetic
// (panicking on b == 0 or a == MinInt64 && b == -1).
func Mod(a, b Interval) (Interval, OpStatus) {
	if a.Bottom || b.Bottom {
		return Bot(), StatusProved
	}
	if b.IsSingletonBig(zero) {
		return Bot(), StatusAlwaysDivZero
	}
	if a.IsSingletonBig(minI64) && b.IsSingletonBig(negOne) {
		return Bot(), StatusAlwaysOverflow
	}
	hasZero := b.ContainsBig(zero)
	hasMinNegOne := a.ContainsBig(minI64) && b.ContainsBig(negOne)
	if a.Lo.Cmp(a.Hi) == 0 && b.Lo.Cmp(b.Hi) == 0 {
		r := new(big.Int).Rem(a.Lo, b.Lo)
		return Interval{Lo: r, Hi: cloneBig(r)}, StatusProved
	}
	absLo := new(big.Int).Abs(b.Lo)
	absHi := new(big.Int).Abs(b.Hi)
	maxAbs := bigMax(absLo, absHi)
	bound := new(big.Int).Sub(maxAbs, one) // >= 0 since b != [0, 0]
	negBound := new(big.Int).Neg(bound)

	var raw Interval
	switch {
	case a.Lo.Cmp(zero) >= 0:
		raw = Interval{Lo: cloneBig(zero), Hi: bigMin(a.Hi, bound)}
	case a.Hi.Cmp(zero) <= 0:
		raw = Interval{Lo: bigMax(a.Lo, negBound), Hi: cloneBig(zero)}
	default:
		raw = Interval{Lo: bigMax(a.Lo, negBound), Hi: bigMin(a.Hi, bound)}
	}
	clamped := Meet(raw, TopInt64())
	if hasZero || hasMinNegOne {
		return clamped, StatusRuntimeChecked
	}
	return clamped, StatusProved
}

func narrowTrue(op string, l, r Interval) (Interval, Interval) {
	if l.Bottom || r.Bottom {
		return Bot(), Bot()
	}
	switch op {
	case "==":
		m := Meet(l, r)
		return m, m.Clone()
	case "!=":
		nl, nr := l.Clone(), r.Clone()
		if r.Lo.Cmp(r.Hi) == 0 {
			if l.Lo.Cmp(r.Lo) == 0 {
				nl = BigRange(new(big.Int).Add(l.Lo, one), l.Hi)
			} else if l.Hi.Cmp(r.Hi) == 0 {
				nl = BigRange(l.Lo, new(big.Int).Sub(l.Hi, one))
			}
		}
		if l.Lo.Cmp(l.Hi) == 0 {
			if r.Lo.Cmp(l.Lo) == 0 {
				nr = BigRange(new(big.Int).Add(r.Lo, one), r.Hi)
			} else if r.Hi.Cmp(l.Hi) == 0 {
				nr = BigRange(r.Lo, new(big.Int).Sub(r.Hi, one))
			}
		}
		if nl.Bottom || nr.Bottom {
			return Bot(), Bot()
		}
		return nl, nr
	case "<":
		nl := BigRange(l.Lo, bigMin(l.Hi, new(big.Int).Sub(r.Hi, one)))
		nr := BigRange(bigMax(r.Lo, new(big.Int).Add(l.Lo, one)), r.Hi)
		if nl.Bottom || nr.Bottom {
			return Bot(), Bot()
		}
		return nl, nr
	case "<=":
		nl := BigRange(l.Lo, bigMin(l.Hi, r.Hi))
		nr := BigRange(bigMax(r.Lo, l.Lo), r.Hi)
		if nl.Bottom || nr.Bottom {
			return Bot(), Bot()
		}
		return nl, nr
	case ">":
		nr, nl := narrowTrue("<", r, l)
		return nl, nr
	case ">=":
		nr, nl := narrowTrue("<=", r, l)
		return nl, nr
	default:
		return l.Clone(), r.Clone()
	}
}

func negateOp(op string) string {
	switch op {
	case "==":
		return "!="
	case "!=":
		return "=="
	case "<":
		return ">="
	case "<=":
		return ">"
	case ">":
		return "<="
	case ">=":
		return "<"
	default:
		return ""
	}
}

// NarrowCompare refines operand intervals for the true and false branches of (l op r).
func NarrowCompare(op string, l, r Interval) (trueL, trueR, falseL, falseR Interval) {
	trueL, trueR = narrowTrue(op, l, r)
	if nop := negateOp(op); nop != "" {
		falseL, falseR = narrowTrue(nop, l, r)
	} else {
		falseL, falseR = l.Clone(), r.Clone()
	}
	return
}
