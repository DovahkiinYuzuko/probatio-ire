// Package interval implements exact arbitrary-precision (math/big.Int) interval
// arithmetic for Probatio Ire's trapping signed 64-bit integer semantics.
package interval

import (
	"fmt"
	"math"
	"math/big"
	"math/bits"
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
// Endpoints stored in an Interval are treated as immutable; callers must not
// mutate Lo or Hi in place.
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

func bigIntForInt64(v int64) *big.Int {
	switch v {
	case 0:
		return zero
	case 1:
		return one
	case -1:
		return negOne
	case math.MinInt64:
		return minI64
	case math.MaxInt64:
		return maxI64
	default:
		return big.NewInt(v)
	}
}

func newInterval(lo, hi *big.Int) Interval {
	if lo == nil || hi == nil || lo.Cmp(hi) > 0 {
		return Bot()
	}
	return Interval{Lo: lo, Hi: hi}
}

// Bot returns the empty (unreachable) interval.
func Bot() Interval { return Interval{Bottom: true} }

// TopInt64 returns [-2^63, 2^63 - 1].
func TopInt64() Interval {
	return Interval{Lo: minI64, Hi: maxI64}
}

// Const returns the singleton interval [v, v].
func Const(v int64) Interval {
	b := bigIntForInt64(v)
	return Interval{Lo: b, Hi: b}
}

// Range returns [lo, hi], or Bot if lo > hi.
func Range(lo, hi int64) Interval {
	if lo > hi {
		return Bot()
	}
	if lo == hi {
		return Const(lo)
	}
	if lo == math.MinInt64 && hi == math.MaxInt64 {
		return TopInt64()
	}
	return Interval{Lo: bigIntForInt64(lo), Hi: bigIntForInt64(hi)}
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
	if iv.Lo == other.Lo && iv.Hi == other.Hi {
		return true
	}
	if iv.Lo.IsInt64() && other.Lo.IsInt64() && iv.Hi.IsInt64() && other.Hi.IsInt64() {
		return iv.Lo.Int64() == other.Lo.Int64() && iv.Hi.Int64() == other.Hi.Int64()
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
	if iv.Bottom {
		return false
	}
	var loOK bool
	if iv.Lo.IsInt64() {
		loOK = iv.Lo.Int64() <= v
	} else {
		loOK = iv.Lo.Sign() < 0
	}
	if !loOK {
		return false
	}
	if iv.Hi.IsInt64() {
		return v <= iv.Hi.Int64()
	}
	return iv.Hi.Sign() > 0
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
	return iv.Lo.IsInt64() && iv.Hi.IsInt64()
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
			lo := t.Literals[0].Int
			hi := lo
			for _, l := range t.Literals[1:] {
				if l.Int < lo {
					lo = l.Int
				}
				if l.Int > hi {
					hi = l.Int
				}
			}
			return Range(lo, hi), true
		}
		lo := int64(math.MinInt64)
		hi := int64(math.MaxInt64)
		for _, c := range t.Constraints {
			if c.Kind == "range" && !c.IsFloat {
				if c.MinInt > c.MaxInt {
					return Bot(), true
				}
				if c.MinInt > lo {
					lo = c.MinInt
				}
				if c.MaxInt < hi {
					hi = c.MaxInt
				}
				if lo > hi {
					return Bot(), true
				}
			}
		}
		return Range(lo, hi), true
	}
	return Bot(), false
}

// SatisfiesType reports whether every integer in iv is guaranteed to inhabit the refined int type t.
func SatisfiesType(iv Interval, t *types.Type) bool {
	if t == nil || t.Kind != types.KNamed || t.Base != types.KInt || iv.Bottom || !iv.FitsInt64() {
		return false
	}
	lo := iv.Lo.Int64()
	hi := iv.Hi.Int64()
	if t.IsUnion {
		allowed := make(map[int64]bool, len(t.Literals))
		for _, l := range t.Literals {
			allowed[l.Int] = true
		}
		// (hi - lo + 1) > len(allowed) <=> uint64(hi) - uint64(lo) >= uint64(len(allowed))
		spanU := uint64(hi) - uint64(lo)
		if spanU >= uint64(len(allowed)) {
			return false
		}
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
	return m
}

func bigMax(xs ...*big.Int) *big.Int {
	m := xs[0]
	for _, x := range xs[1:] {
		if x.Cmp(m) > 0 {
			m = x
		}
	}
	return m
}

func cmpBig(a, b *big.Int) int {
	if a == b {
		return 0
	}
	if a.IsInt64() && b.IsInt64() {
		ai, bi := a.Int64(), b.Int64()
		if ai < bi {
			return -1
		}
		if ai > bi {
			return 1
		}
		return 0
	}
	return a.Cmp(b)
}

// Join returns the convex hull of a and b.
func Join(a, b Interval) Interval {
	if a.Bottom {
		return b
	}
	if b.Bottom {
		return a
	}
	lo := a.Lo
	if cmpBig(b.Lo, lo) < 0 {
		lo = b.Lo
	}
	hi := a.Hi
	if cmpBig(b.Hi, hi) > 0 {
		hi = b.Hi
	}
	return Interval{Lo: lo, Hi: hi}
}

// Meet returns the intersection of a and b.
func Meet(a, b Interval) Interval {
	if a.Bottom || b.Bottom {
		return Bot()
	}
	lo := a.Lo
	if cmpBig(b.Lo, lo) > 0 {
		lo = b.Lo
	}
	hi := a.Hi
	if cmpBig(b.Hi, hi) < 0 {
		hi = b.Hi
	}
	if cmpBig(lo, hi) > 0 {
		return Bot()
	}
	return Interval{Lo: lo, Hi: hi}
}

// Widen applies threshold widening bounded by [MinInt64, MaxInt64].
// thresholds must be sorted in ascending order.
func Widen(prev, next Interval, thresholds []*big.Int) Interval {
	if prev.Bottom {
		return next
	}
	if next.Bottom {
		return prev
	}
	lo := prev.Lo
	if cmpBig(next.Lo, prev.Lo) < 0 {
		chosen := minI64
		if len(thresholds) > 0 {
			idx := sort.Search(len(thresholds), func(i int) bool {
				return cmpBig(thresholds[i], next.Lo) > 0
			})
			if idx > 0 {
				chosen = thresholds[idx-1]
			}
		}
		lo = chosen
	}
	hi := prev.Hi
	if cmpBig(next.Hi, prev.Hi) > 0 {
		chosen := maxI64
		if len(thresholds) > 0 {
			idx := sort.Search(len(thresholds), func(i int) bool {
				return cmpBig(thresholds[i], next.Hi) >= 0
			})
			if idx < len(thresholds) {
				chosen = thresholds[idx]
			}
		}
		hi = chosen
	}
	if cmpBig(lo, hi) > 0 {
		return Bot()
	}
	if lo.IsInt64() && hi.IsInt64() {
		return Interval{Lo: lo, Hi: hi}
	}
	return Meet(Interval{Lo: lo, Hi: hi}, TopInt64())
}

// SortUniqueThresholds sorts and deduplicates threshold constants within int64.
func SortUniqueThresholds(raw []*big.Int) []*big.Int {
	if len(raw) == 0 {
		return nil
	}
	cp := make([]*big.Int, 0, len(raw))
	for _, x := range raw {
		if x != nil && x.IsInt64() {
			cp = append(cp, cloneBig(x))
		}
	}
	sort.Slice(cp, func(i, j int) bool { return cp[i].Int64() < cp[j].Int64() })
	out := cp[:0]
	for _, x := range cp {
		if len(out) == 0 || out[len(out)-1].Int64() != x.Int64() {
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
	if raw.Lo.IsInt64() && raw.Hi.IsInt64() {
		return raw, StatusProved
	}
	// Trapping semantics: execution only proceeds along values that fit in int64.
	return Meet(raw, TopInt64()), StatusRuntimeChecked
}

func addInt64(x, y int64) (sum int64, ov int) {
	sum = x + y
	if y > 0 && sum < x {
		return 0, 1
	}
	if y < 0 && sum > x {
		return 0, -1
	}
	return sum, 0
}

func subInt64(x, y int64) (diff int64, ov int) {
	diff = x - y
	if y > 0 && diff > x {
		return 0, -1
	}
	if y < 0 && diff < x {
		return 0, 1
	}
	return diff, 0
}

func classifyInt64Bounds(lo int64, loOv int, hi int64, hiOv int) (Interval, OpStatus) {
	if loOv == 0 && hiOv == 0 {
		return Range(lo, hi), StatusProved
	}
	if loOv > 0 || hiOv < 0 {
		return Bot(), StatusAlwaysOverflow
	}
	clampedLo := lo
	if loOv < 0 {
		clampedLo = math.MinInt64
	}
	clampedHi := hi
	if hiOv > 0 {
		clampedHi = math.MaxInt64
	}
	return Range(clampedLo, clampedHi), StatusRuntimeChecked
}

type int128 struct {
	hi int64
	lo uint64
}

var (
	minI64_128 = int128{hi: -1, lo: 1 << 63}
	maxI64_128 = int128{hi: 0, lo: (1 << 63) - 1}
)

func mulInt64To128(a, b int64) int128 {
	hiU, loU := bits.Mul64(uint64(a), uint64(b))
	hi := int64(hiU)
	if a < 0 {
		hi -= b
	}
	if b < 0 {
		hi -= a
	}
	return int128{hi: hi, lo: loU}
}

func lt128(a, b int128) bool {
	return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)
}

func absU64(v int64) uint64 {
	if v >= 0 {
		return uint64(v)
	}
	return ^uint64(v) + 1
}

// Neg computes unary -a under trapping int64 arithmetic.
func Neg(a Interval) (Interval, OpStatus) {
	if a.Bottom {
		return Bot(), StatusProved
	}
	if a.FitsInt64() {
		lo, hi := a.Lo.Int64(), a.Hi.Int64()
		if lo > math.MinInt64 {
			return Range(-hi, -lo), StatusProved
		}
		if hi == math.MinInt64 {
			return Bot(), StatusAlwaysOverflow
		}
		// lo == MinInt64 && hi > MinInt64 => raw = [-hi, +2^63], clamped = [-hi, MaxInt64]
		return Range(-hi, math.MaxInt64), StatusRuntimeChecked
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
	if a.FitsInt64() && b.FitsInt64() {
		lo, loOv := addInt64(a.Lo.Int64(), b.Lo.Int64())
		hi, hiOv := addInt64(a.Hi.Int64(), b.Hi.Int64())
		return classifyInt64Bounds(lo, loOv, hi, hiOv)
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
	if a.FitsInt64() && b.FitsInt64() {
		lo, loOv := subInt64(a.Lo.Int64(), b.Hi.Int64())
		hi, hiOv := subInt64(a.Hi.Int64(), b.Lo.Int64())
		return classifyInt64Bounds(lo, loOv, hi, hiOv)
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
	if a.FitsInt64() && b.FitsInt64() {
		aLo, aHi := a.Lo.Int64(), a.Hi.Int64()
		bLo, bHi := b.Lo.Int64(), b.Hi.Int64()
		p1 := mulInt64To128(aLo, bLo)
		p2 := mulInt64To128(aLo, bHi)
		p3 := mulInt64To128(aHi, bLo)
		p4 := mulInt64To128(aHi, bHi)
		minP, maxP := p1, p1
		for _, p := range [3]int128{p2, p3, p4} {
			if lt128(p, minP) {
				minP = p
			}
			if lt128(maxP, p) {
				maxP = p
			}
		}
		if lt128(maxP, minI64_128) || lt128(maxI64_128, minP) {
			return Bot(), StatusAlwaysOverflow
		}
		loInRange := !lt128(minP, minI64_128)
		hiInRange := !lt128(maxI64_128, maxP)
		if loInRange && hiInRange {
			return Range(int64(minP.lo), int64(maxP.lo)), StatusProved
		}
		clampedLo := int64(math.MinInt64)
		if loInRange {
			clampedLo = int64(minP.lo)
		}
		clampedHi := int64(math.MaxInt64)
		if hiInRange {
			clampedHi = int64(maxP.lo)
		}
		return Range(clampedLo, clampedHi), StatusRuntimeChecked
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

func divNonZeroInt64(aLo, aHi, bLo, bHi int64) (int64, int64) {
	q1 := aLo / bLo
	q2 := aLo / bHi
	q3 := aHi / bLo
	q4 := aHi / bHi
	lo, hi := q1, q1
	for _, q := range [3]int64{q2, q3, q4} {
		if q < lo {
			lo = q
		}
		if q > hi {
			hi = q
		}
	}
	return lo, hi
}

// Div computes Go truncated-toward-zero a / b under trapping int64 arithmetic
// (panicking on b == 0 or a == MinInt64 && b == -1).
func Div(a, b Interval) (Interval, OpStatus) {
	if a.Bottom || b.Bottom {
		return Bot(), StatusProved
	}
	if a.FitsInt64() && b.FitsInt64() {
		aLo, aHi := a.Lo.Int64(), a.Hi.Int64()
		bLo, bHi := b.Lo.Int64(), b.Hi.Int64()
		if bLo == 0 && bHi == 0 {
			return Bot(), StatusAlwaysDivZero
		}
		// (MinInt64, -1) is the sole int64 division pair that overflows int64;
		// delegate that rare corner to the exact big.Int path.
		if !(aLo == math.MinInt64 && bLo <= -1 && -1 <= bHi) {
			if !(bLo <= 0 && 0 <= bHi) {
				lo, hi := divNonZeroInt64(aLo, aHi, bLo, bHi)
				return Range(lo, hi), StatusProved
			}
			hasAcc := false
			var lo, hi int64
			if bLo <= -1 {
				lo, hi = divNonZeroInt64(aLo, aHi, bLo, -1)
				hasAcc = true
			}
			if bHi >= 1 {
				pLo, pHi := divNonZeroInt64(aLo, aHi, 1, bHi)
				if !hasAcc {
					lo, hi = pLo, pHi
				} else {
					if pLo < lo {
						lo = pLo
					}
					if pHi > hi {
						hi = pHi
					}
				}
			}
			return Range(lo, hi), StatusRuntimeChecked
		}
	}
	if b.IsSingletonBig(zero) {
		return Bot(), StatusAlwaysDivZero
	}
	if !b.ContainsBig(zero) {
		return classifyInt64(divNonZeroRaw(a, b))
	}
	acc := Bot()
	if b.Lo.Cmp(negOne) <= 0 {
		negPart := Interval{Lo: b.Lo, Hi: negOne}
		acc = Join(acc, divNonZeroRaw(a, negPart))
	}
	if b.Hi.Cmp(one) >= 0 {
		posPart := Interval{Lo: one, Hi: b.Hi}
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
	if a.FitsInt64() && b.FitsInt64() {
		aLo, aHi := a.Lo.Int64(), a.Hi.Int64()
		bLo, bHi := b.Lo.Int64(), b.Hi.Int64()
		if bLo == 0 && bHi == 0 {
			return Bot(), StatusAlwaysDivZero
		}
		if aLo == math.MinInt64 && aHi == math.MinInt64 && bLo == -1 && bHi == -1 {
			return Bot(), StatusAlwaysOverflow
		}
		if aLo == aHi && bLo == bHi {
			return Const(aLo % bLo), StatusProved
		}
		hasZero := bLo <= 0 && 0 <= bHi
		hasMinNegOne := aLo == math.MinInt64 && bLo <= -1 && -1 <= bHi
		maxAbs := absU64(bLo)
		if h := absU64(bHi); h > maxAbs {
			maxAbs = h
		}
		bound := int64(maxAbs - 1) // in [0, MaxInt64] since maxAbs in [1, 2^63]
		negBound := -bound         // in [MinInt64+1, 0]

		var lo, hi int64
		switch {
		case aLo >= 0:
			lo = 0
			hi = aHi
			if bound < hi {
				hi = bound
			}
		case aHi <= 0:
			lo = aLo
			if negBound > lo {
				lo = negBound
			}
			hi = 0
		default:
			lo = aLo
			if negBound > lo {
				lo = negBound
			}
			hi = aHi
			if bound < hi {
				hi = bound
			}
		}
		if hasZero || hasMinNegOne {
			return Range(lo, hi), StatusRuntimeChecked
		}
		return Range(lo, hi), StatusProved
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
		return Interval{Lo: r, Hi: r}, StatusProved
	}
	absLo := new(big.Int).Abs(b.Lo)
	absHi := new(big.Int).Abs(b.Hi)
	maxAbs := bigMax(absLo, absHi)
	bound := new(big.Int).Sub(maxAbs, one) // >= 0 since b != [0, 0]
	negBound := new(big.Int).Neg(bound)

	var raw Interval
	switch {
	case a.Lo.Cmp(zero) >= 0:
		raw = Interval{Lo: zero, Hi: bigMin(a.Hi, bound)}
	case a.Hi.Cmp(zero) <= 0:
		raw = Interval{Lo: bigMax(a.Lo, negBound), Hi: zero}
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
	if l.FitsInt64() && r.FitsInt64() {
		lLo, lHi := l.Lo.Int64(), l.Hi.Int64()
		rLo, rHi := r.Lo.Int64(), r.Hi.Int64()
		switch op {
		case "==":
			lo := lLo
			if rLo > lo {
				lo = rLo
			}
			hi := lHi
			if rHi < hi {
				hi = rHi
			}
			if lo > hi {
				return Bot(), Bot()
			}
			m := Range(lo, hi)
			return m, m
		case "!=":
			nl, nr := l, r
			if rLo == rHi {
				if lLo == rLo {
					if lLo == math.MaxInt64 {
						nl = Bot()
					} else {
						nl = Range(lLo+1, lHi)
					}
				} else if lHi == rHi {
					if lHi == math.MinInt64 {
						nl = Bot()
					} else {
						nl = Range(lLo, lHi-1)
					}
				}
			}
			if lLo == lHi {
				if rLo == lLo {
					if rLo == math.MaxInt64 {
						nr = Bot()
					} else {
						nr = Range(rLo+1, rHi)
					}
				} else if rHi == lHi {
					if rHi == math.MinInt64 {
						nr = Bot()
					} else {
						nr = Range(rLo, rHi-1)
					}
				}
			}
			if nl.Bottom || nr.Bottom {
				return Bot(), Bot()
			}
			return nl, nr
		case "<":
			if rHi == math.MinInt64 || lLo == math.MaxInt64 {
				return Bot(), Bot()
			}
			nlHi := lHi
			if rHi-1 < nlHi {
				nlHi = rHi - 1
			}
			nrLo := rLo
			if lLo+1 > nrLo {
				nrLo = lLo + 1
			}
			if lLo > nlHi || nrLo > rHi {
				return Bot(), Bot()
			}
			return Range(lLo, nlHi), Range(nrLo, rHi)
		case "<=":
			nlHi := lHi
			if rHi < nlHi {
				nlHi = rHi
			}
			nrLo := rLo
			if lLo > nrLo {
				nrLo = lLo
			}
			if lLo > nlHi || nrLo > rHi {
				return Bot(), Bot()
			}
			return Range(lLo, nlHi), Range(nrLo, rHi)
		case ">":
			nr, nl := narrowTrue("<", r, l)
			return nl, nr
		case ">=":
			nr, nl := narrowTrue("<=", r, l)
			return nl, nr
		default:
			return l, r
		}
	}
	switch op {
	case "==":
		m := Meet(l, r)
		return m, m
	case "!=":
		nl, nr := l, r
		if r.Lo.Cmp(r.Hi) == 0 {
			if l.Lo.Cmp(r.Lo) == 0 {
				nl = newInterval(new(big.Int).Add(l.Lo, one), l.Hi)
			} else if l.Hi.Cmp(r.Hi) == 0 {
				nl = newInterval(l.Lo, new(big.Int).Sub(l.Hi, one))
			}
		}
		if l.Lo.Cmp(l.Hi) == 0 {
			if r.Lo.Cmp(l.Lo) == 0 {
				nr = newInterval(new(big.Int).Add(r.Lo, one), r.Hi)
			} else if r.Hi.Cmp(l.Hi) == 0 {
				nr = newInterval(r.Lo, new(big.Int).Sub(r.Hi, one))
			}
		}
		if nl.Bottom || nr.Bottom {
			return Bot(), Bot()
		}
		return nl, nr
	case "<":
		nl := newInterval(l.Lo, bigMin(l.Hi, new(big.Int).Sub(r.Hi, one)))
		nr := newInterval(bigMax(r.Lo, new(big.Int).Add(l.Lo, one)), r.Hi)
		if nl.Bottom || nr.Bottom {
			return Bot(), Bot()
		}
		return nl, nr
	case "<=":
		nl := newInterval(l.Lo, bigMin(l.Hi, r.Hi))
		nr := newInterval(bigMax(r.Lo, l.Lo), r.Hi)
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
		return l, r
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
		falseL, falseR = l, r
	}
	return
}
