package types

import (
	"fmt"
	"math"
)

// IsStaticSubtype reports whether every valid inhabitant of src is statically
// guaranteed to satisfy dst's constraints under the same underlying base type,
// allowing a zero-cost explicit `dst.widen(src)` conversion without runtime re-parsing.
//
// Supported static inclusion rules:
//   - Identity: src and dst are the same named constrained type.
//   - Literal union subset: both src and dst are literal unions of the same base
//     type and every literal in src is present in dst.
//   - Integer interval inclusion: src (int range or int literal union) is contained
//     within dst's int range constraint intersection.
//   - Float64 interval inclusion: src's float64 range constraint intersection is
//     contained within dst's float64 range constraint intersection.
//
// Raw primitives, mismatched base types, narrowing/overlapping ranges, and
// general string constraints (regex/substring/length) are conservatively rejected.
func IsStaticSubtype(src, dst *Type) (bool, string) {
	if dst == nil || dst.Kind != KNamed {
		return false, "widen target must be a named constrained type"
	}
	if src == nil || src.Kind != KNamed {
		srcName := "<unknown>"
		if src != nil {
			srcName = src.String()
		}
		return false, fmt.Sprintf("cannot widen raw or unnamed type %s into %s; use %s.parse(...) instead", srcName, dst.Name, dst.Name)
	}
	if src.Base != dst.Base {
		return false, fmt.Sprintf("cannot widen %s (base %s) into %s (base %s): base types differ",
			src.Name, PrimitiveName(src.Base), dst.Name, PrimitiveName(dst.Base))
	}
	if src.Name == dst.Name {
		return true, ""
	}

	// Literal union -> Literal union (subset inclusion).
	if src.IsUnion && dst.IsUnion {
		if src.Base == KString {
			dstSet := make(map[string]bool, len(dst.Literals))
			for _, l := range dst.Literals {
				dstSet[l.Str] = true
			}
			for _, l := range src.Literals {
				if !dstSet[l.Str] {
					return false, fmt.Sprintf("%s literal %q is not allowed in %s", src.Name, l.Str, dst.Name)
				}
			}
			return true, ""
		}
		if src.Base == KInt {
			dstSet := make(map[int64]bool, len(dst.Literals))
			for _, l := range dst.Literals {
				dstSet[l.Int] = true
			}
			for _, l := range src.Literals {
				if !dstSet[l.Int] {
					return false, fmt.Sprintf("%s literal %d is not allowed in %s", src.Name, l.Int, dst.Name)
				}
			}
			return true, ""
		}
		return false, fmt.Sprintf("unsupported literal union base %s for widen", PrimitiveName(src.Base))
	}

	// Integer inclusion: (int range | int literal union) -> int range.
	if src.Base == KInt && !dst.IsUnion {
		srcMin, srcMax, ok := intDomainBounds(src)
		if !ok {
			return false, fmt.Sprintf("cannot statically prove %s is contained in %s", src.Name, dst.Name)
		}
		dstMin, dstMax, ok := intDomainBounds(dst)
		if !ok {
			return false, fmt.Sprintf("cannot statically prove %s is contained in %s (unsupported constraint on target)", src.Name, dst.Name)
		}
		if srcMin >= dstMin && srcMax <= dstMax {
			return true, ""
		}
		return false, fmt.Sprintf("%s range (%d..%d) is not contained in %s range (%d..%d)",
			src.Name, srcMin, srcMax, dst.Name, dstMin, dstMax)
	}

	// Float64 interval inclusion: float64 range -> float64 range.
	if src.Base == KFloat && !src.IsUnion && !dst.IsUnion {
		srcMin, srcMax, ok := floatRangeBounds(src)
		if !ok {
			return false, fmt.Sprintf("cannot statically prove %s is contained in %s", src.Name, dst.Name)
		}
		dstMin, dstMax, ok := floatRangeBounds(dst)
		if !ok {
			return false, fmt.Sprintf("cannot statically prove %s is contained in %s (unsupported constraint on target)", src.Name, dst.Name)
		}
		if srcMin >= dstMin && srcMax <= dstMax {
			return true, ""
		}
		return false, fmt.Sprintf("%s range (%g..%g) is not contained in %s range (%g..%g)",
			src.Name, srcMin, srcMax, dst.Name, dstMin, dstMax)
	}

	return false, fmt.Sprintf("cannot statically prove constraint inclusion from %s to %s; use %s.parse(...) instead",
		src.Name, dst.Name, dst.Name)
}

func intDomainBounds(t *Type) (int64, int64, bool) {
	if t == nil || t.Kind != KNamed || t.Base != KInt {
		return 0, 0, false
	}
	if t.IsUnion {
		if len(t.Literals) == 0 {
			return 0, 0, false
		}
		lo, hi := t.Literals[0].Int, t.Literals[0].Int
		for _, l := range t.Literals[1:] {
			if l.Int < lo {
				lo = l.Int
			}
			if l.Int > hi {
				hi = l.Int
			}
		}
		return lo, hi, true
	}
	lo, hi := int64(math.MinInt64), int64(math.MaxInt64)
	for _, c := range t.Constraints {
		if c.Kind != "range" || c.IsFloat {
			return 0, 0, false
		}
		if c.MinInt > lo {
			lo = c.MinInt
		}
		if c.MaxInt < hi {
			hi = c.MaxInt
		}
	}
	if lo > hi {
		return 0, 0, false
	}
	return lo, hi, true
}

func floatRangeBounds(t *Type) (float64, float64, bool) {
	if t == nil || t.Kind != KNamed || t.Base != KFloat || t.IsUnion {
		return 0, 0, false
	}
	lo, hi := -math.MaxFloat64, math.MaxFloat64
	for _, c := range t.Constraints {
		if c.Kind != "range" || !c.IsFloat {
			return 0, 0, false
		}
		if math.IsNaN(c.MinFlt) || math.IsNaN(c.MaxFlt) || math.IsInf(c.MinFlt, 0) || math.IsInf(c.MaxFlt, 0) {
			return 0, 0, false
		}
		if c.MinFlt > lo {
			lo = c.MinFlt
		}
		if c.MaxFlt < hi {
			hi = c.MaxFlt
		}
	}
	if lo > hi {
		return 0, 0, false
	}
	return lo, hi, true
}
