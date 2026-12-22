package prove

import (
	"context"
	"fmt"
	"math"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/types"
	"regexp/syntax"
	"strconv"
	"strings"
	"unicode/utf8"
)

func formatAuditConstraint(c ast.Constraint) string {
	switch c.Kind {
	case "nonempty":
		return "nonempty"
	case "len":
		return fmt.Sprintf("len(%d, %d)", c.MinInt, c.MaxInt)
	case "min_len":
		return fmt.Sprintf("min_len(%d)", c.MinInt)
	case "max_len":
		return fmt.Sprintf("max_len(%d)", c.MaxInt)
	case "range":
		if c.IsFloat {
			return fmt.Sprintf("range(%s, %s)", strconv.FormatFloat(c.MinFlt, 'g', -1, 64), strconv.FormatFloat(c.MaxFlt, 'g', -1, 64))
		}
		return fmt.Sprintf("range(%d, %d)", c.MinInt, c.MaxInt)
	default:
		if c.Arg != "" {
			return fmt.Sprintf("%s(%s)", c.Kind, strconv.Quote(c.Arg))
		}
		return c.Kind
	}
}

func baseKindLabel(k types.Kind) string {
	switch k {
	case types.KInt:
		return "int"
	case types.KFloat:
		return "float"
	case types.KBool:
		return "bool"
	case types.KString:
		return "string"
	default:
		return fmt.Sprintf("%v", k)
	}
}

func auditNamedType(ctx context.Context, name string, t *types.Type, solverBin string, maxB int) (TypeBoundaryPreview, string) {
	prev := TypeBoundaryPreview{
		TypeName:  name,
		Base:      baseKindLabel(t.Base),
		Inhabited: "UNKNOWN",
		Samples:   []string{},
	}
	for _, c := range t.Constraints {
		prev.Constraints = append(prev.Constraints, formatAuditConstraint(c))
	}
	seen := make(map[string]bool)
	addSample := func(s string) {
		if len(prev.Samples) >= maxB || seen[s] {
			return
		}
		seen[s] = true
		prev.Samples = append(prev.Samples, s)
	}

	if t.IsUnion {
		prev.Constraints = []string{fmt.Sprintf("union(%d)", len(t.Literals))}
		if len(t.Literals) == 0 {
			prev.Inhabited = "NO"
			prev.Detail = "empty literal union"
			return prev, prev.Detail
		}
		prev.Inhabited = "YES"
		idxs := []int{0}
		if len(t.Literals) > 1 {
			idxs = append(idxs, len(t.Literals)-1)
		}
		for i := 1; i < len(t.Literals)-1 && len(idxs) < maxB; i++ {
			idxs = append(idxs, i)
		}
		for _, idx := range idxs {
			addSample(ast.FormatExpr(&ast.LitExpr{Lit: t.Literals[idx]}))
		}
		return prev, ""
	}

	switch t.Base {
	case types.KBool:
		if len(t.Constraints) > 0 {
			prev.Inhabited = "UNKNOWN"
			prev.Detail = fmt.Sprintf("unsupported bool constraint %q", t.Constraints[0].Kind)
			return prev, ""
		}
		prev.Inhabited = "YES"
		addSample("false")
		addSample("true")
		return prev, ""

	case types.KInt:
		lo := int64(math.MinInt64)
		hi := int64(math.MaxInt64)
		unsupReason := ""
		for _, c := range t.Constraints {
			if c.Kind == "range" && !c.IsFloat {
				if c.MinInt > lo {
					lo = c.MinInt
				}
				if c.MaxInt < hi {
					hi = c.MaxInt
				}
			} else if unsupReason == "" {
				if c.Kind == "range" && c.IsFloat {
					unsupReason = "unsupported floating-point range constraint on int type"
				} else {
					unsupReason = fmt.Sprintf("unsupported integer constraint %q", c.Kind)
				}
			}
		}
		if lo > hi {
			prev.Inhabited = "NO"
			prev.Detail = fmt.Sprintf("conflicting integer range (min %d > max %d)", lo, hi)
			return prev, prev.Detail
		}
		if unsupReason != "" {
			prev.Inhabited = "UNKNOWN"
			prev.Detail = unsupReason
			return prev, ""
		}
		prev.Inhabited = "YES"
		cands := []int64{lo, hi}
		if lo < hi {
			cands = append(cands, lo+1)
			cands = append(cands, hi-1)
		}
		for _, mid := range []int64{0, 1, -1} {
			if mid >= lo && mid <= hi {
				cands = append(cands, mid)
			}
		}
		for _, v := range cands {
			addSample(strconv.FormatInt(v, 10))
		}
		return prev, ""

	case types.KFloat:
		hasLo, hasHi := false, false
		var lo, hi float64
		unsupReason := ""
		for _, c := range t.Constraints {
			if c.Kind == "range" {
				cLo, cHi := c.MinFlt, c.MaxFlt
				if !c.IsFloat {
					cLo, cHi = float64(c.MinInt), float64(c.MaxInt)
				}
				if math.IsNaN(cLo) || math.IsNaN(cHi) {
					prev.Inhabited = "NO"
					prev.Detail = "float range contains NaN bound"
					return prev, prev.Detail
				}
				if !hasLo || cLo > lo {
					lo = cLo
					hasLo = true
				}
				if !hasHi || cHi < hi {
					hi = cHi
					hasHi = true
				}
			} else if unsupReason == "" {
				unsupReason = fmt.Sprintf("unsupported float constraint %q", c.Kind)
			}
		}
		if hasLo && hasHi && lo > hi {
			prev.Inhabited = "NO"
			prev.Detail = fmt.Sprintf("conflicting float range (min %g > max %g)", lo, hi)
			return prev, prev.Detail
		}
		if unsupReason != "" {
			prev.Inhabited = "UNKNOWN"
			prev.Detail = unsupReason
			return prev, ""
		}
		prev.Inhabited = "YES"
		if hasLo {
			addSample(strconv.FormatFloat(lo, 'g', -1, 64))
		}
		if hasHi {
			addSample(strconv.FormatFloat(hi, 'g', -1, 64))
		}
		if hasLo && hasHi && !math.IsInf(lo, 0) && !math.IsInf(hi, 0) {
			mid := lo + (hi-lo)/2
			if !math.IsInf(mid, 0) && !math.IsNaN(mid) {
				addSample(strconv.FormatFloat(mid, 'g', -1, 64))
			}
		} else if !hasLo && !hasHi {
			addSample("0")
			addSample("1")
			addSample("-1")
		} else if hasLo {
			addSample(strconv.FormatFloat(lo+1, 'g', -1, 64))
		} else {
			addSample(strconv.FormatFloat(hi-1, 'g', -1, 64))
		}
		return prev, ""

	case types.KString:
		if reason := staticStringContradiction(t.Constraints); reason != "" {
			prev.Inhabited = "NO"
			prev.Detail = reason
			return prev, reason
		}
		for _, cand := range deterministicStringCandidates(t.Constraints) {
			if len(prev.Samples) >= maxB {
				break
			}
			if validateStringForType(t, cand) {
				addSample(strconv.Quote(cand))
			}
		}
		if solverBin != "" && len(prev.Samples) < maxB {
			need := maxB - len(prev.Samples)
			if need > 2 {
				need = 2
			}
			status, models, detail := smt.SampleTypeModels(ctx, solverBin, t, need)
			switch status {
			case "UNSAT":
				prev.Inhabited = "NO"
				prev.Samples = []string{}
				prev.Detail = "SMT solver proved string constraints unsatisfiable"
				if detail != "" {
					prev.Detail += " (" + detail + ")"
				}
				return prev, prev.Detail
			case "SAT":
				for _, m := range models {
					if raw, err := strconv.Unquote(m); err == nil && validateStringForType(t, raw) {
						addSample(strconv.Quote(raw))
					}
				}
				if len(prev.Samples) == 0 {
					prev.Detail = "solver reported SAT but no witness validated against string constraints"
				}
			default:
				if detail != "" && len(prev.Samples) == 0 {
					prev.Detail = detail
				}
			}
		}
		if len(prev.Samples) > 0 {
			prev.Inhabited = "YES"
		}
		return prev, ""
	}
	return prev, ""
}

func staticStringContradiction(constraints []ast.Constraint) string {
	minLen := int64(0)
	maxLen := int64(math.MaxInt64)
	var prefixes, suffixes, contains []string
	for _, c := range constraints {
		switch c.Kind {
		case "nonempty":
			if minLen < 1 {
				minLen = 1
			}
		case "len":
			if !c.IsFloat {
				if c.MinInt > minLen {
					minLen = c.MinInt
				}
				if c.MaxInt < maxLen {
					maxLen = c.MaxInt
				}
			}
		case "min_len":
			if !c.IsFloat && c.MinInt > minLen {
				minLen = c.MinInt
			}
		case "max_len":
			if !c.IsFloat && c.MaxInt < maxLen {
				maxLen = c.MaxInt
			}
		case "prefix":
			prefixes = append(prefixes, c.Arg)
			if rl := int64(utf8.RuneCountInString(c.Arg)); rl > minLen {
				minLen = rl
			}
		case "suffix":
			suffixes = append(suffixes, c.Arg)
			if rl := int64(utf8.RuneCountInString(c.Arg)); rl > minLen {
				minLen = rl
			}
		case "contains":
			contains = append(contains, c.Arg)
			if rl := int64(utf8.RuneCountInString(c.Arg)); rl > minLen {
				minLen = rl
			}
		case "pattern", "matches":
			if re, err := syntax.Parse(c.Arg, syntax.Perl); err == nil && re.Simplify().Op == syntax.OpNoMatch {
				return fmt.Sprintf("regex pattern %q never matches any string", c.Arg)
			}
		}
	}
	if maxLen < 0 {
		return fmt.Sprintf("negative maximum string length (%d)", maxLen)
	}
	if minLen > maxLen {
		return fmt.Sprintf("conflicting string length bounds (min %d > max %d)", minLen, maxLen)
	}
	longestPref := ""
	for _, p := range prefixes {
		if len(p) > len(longestPref) {
			if !strings.HasPrefix(p, longestPref) {
				return fmt.Sprintf("conflicting prefixes %q and %q", longestPref, p)
			}
			longestPref = p
		} else if !strings.HasPrefix(longestPref, p) {
			return fmt.Sprintf("conflicting prefixes %q and %q", longestPref, p)
		}
	}
	longestSuff := ""
	for _, s := range suffixes {
		if len(s) > len(longestSuff) {
			if !strings.HasSuffix(s, longestSuff) {
				return fmt.Sprintf("conflicting suffixes %q and %q", longestSuff, s)
			}
			longestSuff = s
		} else if !strings.HasSuffix(longestSuff, s) {
			return fmt.Sprintf("conflicting suffixes %q and %q", longestSuff, s)
		}
	}
	if longestPref != "" && longestSuff != "" {
		merged := mergePrefixSuffix(longestPref, longestSuff)
		if int64(utf8.RuneCountInString(merged)) > maxLen {
			return fmt.Sprintf("prefix %q and suffix %q require length >= %d, exceeding max_len %d", longestPref, longestSuff, utf8.RuneCountInString(merged), maxLen)
		}
	}
	if minLen == maxLen && longestPref != "" && longestSuff != "" {
		// When both prefix and suffix span the exact fixed length, they must agree at overlapping indices.
		pr := []rune(longestPref)
		sr := []rune(longestSuff)
		exact := int(minLen)
		for i := 0; i < len(pr); i++ {
			j := i - (exact - len(sr))
			if j >= 0 && j < len(sr) && pr[i] != sr[j] {
				return fmt.Sprintf("prefix %q and suffix %q conflict at fixed length %d", longestPref, longestSuff, exact)
			}
		}
	}
	for _, sub := range contains {
		if int64(utf8.RuneCountInString(sub)) > maxLen {
			return fmt.Sprintf("required substring %q exceeds max_len %d", sub, maxLen)
		}
	}
	return ""
}
