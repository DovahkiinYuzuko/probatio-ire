package prove

import (
	"probatio-ire/internal/ast"
	"probatio-ire/internal/types"
	"regexp"
	"regexp/syntax"
	"strings"
	"unicode"
	"unicode/utf8"
)

func mergePrefixSuffix(pref, suff string) string {
	pr := []rune(pref)
	sr := []rune(suff)
	maxOv := len(pr)
	if len(sr) < maxOv {
		maxOv = len(sr)
	}
	for ov := maxOv; ov > 0; ov-- {
		match := true
		for i := 0; i < ov; i++ {
			if pr[len(pr)-ov+i] != sr[i] {
				match = false
				break
			}
		}
		if match {
			return pref + string(sr[ov:])
		}
	}
	return pref + suff
}

func deterministicStringCandidates(constraints []ast.Constraint) []string {
	minLen := 0
	maxLen := -1
	longestPref := ""
	longestSuff := ""
	var contains []string
	var patterns []string
	for _, c := range constraints {
		switch c.Kind {
		case "nonempty":
			if minLen < 1 {
				minLen = 1
			}
		case "len":
			if !c.IsFloat {
				if int(c.MinInt) > minLen && c.MinInt <= 128 {
					minLen = int(c.MinInt)
				}
				if c.MaxInt >= 0 && c.MaxInt <= 128 && (maxLen < 0 || int(c.MaxInt) < maxLen) {
					maxLen = int(c.MaxInt)
				}
			}
		case "min_len":
			if !c.IsFloat && int(c.MinInt) > minLen && c.MinInt <= 128 {
				minLen = int(c.MinInt)
			}
		case "max_len":
			if !c.IsFloat && c.MaxInt >= 0 && c.MaxInt <= 128 && (maxLen < 0 || int(c.MaxInt) < maxLen) {
				maxLen = int(c.MaxInt)
			}
		case "prefix":
			if len(c.Arg) > len(longestPref) {
				longestPref = c.Arg
			}
		case "suffix":
			if len(c.Arg) > len(longestSuff) {
				longestSuff = c.Arg
			}
		case "contains":
			contains = append(contains, c.Arg)
		case "pattern", "matches":
			patterns = append(patterns, c.Arg)
		}
	}

	var out []string
	seen := make(map[string]bool)
	push := func(s string) {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	base := mergePrefixSuffix(longestPref, longestSuff)
	for _, sub := range contains {
		if !strings.Contains(base, sub) {
			base = longestPref + sub + longestSuff
			break
		}
	}
	buildPadded := func(target int, fill string) string {
		cur := utf8.RuneCountInString(base)
		if cur >= target {
			return base
		}
		pad := strings.Repeat(fill, target-cur)
		if longestSuff != "" && strings.HasSuffix(base, longestSuff) {
			return strings.TrimSuffix(base, longestSuff) + pad + longestSuff
		}
		return base + pad
	}
	if minLen == 0 && base == "" {
		push("")
	}
	push(buildPadded(minLen, "a"))
	if maxLen >= minLen && maxLen <= 64 {
		push(buildPadded(maxLen, "a"))
		if maxLen > minLen {
			push(buildPadded(minLen, "z"))
		}
	} else {
		push(buildPadded(minLen+1, "a"))
		if minLen > 0 {
			push(buildPadded(minLen, "z"))
		}
	}
	for _, pat := range patterns {
		for _, w := range synthesizeRegexSamples(pat, 4) {
			push(w)
			if longestPref != "" && !strings.HasPrefix(w, longestPref) {
				push(longestPref + w)
			}
			if longestSuff != "" && !strings.HasSuffix(w, longestSuff) {
				push(w + longestSuff)
			}
			if longestPref != "" && longestSuff != "" {
				push(longestPref + w + longestSuff)
			}
		}
	}
	return out
}

func validateStringForType(t *types.Type, s string) bool {
	if !utf8.ValidString(s) {
		return false
	}
	rl := int64(utf8.RuneCountInString(s))
	for i, c := range t.Constraints {
		switch c.Kind {
		case "nonempty":
			if rl == 0 {
				return false
			}
		case "len":
			if !c.IsFloat && (rl < c.MinInt || rl > c.MaxInt) {
				return false
			}
		case "min_len":
			if !c.IsFloat && rl < c.MinInt {
				return false
			}
		case "max_len":
			if !c.IsFloat && rl > c.MaxInt {
				return false
			}
		case "prefix":
			if !strings.HasPrefix(s, c.Arg) {
				return false
			}
		case "suffix":
			if !strings.HasSuffix(s, c.Arg) {
				return false
			}
		case "contains":
			if !strings.Contains(s, c.Arg) {
				return false
			}
		case "pattern", "matches":
			var re *regexp.Regexp
			if t.CompiledRE != nil {
				re = t.CompiledRE[i]
			}
			if re == nil {
				compiled, err := regexp.Compile(c.Arg)
				if err != nil {
					return false
				}
				re = compiled
			}
			if !re.MatchString(s) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func synthesizeRegexSamples(pat string, limit int) []string {
	re, err := syntax.Parse(pat, syntax.Perl)
	if err != nil {
		return nil
	}
	var gen func(r *syntax.Regexp, pickMax bool, depth int) (string, bool)
	gen = func(r *syntax.Regexp, pickMax bool, depth int) (string, bool) {
		if r == nil || depth > 32 {
			return "", false
		}
		switch r.Op {
		case syntax.OpNoMatch:
			return "", false
		case syntax.OpEmptyMatch, syntax.OpBeginLine, syntax.OpEndLine, syntax.OpBeginText, syntax.OpEndText, syntax.OpWordBoundary, syntax.OpNoWordBoundary:
			return "", true
		case syntax.OpLiteral:
			return string(r.Rune), true
		case syntax.OpCharClass:
			if len(r.Rune) < 2 {
				return "", false
			}
			if pickMax {
				for i := len(r.Rune) - 2; i >= 0; i -= 2 {
					if ch, ok := pickPrintableRune(r.Rune[i], r.Rune[i+1], true); ok {
						return string(ch), true
					}
				}
				return string(r.Rune[len(r.Rune)-1]), true
			}
			for i := 0; i+1 < len(r.Rune); i += 2 {
				if ch, ok := pickPrintableRune(r.Rune[i], r.Rune[i+1], false); ok {
					return string(ch), true
				}
			}
			return string(r.Rune[0]), true
		case syntax.OpAnyCharNotNL, syntax.OpAnyChar:
			if pickMax {
				return "z", true
			}
			return "a", true
		case syntax.OpCapture:
			if len(r.Sub) == 0 {
				return "", true
			}
			return gen(r.Sub[0], pickMax, depth+1)
		case syntax.OpConcat:
			var b strings.Builder
			for _, sub := range r.Sub {
				part, ok := gen(sub, pickMax, depth+1)
				if !ok {
					return "", false
				}
				b.WriteString(part)
			}
			return b.String(), true
		case syntax.OpAlternate:
			if len(r.Sub) == 0 {
				return "", false
			}
			if pickMax {
				for i := len(r.Sub) - 1; i >= 0; i-- {
					if s, ok := gen(r.Sub[i], true, depth+1); ok {
						return s, true
					}
				}
				return "", false
			}
			for _, sub := range r.Sub {
				if s, ok := gen(sub, false, depth+1); ok {
					return s, true
				}
			}
			return "", false
		case syntax.OpStar:
			if !pickMax {
				return "", true
			}
			unit, ok := gen(r.Sub[0], true, depth+1)
			if !ok {
				return "", true
			}
			return unit + unit, true
		case syntax.OpPlus:
			unit, ok := gen(r.Sub[0], pickMax, depth+1)
			if !ok {
				return "", false
			}
			if pickMax {
				return unit + unit, true
			}
			return unit, true
		case syntax.OpQuest:
			if !pickMax {
				return "", true
			}
			unit, ok := gen(r.Sub[0], true, depth+1)
			if !ok {
				return "", true
			}
			return unit, true
		case syntax.OpRepeat:
			count := r.Min
			if pickMax {
				if r.Max < 0 {
					count = r.Min + 1
				} else if r.Max > r.Min {
					count = r.Max
					if count > r.Min+8 {
						count = r.Min + 8
					}
				}
			}
			if count > 64 {
				count = 64
			}
			if count == 0 {
				return "", true
			}
			unit, ok := gen(r.Sub[0], pickMax, depth+1)
			if !ok {
				return "", false
			}
			return strings.Repeat(unit, count), true
		}
		return "", false
	}
	var out []string
	seen := make(map[string]bool)
	add := func(s string) {
		if len(out) < limit && !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	if s, ok := gen(re, false, 0); ok {
		add(s)
	}
	if s, ok := gen(re, true, 0); ok {
		add(s)
	}
	if re.Op == syntax.OpAlternate {
		for _, sub := range re.Sub {
			if len(out) >= limit {
				break
			}
			if s, ok := gen(sub, false, 0); ok {
				add(s)
			}
		}
	}
	return out
}

func pickPrintableRune(lo, hi rune, preferHigh bool) (rune, bool) {
	if hi < 0x21 || lo > 0x7E {
		if lo <= unicode.MaxRune {
			if preferHigh && hi >= 0x20 && (hi < 0xD800 || hi > 0xDFFF) && hi <= 0x2FFFF {
				return hi, true
			}
			if lo >= 0x20 && (lo < 0xD800 || lo > 0xDFFF) && lo <= 0x2FFFF {
				return lo, true
			}
		}
		return 0, false
	}
	if lo < 0x21 {
		lo = 0x21
	}
	if hi > 0x7E {
		hi = 0x7E
	}
	if preferHigh {
		return hi, true
	}
	return lo, true
}
