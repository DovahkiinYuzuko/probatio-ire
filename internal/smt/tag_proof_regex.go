package smt

import (
	"fmt"
	"math"
	"regexp/syntax"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/types"
)

const (
	maxSMTRune         = 0x2FFFF
	maxRegexRepeat     = 1000
	maxCharClassRanges = 32
)

func smtIntLit(v int64) string {
	if v < 0 {
		if v == math.MinInt64 {
			return "(- 9223372036854775808)"
		}
		return fmt.Sprintf("(- %d)", -v)
	}
	return strconv.FormatInt(v, 10)
}

func isSurrogateRune(r rune) bool {
	return r >= 0xD800 && r <= 0xDFFF
}

func runeStrictlyBelowMaxSMT(r rune) bool {
	return r >= 0 && r < maxSMTRune && !isSurrogateRune(r)
}

func stringStrictlyBelowMaxSMT(s string) bool {
	if !utf8.ValidString(s) {
		return false
	}
	for _, r := range s {
		if !runeStrictlyBelowMaxSMT(r) {
			return false
		}
	}
	return true
}

func typeProvesBoundedBelowMaxSMT(t *types.Type) bool {
	if t == nil || t.Kind != types.KNamed || t.Base != types.KString {
		return false
	}
	if t.IsUnion {
		for _, l := range t.Literals {
			if !stringStrictlyBelowMaxSMT(l.Str) {
				return false
			}
		}
		return true
	}
	return constraintsProveBoundedBelowMaxSMT(t.Constraints)
}

func constraintsProveBoundedBelowMaxSMT(constraints []ast.Constraint) bool {
	for _, c := range constraints {
		switch c.Kind {
		case "len", "max_len":
			if !c.IsFloat && c.MaxInt <= 0 {
				return true
			}
		case "pattern", "matches":
			if regexProvesBoundedBelowMaxSMT(c.Arg) {
				return true
			}
		}
	}
	return false
}

func regexProvesBoundedBelowMaxSMT(pat string) bool {
	if scanUnsupportedRegexSyntax(pat) != "" {
		return false
	}
	parsed, err := syntax.Parse(pat, syntax.Perl)
	if err != nil {
		return false
	}
	if _, reason := translateAnchoredRegex(parsed, false); reason != "" {
		return false
	}
	return anchoredRegexStrictlyBelowMaxSMT(parsed)
}

func anchoredRegexStrictlyBelowMaxSMT(re *syntax.Regexp) bool {
	re = unwrapCapture(re)
	if re == nil {
		return false
	}
	if re.Op == syntax.OpNoMatch {
		return true
	}
	if re.Op == syntax.OpAlternate {
		for _, sub := range re.Sub {
			if !anchoredRegexStrictlyBelowMaxSMT(sub) {
				return false
			}
		}
		return true
	}
	var seq []*syntax.Regexp
	flattenConcat(re, &seq)
	anchoredStart := false
	for len(seq) > 0 && seq[0].Op == syntax.OpBeginText {
		anchoredStart = true
		seq = seq[1:]
	}
	anchoredEnd := false
	for len(seq) > 0 && seq[len(seq)-1].Op == syntax.OpEndText {
		anchoredEnd = true
		seq = seq[:len(seq)-1]
	}
	if !anchoredStart || !anchoredEnd {
		return false
	}
	for _, item := range seq {
		if !regexCoreStrictlyBelowMaxSMT(item) {
			return false
		}
	}
	return true
}

func regexCoreStrictlyBelowMaxSMT(re *syntax.Regexp) bool {
	re = unwrapCapture(re)
	if re == nil {
		return true
	}
	switch re.Op {
	case syntax.OpNoMatch, syntax.OpEmptyMatch:
		return true
	case syntax.OpLiteral:
		if re.Flags&syntax.FoldCase != 0 {
			for _, r := range re.Rune {
				count := 1
				if !runeStrictlyBelowMaxSMT(r) {
					return false
				}
				for next := unicode.SimpleFold(r); next != r; next = unicode.SimpleFold(next) {
					count++
					if count > 4 || !runeStrictlyBelowMaxSMT(next) {
						return false
					}
				}
			}
			return true
		}
		for _, r := range re.Rune {
			if !runeStrictlyBelowMaxSMT(r) {
				return false
			}
		}
		return true
	case syntax.OpCharClass:
		if len(re.Rune) == 0 {
			return true
		}
		if re.Rune[len(re.Rune)-1] == unicode.MaxRune {
			return false
		}
		for i := 0; i+1 < len(re.Rune); i += 2 {
			lo, hi := re.Rune[i], re.Rune[i+1]
			if lo < 0 || hi < lo || hi >= maxSMTRune {
				return false
			}
			if lo <= 0xDFFF && hi >= 0xD800 {
				return false
			}
		}
		return true
	case syntax.OpAnyChar, syntax.OpAnyCharNotNL:
		return false
	case syntax.OpConcat, syntax.OpAlternate:
		for _, sub := range re.Sub {
			if !regexCoreStrictlyBelowMaxSMT(sub) {
				return false
			}
		}
		return true
	case syntax.OpStar, syntax.OpPlus, syntax.OpQuest:
		return len(re.Sub) == 1 && regexCoreStrictlyBelowMaxSMT(re.Sub[0])
	case syntax.OpRepeat:
		if re.Min == 0 && re.Max == 0 {
			return true
		}
		return len(re.Sub) == 1 && regexCoreStrictlyBelowMaxSMT(re.Sub[0])
	default:
		return false
	}
}

func smtRunesLiteral(rs []rune) (string, bool) {
	var b strings.Builder
	b.WriteByte('"')
	for _, r := range rs {
		if r < 0 || r > maxSMTRune || isSurrogateRune(r) {
			return "", false
		}
		switch {
		case r == '"':
			b.WriteString(`""`)
		case r == '\\':
			b.WriteString(`\u{5c}`)
		case r >= 0x20 && r <= 0x7E:
			b.WriteRune(r)
		default:
			fmt.Fprintf(&b, `\u{%x}`, r)
		}
	}
	b.WriteByte('"')
	return b.String(), true
}

func smtStringLiteral(s string) (string, bool) {
	if !utf8.ValidString(s) {
		return "", false
	}
	return smtRunesLiteral([]rune(s))
}

// encodeStringConstraints lowers refined string constraints to SMT-LIB2 String/RegLan.
// When inGoal is true, any unsupported constraint aborts encoding (returning "", reasons)
// so a target proof obligation can never be unsoundly weakened to true.
// When inGoal is false (assumption polarity), unsupported constraints are omitted as a
// sound over-approximation and recorded in reasons so spurious counterexamples are suppressed.
func encodeStringConstraints(sym string, constraints []ast.Constraint, inGoal bool) (string, []string) {
	boundedBelowMax := !inGoal && constraintsProveBoundedBelowMaxSMT(constraints)
	var parts []string
	var unsup []string
	for _, c := range constraints {
		switch c.Kind {
		case "nonempty":
			parts = append(parts, fmt.Sprintf("(> (str.len %s) 0)", sym))
		case "len":
			if c.IsFloat {
				unsup = append(unsup, "unsupported floating-point string length constraint")
				continue
			}
			if c.MinInt == c.MaxInt {
				parts = append(parts, fmt.Sprintf("(= (str.len %s) %s)", sym, smtIntLit(c.MinInt)))
			} else {
				parts = append(parts, fmt.Sprintf("(and (>= (str.len %s) %s) (<= (str.len %s) %s))",
					sym, smtIntLit(c.MinInt), sym, smtIntLit(c.MaxInt)))
			}
		case "min_len":
			if c.IsFloat {
				unsup = append(unsup, "unsupported floating-point min_len constraint")
				continue
			}
			parts = append(parts, fmt.Sprintf("(>= (str.len %s) %s)", sym, smtIntLit(c.MinInt)))
		case "max_len":
			if c.IsFloat {
				unsup = append(unsup, "unsupported floating-point max_len constraint")
				continue
			}
			parts = append(parts, fmt.Sprintf("(<= (str.len %s) %s)", sym, smtIntLit(c.MaxInt)))
		case "prefix":
			lit, ok := smtStringLiteral(c.Arg)
			if !ok {
				unsup = append(unsup, "prefix literal contains code point outside SMT-LIB2 range")
				continue
			}
			parts = append(parts, fmt.Sprintf("(str.prefixof %s %s)", lit, sym))
		case "suffix":
			lit, ok := smtStringLiteral(c.Arg)
			if !ok {
				unsup = append(unsup, "suffix literal contains code point outside SMT-LIB2 range")
				continue
			}
			parts = append(parts, fmt.Sprintf("(str.suffixof %s %s)", lit, sym))
		case "contains":
			lit, ok := smtStringLiteral(c.Arg)
			if !ok {
				unsup = append(unsup, "contains literal contains code point outside SMT-LIB2 range")
				continue
			}
			parts = append(parts, fmt.Sprintf("(str.contains %s %s)", sym, lit))
		case "pattern", "matches":
			reExpr, reason := regexToSMTLibWithBound(c.Arg, boundedBelowMax)
			if reason != "" {
				unsup = append(unsup, reason)
				continue
			}
			parts = append(parts, fmt.Sprintf("(str.in_re %s %s)", sym, reExpr))
		default:
			unsup = append(unsup, fmt.Sprintf("unsupported string constraint %q", c.Kind))
		}
	}
	if inGoal && len(unsup) > 0 {
		return "", unsup
	}
	if len(parts) == 0 {
		return "true", unsup
	}
	if len(parts) == 1 {
		return parts[0], unsup
	}
	return "(and " + strings.Join(parts, " ") + ")", unsup
}

func scanUnsupportedRegexSyntax(pat string) string {
	inQuote := false
	escaped := false
	for i := 0; i < len(pat); i++ {
		ch := pat[i]
		if inQuote {
			if ch == '\\' && i+1 < len(pat) && pat[i+1] == 'E' {
				inQuote = false
				i++
			}
			continue
		}
		if escaped {
			escaped = false
			switch ch {
			case 'Q':
				inQuote = true
			case 'p', 'P':
				return fmt.Sprintf("unsupported regex Unicode property class \\%c in %q", ch, pat)
			case 'b', 'B':
				return fmt.Sprintf("unsupported regex word boundary \\%c in %q", ch, pat)
			}
			continue
		}
		if ch == '\\' {
			escaped = true
		}
	}
	return ""
}

func regexToSMTLib(pat string) (string, string) {
	return regexToSMTLibWithBound(pat, false)
}

func regexToSMTLibWithBound(pat string, boundedBelowMax bool) (string, string) {
	if reason := scanUnsupportedRegexSyntax(pat); reason != "" {
		return "", reason
	}
	parsed, err := syntax.Parse(pat, syntax.Perl)
	if err != nil {
		return "", fmt.Sprintf("unsupported regex pattern %q: %v", pat, err)
	}
	return translateAnchoredRegex(parsed, boundedBelowMax)
}

func unwrapCapture(re *syntax.Regexp) *syntax.Regexp {
	for re != nil && re.Op == syntax.OpCapture && len(re.Sub) == 1 {
		re = re.Sub[0]
	}
	return re
}

func flattenConcat(re *syntax.Regexp, out *[]*syntax.Regexp) {
	re = unwrapCapture(re)
	if re == nil {
		return
	}
	if re.Op == syntax.OpConcat {
		for _, s := range re.Sub {
			flattenConcat(s, out)
		}
		return
	}
	*out = append(*out, re)
}

func smtReConcat(parts []string) string {
	var norm []string
	for _, p := range parts {
		if p == `(str.to_re "")` {
			continue
		}
		if p == "re.none" {
			return "re.none"
		}
		if p == "re.all" && len(norm) > 0 && norm[len(norm)-1] == "re.all" {
			continue
		}
		norm = append(norm, p)
	}
	if len(norm) == 0 {
		return `(str.to_re "")`
	}
	if len(norm) == 1 {
		return norm[0]
	}
	return "(re.++ " + strings.Join(norm, " ") + ")"
}

func smtReUnion(parts []string) string {
	var norm []string
	for _, p := range parts {
		if p == "re.none" {
			continue
		}
		if p == "re.all" {
			return "re.all"
		}
		norm = append(norm, p)
	}
	if len(norm) == 0 {
		return "re.none"
	}
	if len(norm) == 1 {
		return norm[0]
	}
	return "(re.union " + strings.Join(norm, " ") + ")"
}

func translateAnchoredRegex(re *syntax.Regexp, boundedBelowMax bool) (string, string) {
	re = unwrapCapture(re)
	if re == nil {
		return "re.all", ""
	}
	if re.Op == syntax.OpAlternate {
		branches := make([]string, 0, len(re.Sub))
		for _, sub := range re.Sub {
			b, reason := translateAnchoredRegex(sub, boundedBelowMax)
			if reason != "" {
				return "", reason
			}
			branches = append(branches, b)
		}
		return smtReUnion(branches), ""
	}
	if re.Op == syntax.OpNoMatch {
		return "re.none", ""
	}
	var seq []*syntax.Regexp
	flattenConcat(re, &seq)
	anchoredStart := false
	for len(seq) > 0 && seq[0].Op == syntax.OpBeginText {
		anchoredStart = true
		seq = seq[1:]
	}
	anchoredEnd := false
	for len(seq) > 0 && seq[len(seq)-1].Op == syntax.OpEndText {
		anchoredEnd = true
		seq = seq[:len(seq)-1]
	}
	var parts []string
	if !anchoredStart {
		parts = append(parts, "re.all")
	}
	for _, item := range seq {
		enc, reason := translateRegexCore(item, boundedBelowMax)
		if reason != "" {
			return "", reason
		}
		parts = append(parts, enc)
	}
	if !anchoredEnd {
		parts = append(parts, "re.all")
	}
	return smtReConcat(parts), ""
}

func invertRuneRanges(pairs []rune) []rune {
	var inv []rune
	cur := rune(0)
	for i := 0; i+1 < len(pairs); i += 2 {
		lo, hi := pairs[i], pairs[i+1]
		if lo > cur {
			inv = append(inv, cur, lo-1)
		}
		if hi == unicode.MaxRune {
			return inv
		}
		cur = hi + 1
	}
	if cur <= unicode.MaxRune {
		inv = append(inv, cur, unicode.MaxRune)
	}
	return inv
}

func encodeRuneRanges(pairs []rune) (string, string) {
	if len(pairs) == 0 {
		return "re.none", ""
	}
	if len(pairs)/2 > maxCharClassRanges {
		return "", "unsupported regex character class exceeds supported range limit"
	}
	parts := make([]string, 0, len(pairs)/2)
	for i := 0; i+1 < len(pairs); i += 2 {
		lo, hi := pairs[i], pairs[i+1]
		if lo < 0 || hi < lo || hi > maxSMTRune {
			return "", "unsupported regex character range outside SMT-LIB2 Unicode range (U+0000..U+2FFFF)"
		}
		if lo <= 0xDFFF && hi >= 0xD800 {
			return "", "unsupported regex character range overlapping UTF-16 surrogate band (U+D800..U+DFFF)"
		}
		loLit, ok1 := smtRunesLiteral([]rune{lo})
		hiLit, ok2 := smtRunesLiteral([]rune{hi})
		if !ok1 || !ok2 {
			return "", "unsupported regex character range outside SMT-LIB2 Unicode range (U+0000..U+2FFFF)"
		}
		if lo == hi {
			parts = append(parts, fmt.Sprintf("(str.to_re %s)", loLit))
		} else {
			parts = append(parts, fmt.Sprintf("(re.range %s %s)", loLit, hiLit))
		}
	}
	return smtReUnion(parts), ""
}

func translateRegexCore(re *syntax.Regexp, boundedBelowMax bool) (string, string) {
	re = unwrapCapture(re)
	if re == nil {
		return `(str.to_re "")`, ""
	}
	switch re.Op {
	case syntax.OpNoMatch:
		return "re.none", ""
	case syntax.OpEmptyMatch:
		return `(str.to_re "")`, ""
	case syntax.OpLiteral:
		if len(re.Rune) == 0 {
			return `(str.to_re "")`, ""
		}
		if re.Flags&syntax.FoldCase != 0 {
			parts := make([]string, 0, len(re.Rune))
			for _, r := range re.Rune {
				orbit := []rune{r}
				for next := unicode.SimpleFold(r); next != r; next = unicode.SimpleFold(next) {
					orbit = append(orbit, next)
					if len(orbit) > 4 {
						return "", "unsupported case-folded regex literal"
					}
				}
				alts := make([]string, 0, len(orbit))
				for _, ch := range orbit {
					lit, ok := smtRunesLiteral([]rune{ch})
					if !ok {
						return "", "unsupported regex literal outside SMT-LIB2 Unicode range or surrogate"
					}
					alts = append(alts, fmt.Sprintf("(str.to_re %s)", lit))
				}
				parts = append(parts, smtReUnion(alts))
			}
			return smtReConcat(parts), ""
		}
		lit, ok := smtRunesLiteral(re.Rune)
		if !ok {
			return "", "unsupported regex literal outside SMT-LIB2 Unicode range"
		}
		return fmt.Sprintf("(str.to_re %s)", lit), ""
	case syntax.OpCharClass:
		if len(re.Rune) == 0 {
			return "re.none", ""
		}
		if re.Rune[len(re.Rune)-1] == unicode.MaxRune {
			if !boundedBelowMax {
				return "", "negated regex class extends beyond SMT-LIB2 Unicode plane limit (U+2FFFF) without a bounding sibling constraint"
			}
			inv := invertRuneRanges(re.Rune)
			if len(inv) == 0 {
				return "re.allchar", ""
			}
			if inv[len(inv)-1] >= maxSMTRune {
				return "", "negated regex class extends beyond SMT-LIB2 Unicode plane limit (U+2FFFF)"
			}
			inner, reason := encodeRuneRanges(inv)
			if reason != "" {
				return "", reason
			}
			return fmt.Sprintf("(re.diff re.allchar %s)", inner), ""
		}
		return encodeRuneRanges(re.Rune)
	case syntax.OpAnyCharNotNL:
		if !boundedBelowMax {
			return "", "regex wildcard '.' extends beyond SMT-LIB2 Unicode plane limit (U+2FFFF) without a bounding sibling constraint"
		}
		return `(re.diff re.allchar (str.to_re "\u{a}"))`, ""
	case syntax.OpAnyChar:
		if !boundedBelowMax {
			return "", "regex wildcard '.' extends beyond SMT-LIB2 Unicode plane limit (U+2FFFF) without a bounding sibling constraint"
		}
		return "re.allchar", ""
	case syntax.OpConcat:
		parts := make([]string, 0, len(re.Sub))
		for _, sub := range re.Sub {
			enc, reason := translateRegexCore(sub, boundedBelowMax)
			if reason != "" {
				return "", reason
			}
			parts = append(parts, enc)
		}
		return smtReConcat(parts), ""
	case syntax.OpAlternate:
		parts := make([]string, 0, len(re.Sub))
		for _, sub := range re.Sub {
			enc, reason := translateRegexCore(sub, boundedBelowMax)
			if reason != "" {
				return "", reason
			}
			parts = append(parts, enc)
		}
		return smtReUnion(parts), ""
	case syntax.OpStar:
		sub, reason := translateRegexCore(re.Sub[0], boundedBelowMax)
		if reason != "" {
			return "", reason
		}
		return fmt.Sprintf("(re.* %s)", sub), ""
	case syntax.OpPlus:
		sub, reason := translateRegexCore(re.Sub[0], boundedBelowMax)
		if reason != "" {
			return "", reason
		}
		return fmt.Sprintf("(re.+ %s)", sub), ""
	case syntax.OpQuest:
		sub, reason := translateRegexCore(re.Sub[0], boundedBelowMax)
		if reason != "" {
			return "", reason
		}
		return fmt.Sprintf("(re.opt %s)", sub), ""
	case syntax.OpRepeat:
		if re.Min < 0 || re.Min > maxRegexRepeat || re.Max > maxRegexRepeat {
			return "", fmt.Sprintf("unsupported regex repetition bounds {%d,%d}", re.Min, re.Max)
		}
		sub, reason := translateRegexCore(re.Sub[0], boundedBelowMax)
		if reason != "" {
			return "", reason
		}
		if re.Max == -1 {
			switch re.Min {
			case 0:
				return fmt.Sprintf("(re.* %s)", sub), ""
			case 1:
				return fmt.Sprintf("(re.+ %s)", sub), ""
			default:
				return fmt.Sprintf("(re.++ ((_ re.loop %d %d) %s) (re.* %s))", re.Min, re.Min, sub, sub), ""
			}
		}
		if re.Min == 0 && re.Max == 0 {
			return `(str.to_re "")`, ""
		}
		if re.Min == 1 && re.Max == 1 {
			return sub, ""
		}
		return fmt.Sprintf("((_ re.loop %d %d) %s)", re.Min, re.Max, sub), ""
	case syntax.OpBeginLine, syntax.OpEndLine:
		return "", "unsupported multiline regex anchor (^/$ with (?m))"
	case syntax.OpBeginText, syntax.OpEndText:
		return "", "unsupported mid-pattern regex anchor"
	case syntax.OpWordBoundary, syntax.OpNoWordBoundary:
		return "", "unsupported regex word boundary assertion"
	default:
		return "", fmt.Sprintf("unsupported regex construct (op %v)", re.Op)
	}
}
