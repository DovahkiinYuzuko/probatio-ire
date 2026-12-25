package smt

import (
	"bufio"
	"errors"
	"io"
	"regexp"
	"strconv"
	"strings"
	"unicode/utf8"
)

func readSexp(r *bufio.Reader) (string, error) {
	for {
		b, err := r.ReadByte()
		if err != nil {
			return "", err
		}
		if b == ' ' || b == '\t' || b == '\r' || b == '\n' {
			continue
		}
		if b == ';' {
			for {
				c, cerr := r.ReadByte()
				if cerr != nil {
					return "", cerr
				}
				if c == '\n' {
					break
				}
			}
			continue
		}
		var buf strings.Builder
		buf.WriteByte(b)
		switch b {
		case '"':
			if err := readSMTStringRest(r, &buf); err != nil {
				return "", err
			}
			return buf.String(), nil
		case '|':
			for {
				c, cerr := r.ReadByte()
				if cerr != nil {
					return "", cerr
				}
				buf.WriteByte(c)
				if c == '|' {
					return buf.String(), nil
				}
			}
		case '(':
			depth := 1
			for depth > 0 {
				c, cerr := r.ReadByte()
				if cerr != nil {
					return "", cerr
				}
				buf.WriteByte(c)
				switch c {
				case '(':
					depth++
				case ')':
					depth--
				case '"':
					if err := readSMTStringRest(r, &buf); err != nil {
						return "", err
					}
				case '|':
					for {
						q, qerr := r.ReadByte()
						if qerr != nil {
							return "", qerr
						}
						buf.WriteByte(q)
						if q == '|' {
							break
						}
					}
				case ';':
					for {
						q, qerr := r.ReadByte()
						if qerr != nil {
							return "", qerr
						}
						buf.WriteByte(q)
						if q == '\n' {
							break
						}
					}
				}
			}
			return buf.String(), nil
		default:
			for {
				c, cerr := r.ReadByte()
				if cerr != nil {
					if errors.Is(cerr, io.EOF) {
						return buf.String(), nil
					}
					return "", cerr
				}
				if c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '(' || c == ')' || c == ';' {
					_ = r.UnreadByte()
					return buf.String(), nil
				}
				buf.WriteByte(c)
			}
		}
	}
}

// readSMTStringRest consumes an SMT-LIB2 2.6 quoted string after the opening '"'.
// Per SMT-LIB2 2.6, double quotes are escaped as "" (backslashes do not escape quotes).
func readSMTStringRest(r *bufio.Reader, buf *strings.Builder) error {
	for {
		c, err := r.ReadByte()
		if err != nil {
			return err
		}
		buf.WriteByte(c)
		if c == '"' {
			next, nerr := r.ReadByte()
			if nerr != nil {
				if errors.Is(nerr, io.EOF) {
					return nil
				}
				return nerr
			}
			if next == '"' {
				buf.WriteByte(next)
				continue
			}
			_ = r.UnreadByte()
			return nil
		}
	}
}

func unescapeSMTString(raw string) (string, bool) {
	if len(raw) >= 2 && raw[0] == '"' && raw[len(raw)-1] == '"' {
		raw = raw[1 : len(raw)-1]
	}
	var b strings.Builder
	for i := 0; i < len(raw); {
		if raw[i] == '"' && i+1 < len(raw) && raw[i+1] == '"' {
			b.WriteByte('"')
			i += 2
			continue
		}
		if raw[i] == '\\' && i+1 < len(raw) && raw[i+1] == 'u' {
			if i+2 < len(raw) && raw[i+2] == '{' {
				end := strings.IndexByte(raw[i+3:], '}')
				if end >= 1 && end <= 5 {
					hexPart := raw[i+3 : i+3+end]
					if cp, err := strconv.ParseUint(hexPart, 16, 32); err == nil {
						if isSurrogateRune(rune(cp)) {
							return "", false
						}
						if cp <= 0x2FFFF {
							b.WriteRune(rune(cp))
							i += 4 + end
							continue
						}
					}
				}
			} else if i+6 <= len(raw) {
				hexPart := raw[i+2 : i+6]
				if cp, err := strconv.ParseUint(hexPart, 16, 32); err == nil {
					if isSurrogateRune(rune(cp)) {
						return "", false
					}
					b.WriteRune(rune(cp))
					i += 6
					continue
				}
			}
		}
		r, sz := utf8.DecodeRuneInString(raw[i:])
		if r == utf8.RuneError && sz == 1 {
			return "", false
		}
		b.WriteRune(r)
		i += sz
	}
	return b.String(), true
}

func splitTopLevelSexps(listExpr string) []string {
	elems, _ := splitTopLevelSexpsStrict(listExpr)
	return elems
}

func splitTopLevelSexpsStrict(listExpr string) ([]string, error) {
	s := strings.TrimSpace(listExpr)
	if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' {
		return nil, io.ErrUnexpectedEOF
	}
	// Verify the entire input is exactly one balanced list expression (no truncated inner
	// sexps whose closing ')' is stolen by the outer slice, and no trailing tokens).
	outer := bufio.NewReader(strings.NewReader(s))
	whole, err := readSexp(outer)
	if err != nil {
		return nil, err
	}
	if _, err := readSexp(outer); !errors.Is(err, io.EOF) {
		return nil, errors.New("unexpected trailing token after list expression")
	}
	if len(whole) < 2 || whole[0] != '(' || whole[len(whole)-1] != ')' {
		return nil, io.ErrUnexpectedEOF
	}
	r := bufio.NewReader(strings.NewReader(whole[1 : len(whole)-1]))
	var elems []string
	for {
		el, err := readSexp(r)
		if err != nil {
			if errors.Is(err, io.EOF) {
				// Confirm only trailing whitespace/comments remain.
				if _, peekErr := r.Peek(1); errors.Is(peekErr, io.EOF) {
					return elems, nil
				}
			}
			return nil, err
		}
		elems = append(elems, el)
	}
}

var valPairHexRe = regexp.MustCompile(`\(([A-Za-z0-9_]+)\s+#x([0-9a-fA-F]+)\)`)

var valPairBinRe = regexp.MustCompile(`\(([A-Za-z0-9_]+)\s+#b([01]+)\)`)

var valPairBoolRe = regexp.MustCompile(`\(([A-Za-z0-9_]+)\s+(true|false)\)`)

var valBVDecRe = regexp.MustCompile(`^\(_\s+bv([0-9]+)\s+[0-9]+\)$`)

func formatSMTValue(val, sortName string) (string, bool) {
	val = strings.TrimSpace(val)
	if strings.HasPrefix(val, "#x") {
		if uv, err := strconv.ParseUint(val[2:], 16, 64); err == nil {
			return strconv.FormatInt(int64(uv), 10), true
		}
		return val, true
	}
	if strings.HasPrefix(val, "#b") {
		if uv, err := strconv.ParseUint(val[2:], 2, 64); err == nil {
			return strconv.FormatInt(int64(uv), 10), true
		}
		return val, true
	}
	if m := valBVDecRe.FindStringSubmatch(val); m != nil {
		if uv, err := strconv.ParseUint(m[1], 10, 64); err == nil {
			return strconv.FormatInt(int64(uv), 10), true
		}
		return val, true
	}
	if sortName == "Bool" && (val == "true" || val == "false") {
		return val, true
	}
	if sortName == "String" && len(val) >= 2 && val[0] == '"' && val[len(val)-1] == '"' {
		s, ok := unescapeSMTString(val)
		if !ok {
			return "", false
		}
		return strconv.Quote(s), true
	}
	if sortName == "Real" {
		return formatSMTRealValue(val)
	}
	return "", false
}

func formatSMTRealValue(val string) (string, bool) {
	val = strings.TrimSpace(val)
	if val == "" {
		return "", false
	}
	if strings.HasPrefix(val, "(") && strings.HasSuffix(val, ")") {
		parts := splitTopLevelSexps(val)
		if len(parts) == 2 && parts[0] == "-" {
			inner, ok := formatSMTRealValue(parts[1])
			if !ok {
				return "", false
			}
			if strings.HasPrefix(inner, "-") {
				return strings.TrimPrefix(inner, "-"), true
			}
			return "-" + inner, true
		}
		if len(parts) == 3 && parts[0] == "/" {
			num, ok1 := formatSMTRealValue(parts[1])
			den, ok2 := formatSMTRealValue(parts[2])
			if !ok1 || !ok2 {
				return "", false
			}
			return num + "/" + den, true
		}
		return "", false
	}
	// Accept decimal/integer numerals such as "0", "0.0", "1.5".
	hasDigit := false
	dotCount := 0
	for i := 0; i < len(val); i++ {
		c := val[i]
		if c >= '0' && c <= '9' {
			hasDigit = true
			continue
		}
		if c == '.' {
			dotCount++
			if dotCount > 1 {
				return "", false
			}
			continue
		}
		return "", false
	}
	if !hasDigit {
		return "", false
	}
	return val, true
}

func decodeCounterexample(ce map[string]string, enumDecode map[string]map[int64]string) map[string]string {
	if len(ce) == 0 || len(enumDecode) == 0 {
		return ce
	}
	for name, raw := range ce {
		tbl := enumDecode[name]
		if len(tbl) == 0 {
			continue
		}
		if id, err := strconv.ParseInt(raw, 10, 64); err == nil {
			if lit, ok := tbl[id]; ok {
				ce[name] = strconv.Quote(lit)
			}
		}
	}
	return ce
}

func parseGetValue(out string, smtNames, origNames, sorts []string) map[string]string {
	smtToIdx := make(map[string]int, len(smtNames))
	for i, s := range smtNames {
		smtToIdx[s] = i
	}
	ce := make(map[string]string)
	r := bufio.NewReader(strings.NewReader(out))
	for {
		expr, err := readSexp(r)
		if err != nil {
			break
		}
		if !strings.HasPrefix(expr, "(") || strings.HasPrefix(expr, "(error") {
			continue
		}
		for _, pair := range splitTopLevelSexps(expr) {
			parts := splitTopLevelSexps(pair)
			if len(parts) != 2 {
				continue
			}
			if idx, ok := smtToIdx[parts[0]]; ok {
				if formatted, ok := formatSMTValue(parts[1], sorts[idx]); ok {
					ce[origNames[idx]] = formatted
				}
			}
		}
	}
	if len(ce) > 0 {
		return ce
	}
	for _, m := range valPairHexRe.FindAllStringSubmatch(out, -1) {
		if idx, ok := smtToIdx[m[1]]; ok {
			if uv, err := strconv.ParseUint(m[2], 16, 64); err == nil {
				ce[origNames[idx]] = strconv.FormatInt(int64(uv), 10)
			} else {
				ce[origNames[idx]] = "#x" + m[2]
			}
		}
	}
	for _, m := range valPairBinRe.FindAllStringSubmatch(out, -1) {
		if idx, ok := smtToIdx[m[1]]; ok {
			if uv, err := strconv.ParseUint(m[2], 2, 64); err == nil {
				ce[origNames[idx]] = strconv.FormatInt(int64(uv), 10)
			} else {
				ce[origNames[idx]] = "#b" + m[2]
			}
		}
	}
	for _, m := range valPairBoolRe.FindAllStringSubmatch(out, -1) {
		if idx, ok := smtToIdx[m[1]]; ok && sorts[idx] == "Bool" {
			ce[origNames[idx]] = m[2]
		}
	}
	if len(ce) == 0 {
		return nil
	}
	return ce
}
