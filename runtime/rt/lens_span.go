package rt

import (
	"bytes"
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

var utf8BOM = []byte{0xEF, 0xBB, 0xBF}

func encodeDoubleQuotedEscapingDEL(s string) string {
	return strings.ReplaceAll(string(EncodeJSONString(s)), "\x7f", `\u007f`)
}

func hasDoubleSignNumber(tok string) bool {
	if len(tok) < 3 {
		return false
	}
	c0, c1 := tok[0], tok[1]
	if (c0 == '+' || c0 == '-') && (c1 == '+' || c1 == '-') {
		return isStrictJSONNumberString(tok[2:])
	}
	return false
}

func stripSingleLeadingPlus(tok string) (string, bool) {
	if !strings.HasPrefix(tok, "+") {
		return tok, true
	}
	if len(tok) < 2 || tok[1] == '+' || tok[1] == '-' {
		return "", false
	}
	return tok[1:], true
}

type quoteKind int

const (
	quoteNone quoteKind = iota
	quoteSingle
	quoteDouble
)

type lineSpan struct {
	start      int
	contentEnd int
	end        int
	eol        string
}

func splitLinesWithSpans(raw []byte) ([]lineSpan, error) {
	if len(raw) == 0 {
		return nil, nil
	}
	var lines []lineSpan
	start := 0
	for i := 0; i < len(raw); i++ {
		if raw[i] == '\r' {
			if i+1 >= len(raw) || raw[i+1] != '\n' {
				return nil, fmt.Errorf("bare carriage return (0x0d) at offset %d is not permitted", i)
			}
			continue
		}
		if raw[i] == '\n' {
			cEnd := i
			eol := "\n"
			if i > start && raw[i-1] == '\r' {
				cEnd = i - 1
				eol = "\r\n"
			}
			lines = append(lines, lineSpan{start: start, contentEnd: cEnd, end: i + 1, eol: eol})
			start = i + 1
		}
	}
	if start < len(raw) {
		lines = append(lines, lineSpan{start: start, contentEnd: len(raw), end: len(raw), eol: ""})
	}
	return lines, nil
}

func detectEOL(raw []byte) string {
	idx := bytes.IndexByte(raw, '\n')
	if idx > 0 && raw[idx-1] == '\r' {
		return "\r\n"
	}
	return "\n"
}

func spliceBytes(src []byte, start, end int, repl []byte) []byte {
	out := make([]byte, 0, len(src)-(end-start)+len(repl))
	out = append(out, src[:start]...)
	out = append(out, repl...)
	out = append(out, src[end:]...)
	return out
}

type spanEntry struct {
	fullPath  string
	valStart  int
	valEnd    int
	lineStart int
	lineEnd   int
	quote     quoteKind
	jsonRaw   []byte
}

func buildJSONTreeFromEntries(order []string, entries map[string]spanEntry) (*JsonNode, error) {
	root := NewEmptyObject()
	for _, k := range order {
		e := entries[k]
		node, err := ParseStrictJSON(e.jsonRaw)
		if err != nil {
			return nil, fmt.Errorf("key %q: %w", k, err)
		}
		if err := root.SetPath(k, node); err != nil {
			return nil, err
		}
	}
	return root, nil
}

func isStrictBase10Int(s string) bool {
	if s == "" {
		return false
	}
	i := 0
	if s[i] == '-' {
		i++
		if i == len(s) {
			return false
		}
	}
	if s[i] == '0' {
		return i+1 == len(s)
	}
	if s[i] < '1' || s[i] > '9' {
		return false
	}
	for i++; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func isStrictBase10Float(s string) bool {
	if s == "" || isStrictBase10Int(s) {
		return false
	}
	i := 0
	if s[i] == '-' {
		i++
		if i == len(s) {
			return false
		}
	}
	if s[i] == '0' {
		i++
	} else if s[i] >= '1' && s[i] <= '9' {
		for i < len(s) && s[i] >= '0' && s[i] <= '9' {
			i++
		}
	} else {
		return false
	}
	hasFracOrExp := false
	if i < len(s) && s[i] == '.' {
		hasFracOrExp = true
		i++
		start := i
		for i < len(s) && s[i] >= '0' && s[i] <= '9' {
			i++
		}
		if i == start {
			return false
		}
	}
	if i < len(s) && (s[i] == 'e' || s[i] == 'E') {
		hasFracOrExp = true
		i++
		if i < len(s) && (s[i] == '+' || s[i] == '-') {
			i++
		}
		start := i
		for i < len(s) && s[i] >= '0' && s[i] <= '9' {
			i++
		}
		if i == start {
			return false
		}
	}
	return hasFracOrExp && i == len(s)
}

func isStrictJSONNumberString(s string) bool {
	return isStrictBase10Int(s) || isStrictBase10Float(s)
}

func onlySpacesOrComment(s string) bool {
	i := 0
	for i < len(s) && (s[i] == ' ' || s[i] == '\t') {
		i++
	}
	return i == len(s) || s[i] == '#'
}

func scanInlineCommentStart(s string) int {
	for i := 0; i < len(s); i++ {
		if s[i] == '#' && i > 0 && (s[i-1] == ' ' || s[i-1] == '\t') {
			return i
		}
	}
	return len(s)
}

func parseDoubleQuotedEscaped(s string, allowDollar, allowZero, allowUpperU, allowSlashEscape, rejectCtrlExceptTab bool) (string, int, error) {
	if len(s) == 0 || s[0] != '"' {
		return "", 0, fmt.Errorf("expected opening '\"'")
	}
	var b strings.Builder
	i := 1
	for i < len(s) {
		c := s[i]
		if c == '"' {
			return b.String(), i + 1, nil
		}
		if (c < 0x20 && !(rejectCtrlExceptTab && c == '\t')) || c == 0x7f {
			return "", 0, fmt.Errorf("unescaped control byte 0x%02x in quoted string", c)
		}
		if c == '\\' {
			i++
			if i >= len(s) {
				return "", 0, fmt.Errorf("unterminated escape sequence")
			}
			esc := s[i]
			i++
			switch esc {
			case '"', '\\':
				b.WriteByte(esc)
			case '/':
				if !allowSlashEscape {
					return "", 0, fmt.Errorf("invalid escape sequence \\/")
				}
				b.WriteByte('/')
			case 'b':
				b.WriteByte('\b')
			case 'f':
				b.WriteByte('\f')
			case 'n':
				b.WriteByte('\n')
			case 'r':
				b.WriteByte('\r')
			case 't':
				b.WriteByte('\t')
			case '$':
				if !allowDollar {
					return "", 0, fmt.Errorf("invalid escape sequence \\$")
				}
				b.WriteByte('$')
			case '0':
				if !allowZero {
					return "", 0, fmt.Errorf("invalid escape sequence \\0")
				}
				b.WriteByte(0)
			case 'u':
				if i+4 > len(s) {
					return "", 0, fmt.Errorf("truncated \\u escape")
				}
				v, err := strconv.ParseUint(s[i:i+4], 16, 32)
				if err != nil {
					return "", 0, fmt.Errorf("invalid \\u escape")
				}
				r := rune(v)
				if !utf8.ValidRune(r) {
					return "", 0, fmt.Errorf("invalid unicode scalar value U+%04X", r)
				}
				b.WriteRune(r)
				i += 4
			case 'U':
				if !allowUpperU {
					return "", 0, fmt.Errorf("invalid escape sequence \\U")
				}
				if i+8 > len(s) {
					return "", 0, fmt.Errorf("truncated \\U escape")
				}
				v, err := strconv.ParseUint(s[i:i+8], 16, 32)
				if err != nil {
					return "", 0, fmt.Errorf("invalid \\U escape")
				}
				r := rune(v)
				if !utf8.ValidRune(r) {
					return "", 0, fmt.Errorf("invalid unicode scalar value U+%08X", r)
				}
				b.WriteRune(r)
				i += 8
			default:
				return "", 0, fmt.Errorf("invalid escape sequence \\%c", esc)
			}
			continue
		}
		r, sz := utf8.DecodeRuneInString(s[i:])
		if r == utf8.RuneError && sz == 1 {
			return "", 0, fmt.Errorf("invalid UTF-8 in quoted string")
		}
		b.WriteRune(r)
		i += sz
	}
	return "", 0, fmt.Errorf("unterminated double-quoted string")
}
