package rt

import (
	"bytes"
	"fmt"
	"strings"
	"unicode"
	"unicode/utf8"
)

type envDoc struct {
	raw     []byte
	eol     string
	order   []string
	entries map[string]spanEntry
}

func isValidEnvKey(k string) bool {
	if k == "" || k[0] == '.' || k[len(k)-1] == '.' {
		return false
	}
	for i := 0; i < len(k); i++ {
		c := k[i]
		if c == '.' && k[i-1] == '.' {
			return false
		}
		ok := (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '.' || c == '-'
		if !ok {
			return false
		}
	}
	return true
}

func checkEnvPathCollision(entries map[string]spanEntry, key string) error {
	for i := 0; i < len(key); i++ {
		if key[i] == '.' {
			pref := key[:i]
			if _, isScalar := entries[pref]; isScalar {
				return fmt.Errorf("key %q conflicts with scalar ancestor %q", key, pref)
			}
		}
	}
	prefix := key + "."
	for existing := range entries {
		if strings.HasPrefix(existing, prefix) {
			return fmt.Errorf("key %q conflicts with descendant entry %q", key, existing)
		}
	}
	return nil
}

func parseEnvDoc(raw []byte) (*envDoc, error) {
	if bytes.HasPrefix(raw, utf8BOM) {
		return nil, fmt.Errorf("env: leading UTF-8 BOM is not permitted")
	}
	if !utf8.Valid(raw) {
		return nil, fmt.Errorf("env: invalid UTF-8 input")
	}
	if bytes.IndexByte(raw, 0) >= 0 {
		return nil, fmt.Errorf("env: raw NUL byte (0x00) is not permitted")
	}
	doc := &envDoc{
		raw:     sliceCopy(raw),
		eol:     detectEOL(raw),
		entries: make(map[string]spanEntry),
	}
	lines, err := splitLinesWithSpans(doc.raw)
	if err != nil {
		return nil, fmt.Errorf("env: %w", err)
	}
	for idx, ls := range lines {
		lineNum := idx + 1
		line := string(doc.raw[ls.start:ls.contentEnd])
		pos := 0
		for pos < len(line) && (line[pos] == ' ' || line[pos] == '\t') {
			pos++
		}
		if pos == len(line) || line[pos] == '#' {
			continue
		}
		if strings.HasPrefix(line[pos:], "export") && pos+6 < len(line) && (line[pos+6] == ' ' || line[pos+6] == '\t') {
			pos += 6
			for pos < len(line) && (line[pos] == ' ' || line[pos] == '\t') {
				pos++
			}
		}
		eqRel := strings.IndexByte(line[pos:], '=')
		if eqRel < 0 {
			return nil, fmt.Errorf("env line %d: expected KEY=value", lineNum)
		}
		key := strings.TrimRight(line[pos:pos+eqRel], " \t")
		if !isValidEnvKey(key) {
			return nil, fmt.Errorf("env line %d: invalid key %q", lineNum, key)
		}
		if _, dup := doc.entries[key]; dup {
			return nil, fmt.Errorf("env line %d: duplicate key %q", lineNum, key)
		}
		if cerr := checkEnvPathCollision(doc.entries, key); cerr != nil {
			return nil, fmt.Errorf("env line %d: %w", lineNum, cerr)
		}
		vpos := pos + eqRel + 1
		for vpos < len(line) && (line[vpos] == ' ' || line[vpos] == '\t') {
			vpos++
		}
		var entry spanEntry
		entry.fullPath = key
		entry.lineStart = ls.start
		entry.lineEnd = ls.end
		entry.valStart = ls.start + vpos

		rem := line[vpos:]
		switch {
		case strings.HasPrefix(rem, "'"):
			closeIdx := strings.IndexByte(rem[1:], '\'')
			if closeIdx < 0 {
				return nil, fmt.Errorf("env line %d: unterminated single-quoted value for %q", lineNum, key)
			}
			valLen := closeIdx + 2
			if !onlySpacesOrComment(rem[valLen:]) {
				return nil, fmt.Errorf("env line %d: unexpected trailing characters after quoted value for %q", lineNum, key)
			}
			entry.quote = quoteSingle
			entry.valEnd = entry.valStart + valLen
			entry.jsonRaw = EncodeJSONString(rem[1 : 1+closeIdx])
		case strings.HasPrefix(rem, "\""):
			s, valLen, err := parseDoubleQuotedEscaped(rem, true, false, false, true, true)
			if err != nil {
				return nil, fmt.Errorf("env line %d (%s): %w", lineNum, key, err)
			}
			if !onlySpacesOrComment(rem[valLen:]) {
				return nil, fmt.Errorf("env line %d: unexpected trailing characters after quoted value for %q", lineNum, key)
			}
			entry.quote = quoteDouble
			entry.valEnd = entry.valStart + valLen
			entry.jsonRaw = EncodeJSONString(s)
		default:
			cIdx := scanInlineCommentStart(rem)
			tok := strings.TrimRight(rem[:cIdx], " \t")
			if strings.HasPrefix(tok, "#") {
				tok = ""
			}
			entry.quote = quoteNone
			entry.valEnd = entry.valStart + len(tok)
			switch {
			case tok == "true" || tok == "false":
				entry.jsonRaw = []byte(tok)
			case isStrictJSONNumberString(tok):
				entry.jsonRaw = []byte(tok)
			default:
				entry.jsonRaw = EncodeJSONString(tok)
			}
		}
		doc.entries[key] = entry
		doc.order = append(doc.order, key)
	}
	return doc, nil
}

func formatEnvValue(val *JsonNode, style quoteKind) (string, error) {
	switch val.Kind {
	case JSONBool, JSONNumber:
		return string(val.Bytes()), nil
	case JSONString:
		s := val.Str
		if style == quoteSingle && !strings.ContainsRune(s, '\'') && !hasEnvCtrl(s) {
			return "'" + s + "'", nil
		}
		if style == quoteDouble || needsEnvDoubleQuote(s) {
			return encodeEnvDoubleQuoted(s), nil
		}
		return s, nil
	case JSONNull:
		return "", fmt.Errorf("env does not support null values; delete the key instead")
	default:
		return "", fmt.Errorf("env values must be string, number, or bool")
	}
}

func hasEnvCtrl(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] < 0x20 || s[i] == 0x7f {
			return true
		}
	}
	return false
}

func needsEnvDoubleQuote(s string) bool {
	if s == "" || s == "true" || s == "false" || isStrictJSONNumberString(s) {
		return true
	}
	for _, r := range s {
		if r < 0x20 || r == 0x7f || unicode.IsSpace(r) {
			return true
		}
		switch r {
		case '$', '`', '\'', '"', '\\', '#', ';', '&', '|', '<', '>', '(', ')':
			return true
		}
	}
	return false
}

func encodeEnvDoubleQuoted(s string) string {
	var b strings.Builder
	b.Grow(len(s) + 2)
	b.WriteByte('"')
	for _, r := range s {
		switch r {
		case '"':
			b.WriteString(`\"`)
		case '\\':
			b.WriteString(`\\`)
		case '\n':
			b.WriteString(`\n`)
		case '\r':
			b.WriteString(`\r`)
		case '\t':
			b.WriteString(`\t`)
		case '$':
			b.WriteString(`\$`)
		default:
			if r < 0x20 || r == 0x7f {
				fmt.Fprintf(&b, `\u%04x`, r)
			} else {
				b.WriteRune(r)
			}
		}
	}
	b.WriteByte('"')
	return b.String()
}

func (d *envDoc) Format() string { return "env" }

func (d *envDoc) GetPath(dotPath string) (*JsonNode, bool) {
	e, ok := d.entries[dotPath]
	if !ok {
		return nil, false
	}
	n, err := ParseStrictJSON(e.jsonRaw)
	if err != nil {
		return nil, false
	}
	return n, true
}

func (d *envDoc) SetPath(dotPath string, rawJSON []byte) error {
	if !isValidEnvKey(dotPath) {
		return fmt.Errorf("env: invalid key %q", dotPath)
	}
	val, err := ParseStrictJSON(rawJSON)
	if err != nil {
		return fmt.Errorf("env %s: invalid JSON value: %w", dotPath, err)
	}
	style := quoteNone
	existing, exists := d.entries[dotPath]
	if exists {
		style = existing.quote
	}
	repl, err := formatEnvValue(val, style)
	if err != nil {
		return fmt.Errorf("env %s: %w", dotPath, err)
	}
	var updated []byte
	if exists {
		spliceRepl := repl
		if existing.valStart == existing.valEnd && existing.valEnd < len(d.raw) && d.raw[existing.valEnd] == '#' && len(repl) > 0 && repl[0] != '"' && repl[0] != '\'' {
			spliceRepl = repl + " "
		}
		updated = spliceBytes(d.raw, existing.valStart, existing.valEnd, []byte(spliceRepl))
	} else {
		if cerr := checkEnvPathCollision(d.entries, dotPath); cerr != nil {
			return fmt.Errorf("env: %w", cerr)
		}
		var buf bytes.Buffer
		buf.Write(d.raw)
		if len(d.raw) > 0 && d.raw[len(d.raw)-1] != '\n' {
			buf.WriteString(d.eol)
		}
		buf.WriteString(dotPath)
		buf.WriteByte('=')
		buf.WriteString(repl)
		buf.WriteString(d.eol)
		updated = buf.Bytes()
	}
	reparsed, err := parseEnvDoc(updated)
	if err != nil {
		return err
	}
	*d = *reparsed
	return nil
}

func (d *envDoc) DeletePath(dotPath string) bool {
	existing, exists := d.entries[dotPath]
	if !exists {
		return false
	}
	updated := spliceBytes(d.raw, existing.lineStart, existing.lineEnd, nil)
	reparsed, err := parseEnvDoc(updated)
	if err != nil {
		return false
	}
	*d = *reparsed
	return true
}

func (d *envDoc) Bytes() []byte { return sliceCopy(d.raw) }

func (d *envDoc) toJSONNode() (*JsonNode, error) {
	return buildJSONTreeFromEntries(d.order, d.entries)
}
