package rt

import (
	"bytes"
	"fmt"
	"strings"
	"unicode/utf8"
)

type tomlDoc struct {
	raw                  []byte
	eol                  string
	order                []string
	entries              map[string]spanEntry
	declaredTables       map[string]bool
	implicitTables       map[string]bool
	dottedTables         map[string]bool
	dottedTableScope     map[string]string
	dottedTableInsertPos map[string]int
	sectionInsertPos     map[string]int
	firstHeaderStart     int
}

func isTomlBareKeyChar(c byte) bool {
	return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '-'
}

func isTomlBareKey(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		if !isTomlBareKeyChar(s[i]) {
			return false
		}
	}
	return true
}

func formatTomlKeySeg(seg string) string {
	if isTomlBareKey(seg) {
		return seg
	}
	return encodeDoubleQuotedEscapingDEL(seg)
}

func formatTomlKeyPath(segs []string) string {
	parts := make([]string, len(segs))
	for i, s := range segs {
		parts[i] = formatTomlKeySeg(s)
	}
	return strings.Join(parts, ".")
}

func parseTomlKeyPath(s string, stopByte byte) ([]string, int, error) {
	var segs []string
	i := 0
	for {
		for i < len(s) && (s[i] == ' ' || s[i] == '\t') {
			i++
		}
		if i >= len(s) {
			return nil, 0, fmt.Errorf("unexpected end of key")
		}
		var seg string
		switch s[i] {
		case '"':
			if strings.HasPrefix(s[i:], `"""`) {
				return nil, 0, fmt.Errorf("multi-line quoted keys are not supported")
			}
			v, consumed, err := parseDoubleQuotedEscaped(s[i:], false, false, true, false, true)
			if err != nil {
				return nil, 0, err
			}
			seg = v
			i += consumed
		case '\'':
			if strings.HasPrefix(s[i:], `'''`) {
				return nil, 0, fmt.Errorf("multi-line literal keys are not supported")
			}
			closeIdx := strings.IndexByte(s[i+1:], '\'')
			if closeIdx < 0 {
				return nil, 0, fmt.Errorf("unterminated literal quoted key")
			}
			seg = s[i+1 : i+1+closeIdx]
			if hasDisallowedTomlLiteralCtrl(seg) {
				return nil, 0, fmt.Errorf("control character in literal quoted key")
			}
			i += closeIdx + 2
		default:
			start := i
			for i < len(s) && isTomlBareKeyChar(s[i]) {
				i++
			}
			if i == start {
				return nil, 0, fmt.Errorf("invalid key character %q", s[i])
			}
			seg = s[start:i]
		}
		if seg == "" {
			return nil, 0, fmt.Errorf("empty key segment is not supported")
		}
		if strings.ContainsRune(seg, '.') {
			return nil, 0, fmt.Errorf("literal '.' in key segment %q is not supported", seg)
		}
		segs = append(segs, seg)
		for i < len(s) && (s[i] == ' ' || s[i] == '\t') {
			i++
		}
		if i < len(s) && s[i] == '.' {
			i++
			continue
		}
		if i < len(s) && s[i] == stopByte {
			return segs, i, nil
		}
		return nil, 0, fmt.Errorf("expected %q after key", stopByte)
	}
}

func hasDisallowedTomlLiteralCtrl(s string) bool {
	for i := 0; i < len(s); i++ {
		c := s[i]
		if (c < 0x20 && c != '\t') || c == 0x7f {
			return true
		}
	}
	return false
}

func parseTomlDoc(raw []byte) (*tomlDoc, error) {
	if bytes.HasPrefix(raw, utf8BOM) {
		return nil, fmt.Errorf("toml: leading UTF-8 BOM is not permitted")
	}
	if !utf8.Valid(raw) {
		return nil, fmt.Errorf("toml: invalid UTF-8 input")
	}
	doc := &tomlDoc{
		raw:                  sliceCopy(raw),
		eol:                  detectEOL(raw),
		entries:              make(map[string]spanEntry),
		declaredTables:       make(map[string]bool),
		implicitTables:       make(map[string]bool),
		dottedTables:         make(map[string]bool),
		dottedTableScope:     make(map[string]string),
		dottedTableInsertPos: make(map[string]int),
		sectionInsertPos:     make(map[string]int),
		firstHeaderStart:     -1,
	}
	var currentTable []string
	curTablePath := ""

	lines, err := splitLinesWithSpans(doc.raw)
	if err != nil {
		return nil, fmt.Errorf("toml: %w", err)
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
		if line[pos] == '[' {
			if strings.HasPrefix(line[pos:], "[[") {
				return nil, fmt.Errorf("toml line %d: array-of-tables [[...]] is not supported", lineNum)
			}
			segs, closeRel, err := parseTomlKeyPath(line[pos+1:], ']')
			if err != nil {
				return nil, fmt.Errorf("toml line %d: invalid table header: %w", lineNum, err)
			}
			if !onlySpacesOrComment(line[pos+1+closeRel+1:]) {
				return nil, fmt.Errorf("toml line %d: unexpected trailing characters after table header", lineNum)
			}
			tablePath := strings.Join(segs, ".")
			if doc.declaredTables[tablePath] {
				return nil, fmt.Errorf("toml line %d: duplicate table [%s]", lineNum, tablePath)
			}
			if doc.dottedTables[tablePath] {
				return nil, fmt.Errorf("toml line %d: cannot redefine dotted-key table [%s]", lineNum, tablePath)
			}
			for pLen := 1; pLen <= len(segs); pLen++ {
				pref := strings.Join(segs[:pLen], ".")
				if _, isScalar := doc.entries[pref]; isScalar {
					return nil, fmt.Errorf("toml line %d: table [%s] conflicts with scalar key %q", lineNum, tablePath, pref)
				}
				if pLen < len(segs) && !doc.declaredTables[pref] && !doc.dottedTables[pref] {
					doc.implicitTables[pref] = true
				}
			}
			if doc.firstHeaderStart < 0 {
				doc.firstHeaderStart = ls.start
			}
			delete(doc.implicitTables, tablePath)
			doc.declaredTables[tablePath] = true
			doc.sectionInsertPos[tablePath] = ls.end
			currentTable = segs
			curTablePath = tablePath
			continue
		}

		keySegs, eqRel, err := parseTomlKeyPath(line[pos:], '=')
		if err != nil {
			return nil, fmt.Errorf("toml line %d: %w", lineNum, err)
		}
		vpos := pos + eqRel + 1
		for vpos < len(line) && (line[vpos] == ' ' || line[vpos] == '\t') {
			vpos++
		}
		if vpos >= len(line) || line[vpos] == '#' {
			return nil, fmt.Errorf("toml line %d: missing value", lineNum)
		}
		rem := line[vpos:]
		fullSegs := make([]string, 0, len(currentTable)+len(keySegs))
		fullSegs = append(fullSegs, currentTable...)
		fullSegs = append(fullSegs, keySegs...)
		fullPath := strings.Join(fullSegs, ".")
		if _, dup := doc.entries[fullPath]; dup {
			return nil, fmt.Errorf("toml line %d: duplicate key %q", lineNum, fullPath)
		}
		if doc.declaredTables[fullPath] || doc.implicitTables[fullPath] || doc.dottedTables[fullPath] {
			return nil, fmt.Errorf("toml line %d: key %q conflicts with table", lineNum, fullPath)
		}
		for pLen := 1; pLen < len(fullSegs); pLen++ {
			pref := strings.Join(fullSegs[:pLen], ".")
			if _, isScalar := doc.entries[pref]; isScalar {
				return nil, fmt.Errorf("toml line %d: key %q descends through scalar %q", lineNum, fullPath, pref)
			}
			if pLen > len(currentTable) {
				if doc.declaredTables[pref] || doc.implicitTables[pref] {
					return nil, fmt.Errorf("toml line %d: dotted key %q cannot reopen table [%s]", lineNum, fullPath, pref)
				}
				if doc.dottedTables[pref] && doc.dottedTableScope[pref] != curTablePath {
					return nil, fmt.Errorf("toml line %d: dotted key %q conflicts with dotted-key table %q from another scope", lineNum, fullPath, pref)
				}
				doc.dottedTables[pref] = true
				doc.dottedTableScope[pref] = curTablePath
				doc.dottedTableInsertPos[pref] = ls.end
			}
		}

		var entry spanEntry
		entry.fullPath = fullPath
		entry.lineStart = ls.start
		entry.lineEnd = ls.end
		entry.valStart = ls.start + vpos

		switch {
		case strings.HasPrefix(rem, `"""`) || strings.HasPrefix(rem, `'''`):
			return nil, fmt.Errorf("toml line %d (%s): multi-line strings are not supported", lineNum, fullPath)
		case strings.HasPrefix(rem, "[") || strings.HasPrefix(rem, "{"):
			return nil, fmt.Errorf("toml line %d (%s): arrays and inline tables are not supported", lineNum, fullPath)
		case strings.HasPrefix(rem, `"`):
			s, valLen, err := parseDoubleQuotedEscaped(rem, false, false, true, false, true)
			if err != nil {
				return nil, fmt.Errorf("toml line %d (%s): %w", lineNum, fullPath, err)
			}
			if !onlySpacesOrComment(rem[valLen:]) {
				return nil, fmt.Errorf("toml line %d (%s): unexpected trailing characters after string", lineNum, fullPath)
			}
			entry.quote = quoteDouble
			entry.valEnd = entry.valStart + valLen
			entry.jsonRaw = EncodeJSONString(s)
		case strings.HasPrefix(rem, `'`):
			closeIdx := strings.IndexByte(rem[1:], '\'')
			if closeIdx < 0 {
				return nil, fmt.Errorf("toml line %d (%s): unterminated literal string", lineNum, fullPath)
			}
			inner := rem[1 : 1+closeIdx]
			if hasDisallowedTomlLiteralCtrl(inner) {
				return nil, fmt.Errorf("toml line %d (%s): control character in literal string", lineNum, fullPath)
			}
			valLen := closeIdx + 2
			if !onlySpacesOrComment(rem[valLen:]) {
				return nil, fmt.Errorf("toml line %d (%s): unexpected trailing characters after literal string", lineNum, fullPath)
			}
			entry.quote = quoteSingle
			entry.valEnd = entry.valStart + valLen
			entry.jsonRaw = EncodeJSONString(inner)
		default:
			end := 0
			for end < len(rem) && rem[end] != ' ' && rem[end] != '\t' && rem[end] != '#' {
				end++
			}
			if !onlySpacesOrComment(rem[end:]) {
				return nil, fmt.Errorf("toml line %d (%s): unexpected trailing characters after scalar", lineNum, fullPath)
			}
			tok := rem[:end]
			jsonTok, err := parseTomlBareScalar(tok)
			if err != nil {
				return nil, fmt.Errorf("toml line %d (%s): %w", lineNum, fullPath, err)
			}
			entry.quote = quoteNone
			entry.valEnd = entry.valStart + end
			entry.jsonRaw = jsonTok
		}
		doc.entries[fullPath] = entry
		doc.order = append(doc.order, fullPath)
		doc.sectionInsertPos[curTablePath] = ls.end
	}
	return doc, nil
}

func parseTomlBareScalar(tok string) ([]byte, error) {
	if tok == "true" || tok == "false" {
		return []byte(tok), nil
	}
	if hasDoubleSignNumber(tok) {
		return nil, fmt.Errorf("invalid double-signed TOML value %q", tok)
	}
	norm, ok := stripSingleLeadingPlus(tok)
	if ok && isStrictJSONNumberString(norm) {
		return []byte(norm), nil
	}
	return nil, fmt.Errorf("unsupported or invalid TOML value %q", tok)
}

func formatTomlValue(val *JsonNode, style quoteKind) (string, error) {
	switch val.Kind {
	case JSONBool, JSONNumber:
		return string(val.Bytes()), nil
	case JSONString:
		if style == quoteSingle && !strings.ContainsRune(val.Str, '\'') && !hasDisallowedTomlLiteralCtrl(val.Str) {
			return "'" + val.Str + "'", nil
		}
		return encodeDoubleQuotedEscapingDEL(val.Str), nil
	case JSONNull:
		return "", fmt.Errorf("toml does not support null values; delete the key instead")
	default:
		return "", fmt.Errorf("toml values must be string, number, or bool")
	}
}

func (d *tomlDoc) Format() string { return "toml" }

func (d *tomlDoc) GetPath(dotPath string) (*JsonNode, bool) {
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

func (d *tomlDoc) SetPath(dotPath string, rawJSON []byte) error {
	segs, err := ValidateDotPath(dotPath)
	if err != nil {
		return err
	}
	val, err := ParseStrictJSON(rawJSON)
	if err != nil {
		return fmt.Errorf("toml %s: invalid JSON value: %w", dotPath, err)
	}
	style := quoteDouble
	existing, exists := d.entries[dotPath]
	if exists {
		style = existing.quote
	}
	repl, err := formatTomlValue(val, style)
	if err != nil {
		return fmt.Errorf("toml %s: %w", dotPath, err)
	}
	var updated []byte
	if exists {
		spliceRepl := repl
		if existing.valStart == existing.valEnd {
			if existing.valEnd < len(d.raw) && d.raw[existing.valEnd] == '#' {
				spliceRepl = " " + repl + " "
			} else {
				spliceRepl = " " + repl
			}
		}
		updated = spliceBytes(d.raw, existing.valStart, existing.valEnd, []byte(spliceRepl))
	} else {
		if d.declaredTables[dotPath] || d.implicitTables[dotPath] || d.dottedTables[dotPath] {
			return fmt.Errorf("toml: key %q conflicts with existing table", dotPath)
		}
		for pLen := 1; pLen < len(segs); pLen++ {
			pref := strings.Join(segs[:pLen], ".")
			if _, isScalar := d.entries[pref]; isScalar {
				return fmt.Errorf("toml: cannot descend through scalar key %q", pref)
			}
		}
		if len(segs) == 1 {
			line := formatTomlKeySeg(segs[0]) + " = " + repl + d.eol
			insertPos, hasRoot := d.sectionInsertPos[""]
			if !hasRoot {
				if d.firstHeaderStart >= 0 {
					insertPos = d.firstHeaderStart
				} else {
					insertPos = len(d.raw)
				}
			}
			prefix := ""
			if insertPos > 0 && d.raw[insertPos-1] != '\n' {
				prefix = d.eol
			}
			updated = spliceBytes(d.raw, insertPos, insertPos, []byte(prefix+line))
		} else {
			matchLen := 0
			matchTable := ""
			matchDotted := false
			for pLen := len(segs) - 1; pLen >= 1; pLen-- {
				cand := strings.Join(segs[:pLen], ".")
				if d.implicitTables[cand] {
					break
				}
				if d.declaredTables[cand] {
					matchLen = pLen
					matchTable = cand
					break
				}
				if d.dottedTables[cand] {
					matchLen = pLen
					matchTable = cand
					matchDotted = true
					break
				}
			}
			if matchLen > 0 {
				insertPos := d.sectionInsertPos[matchTable]
				relStart := matchLen
				if matchDotted {
					insertPos = d.dottedTableInsertPos[matchTable]
					scope := d.dottedTableScope[matchTable]
					if scope == "" {
						relStart = 0
					} else {
						relStart = strings.Count(scope, ".") + 1
					}
				}
				prefix := ""
				if insertPos > 0 && d.raw[insertPos-1] != '\n' {
					prefix = d.eol
				}
				line := formatTomlKeyPath(segs[relStart:]) + " = " + repl + d.eol
				updated = spliceBytes(d.raw, insertPos, insertPos, []byte(prefix+line))
			} else {
				var buf bytes.Buffer
				buf.Write(d.raw)
				if len(d.raw) > 0 && d.raw[len(d.raw)-1] != '\n' {
					buf.WriteString(d.eol)
				}
				buf.WriteByte('[')
				buf.WriteString(formatTomlKeyPath(segs[:len(segs)-1]))
				buf.WriteByte(']')
				buf.WriteString(d.eol)
				buf.WriteString(formatTomlKeySeg(segs[len(segs)-1]))
				buf.WriteString(" = ")
				buf.WriteString(repl)
				buf.WriteString(d.eol)
				updated = buf.Bytes()
			}
		}
	}
	reparsed, err := parseTomlDoc(updated)
	if err != nil {
		return err
	}
	*d = *reparsed
	return nil
}

func (d *tomlDoc) DeletePath(dotPath string) bool {
	existing, exists := d.entries[dotPath]
	if !exists {
		return false
	}
	updated := spliceBytes(d.raw, existing.lineStart, existing.lineEnd, nil)
	reparsed, err := parseTomlDoc(updated)
	if err != nil {
		return false
	}
	*d = *reparsed
	return true
}

func (d *tomlDoc) Bytes() []byte { return sliceCopy(d.raw) }

func (d *tomlDoc) toJSONNode() (*JsonNode, error) {
	return buildJSONTreeFromEntries(d.order, d.entries)
}
