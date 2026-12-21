package rt

import (
	"bytes"
	"fmt"
	"sort"
	"strings"
	"unicode/utf8"
)

type yamlMappingMeta struct {
	indent      int
	hasChild    bool
	childIndent int
	lastLineEnd int
	lineStart   int
	lineEnd     int
	colonPos    int
	parentPath  string
}

type yamlFrame struct {
	indent   int
	fullPath string
}

type yamlDoc struct {
	raw          []byte
	eol          string
	order        []string
	entries      map[string]spanEntry
	mappings     map[string]*yamlMappingMeta
	inferredStep int
	docEndStart  int
}

func parseYamlSingleQuoted(s string) (string, int, error) {
	if len(s) == 0 || s[0] != '\'' {
		return "", 0, fmt.Errorf("expected opening single quote")
	}
	var b strings.Builder
	for i := 1; i < len(s); i++ {
		if s[i] == '\'' {
			if i+1 < len(s) && s[i+1] == '\'' {
				b.WriteByte('\'')
				i++
				continue
			}
			return b.String(), i + 1, nil
		}
		b.WriteByte(s[i])
	}
	return "", 0, fmt.Errorf("unterminated single-quoted string")
}

func parseYamlKey(rest string) (key string, quoted bool, colonIdx int, err error) {
	if len(rest) == 0 {
		return "", false, 0, fmt.Errorf("empty mapping key")
	}
	if rest[0] == '&' || rest[0] == '*' {
		return "", false, 0, fmt.Errorf("YAML anchors/aliases are not supported")
	}
	switch rest[0] {
	case '"':
		k, consumed, perr := parseDoubleQuotedEscaped(rest, false, true, true, true, true)
		if perr != nil {
			return "", true, 0, perr
		}
		if strings.ContainsRune(k, '.') {
			return "", true, 0, fmt.Errorf("literal '.' in YAML key %q is not supported", k)
		}
		i := consumed
		for i < len(rest) && rest[i] == ' ' {
			i++
		}
		if i >= len(rest) || rest[i] != ':' || (i+1 < len(rest) && rest[i+1] != ' ' && rest[i+1] != '\t') {
			return "", true, 0, fmt.Errorf("expected ':' after quoted key")
		}
		return k, true, i, nil
	case '\'':
		k, consumed, perr := parseYamlSingleQuoted(rest)
		if perr != nil {
			return "", true, 0, perr
		}
		if strings.ContainsRune(k, '.') {
			return "", true, 0, fmt.Errorf("literal '.' in YAML key %q is not supported", k)
		}
		i := consumed
		for i < len(rest) && rest[i] == ' ' {
			i++
		}
		if i >= len(rest) || rest[i] != ':' || (i+1 < len(rest) && rest[i+1] != ' ' && rest[i+1] != '\t') {
			return "", true, 0, fmt.Errorf("expected ':' after quoted key")
		}
		return k, true, i, nil
	default:
		for i := 0; i < len(rest); i++ {
			if rest[i] == ':' && (i+1 == len(rest) || rest[i+1] == ' ' || rest[i+1] == '\t') {
				k := strings.TrimRight(rest[:i], " ")
				if k == "" {
					return "", false, 0, fmt.Errorf("empty mapping key")
				}
				if strings.ContainsRune(k, '.') {
					return "", false, 0, fmt.Errorf("literal '.' in YAML key %q is not supported", k)
				}
				return k, false, i, nil
			}
			if rest[i] == '#' && i > 0 && (rest[i-1] == ' ' || rest[i-1] == '\t') {
				break
			}
		}
		return "", false, 0, fmt.Errorf("expected 'key: value' mapping entry")
	}
}

func isYamlDocMarker(rest, marker string) bool {
	if !strings.HasPrefix(rest, marker) {
		return false
	}
	if len(rest) == len(marker) {
		return true
	}
	next := rest[len(marker)]
	return next == ' ' || next == '\t' || next == '#'
}

func checkYamlPathCollision(fullPath string, entries map[string]spanEntry, mappings map[string]*yamlMappingMeta, ancestors map[string]bool) error {
	if _, dup := entries[fullPath]; dup {
		return fmt.Errorf("duplicate key path %q", fullPath)
	}
	if _, isMap := mappings[fullPath]; isMap {
		return fmt.Errorf("key path %q conflicts with mapping", fullPath)
	}
	if ancestors[fullPath] {
		return fmt.Errorf("key path %q conflicts with descendant entry", fullPath)
	}
	for i := 0; i < len(fullPath); i++ {
		if fullPath[i] == '.' {
			pref := fullPath[:i]
			if _, isScalar := entries[pref]; isScalar {
				return fmt.Errorf("key path %q conflicts with scalar ancestor %q", fullPath, pref)
			}
		}
	}
	return nil
}

func recordYamlAncestors(fullPath string, ancestors map[string]bool) {
	for i := 0; i < len(fullPath); i++ {
		if fullPath[i] == '.' {
			ancestors[fullPath[:i]] = true
		}
	}
}

func parseYamlDoc(raw []byte) (*yamlDoc, error) {
	if bytes.HasPrefix(raw, utf8BOM) {
		return nil, fmt.Errorf("yaml: leading UTF-8 BOM is not permitted")
	}
	if !utf8.Valid(raw) {
		return nil, fmt.Errorf("yaml: invalid UTF-8 input")
	}
	doc := &yamlDoc{
		raw:     sliceCopy(raw),
		eol:     detectEOL(raw),
		entries: make(map[string]spanEntry),
		mappings: map[string]*yamlMappingMeta{
			"": {indent: -1, lastLineEnd: 0},
		},
		docEndStart: -1,
	}
	seenKeys := map[string]map[string]bool{
		"": {},
	}
	ancestors := make(map[string]bool)
	var stack []yamlFrame
	seenContent := false
	sawDocStart := false
	sawDocEnd := false

	lines, err := splitLinesWithSpans(doc.raw)
	if err != nil {
		return nil, fmt.Errorf("yaml: %w", err)
	}
	for idx, ls := range lines {
		lineNum := idx + 1
		line := string(doc.raw[ls.start:ls.contentEnd])
		indent := 0
		for indent < len(line) {
			if line[indent] == ' ' {
				indent++
				continue
			}
			if line[indent] == '\t' {
				return nil, fmt.Errorf("yaml line %d: tabs are not permitted in indentation", lineNum)
			}
			break
		}
		rest := line[indent:]
		if rest == "" || strings.HasPrefix(rest, "#") {
			continue
		}
		if indent == 0 && isYamlDocMarker(rest, "---") {
			tail := rest[3:]
			if !onlySpacesOrComment(tail) || strings.HasPrefix(tail, "#") {
				return nil, fmt.Errorf("yaml line %d: unexpected trailing content after '---'", lineNum)
			}
			if seenContent || sawDocStart {
				return nil, fmt.Errorf("yaml line %d: multi-document marker '---' is not supported", lineNum)
			}
			sawDocStart = true
			doc.mappings[""].lastLineEnd = ls.end
			continue
		}
		if indent == 0 && isYamlDocMarker(rest, "...") {
			tail := rest[3:]
			if !onlySpacesOrComment(tail) || strings.HasPrefix(tail, "#") {
				return nil, fmt.Errorf("yaml line %d: unexpected trailing content after '...'", lineNum)
			}
			if doc.docEndStart < 0 {
				doc.docEndStart = ls.start
			}
			sawDocEnd = true
			continue
		}
		if sawDocEnd {
			return nil, fmt.Errorf("yaml line %d: multiple YAML documents are not supported", lineNum)
		}
		seenContent = true

		if rest == "-" || strings.HasPrefix(rest, "- ") || strings.HasPrefix(rest, "-\t") {
			return nil, fmt.Errorf("yaml line %d: YAML sequences are not supported", lineNum)
		}

		for len(stack) > 0 && indent <= stack[len(stack)-1].indent {
			stack = stack[:len(stack)-1]
		}
		parentPath := ""
		parentIndent := -1
		if len(stack) > 0 {
			parentPath = stack[len(stack)-1].fullPath
			parentIndent = stack[len(stack)-1].indent
		}
		pm := doc.mappings[parentPath]
		if pm.hasChild {
			if indent != pm.childIndent {
				return nil, fmt.Errorf("yaml line %d: inconsistent indentation %d (expected %d)", lineNum, indent, pm.childIndent)
			}
		} else {
			pm.hasChild = true
			pm.childIndent = indent
			if parentIndent >= 0 && doc.inferredStep == 0 {
				doc.inferredStep = indent - parentIndent
			}
		}

		key, quoted, colonIdx, err := parseYamlKey(rest)
		if err != nil {
			return nil, fmt.Errorf("yaml line %d: %w", lineNum, err)
		}
		if !quoted && key == "<<" {
			return nil, fmt.Errorf("yaml line %d: YAML merge key '<<' is not supported", lineNum)
		}
		if seenKeys[parentPath] == nil {
			seenKeys[parentPath] = make(map[string]bool)
		}
		if seenKeys[parentPath][key] {
			return nil, fmt.Errorf("yaml line %d: duplicate key %q", lineNum, key)
		}
		seenKeys[parentPath][key] = true

		fullPath := key
		if parentPath != "" {
			fullPath = parentPath + "." + key
		}
		if cerr := checkYamlPathCollision(fullPath, doc.entries, doc.mappings, ancestors); cerr != nil {
			return nil, fmt.Errorf("yaml line %d: %w", lineNum, cerr)
		}

		doc.mappings[""].lastLineEnd = ls.end
		for _, fr := range stack {
			doc.mappings[fr.fullPath].lastLineEnd = ls.end
		}

		vpos := colonIdx + 1
		for vpos < len(rest) && (rest[vpos] == ' ' || rest[vpos] == '\t') {
			vpos++
		}
		valPart := rest[vpos:]
		if valPart == "" || strings.HasPrefix(valPart, "#") {
			doc.mappings[fullPath] = &yamlMappingMeta{
				indent:      indent,
				lastLineEnd: ls.end,
				lineStart:   ls.start,
				lineEnd:     ls.end,
				colonPos:    ls.start + indent + colonIdx,
				parentPath:  parentPath,
			}
			recordYamlAncestors(fullPath, ancestors)
			seenKeys[fullPath] = make(map[string]bool)
			stack = append(stack, yamlFrame{indent: indent, fullPath: fullPath})
			continue
		}

		switch valPart[0] {
		case '&', '*':
			return nil, fmt.Errorf("yaml line %d (%s): YAML anchors/aliases are not supported", lineNum, fullPath)
		case '|', '>':
			return nil, fmt.Errorf("yaml line %d (%s): YAML block scalars are not supported", lineNum, fullPath)
		case '!':
			return nil, fmt.Errorf("yaml line %d (%s): YAML explicit tags are not supported", lineNum, fullPath)
		case '[', '{':
			return nil, fmt.Errorf("yaml line %d (%s): YAML flow collections are not supported", lineNum, fullPath)
		}

		var entry spanEntry
		entry.fullPath = fullPath
		entry.lineStart = ls.start
		entry.lineEnd = ls.end
		entry.valStart = ls.start + indent + vpos

		switch valPart[0] {
		case '"':
			s, valLen, err := parseDoubleQuotedEscaped(valPart, false, true, true, true, true)
			if err != nil {
				return nil, fmt.Errorf("yaml line %d (%s): %w", lineNum, fullPath, err)
			}
			if !onlySpacesOrComment(valPart[valLen:]) {
				return nil, fmt.Errorf("yaml line %d (%s): unexpected trailing characters after quoted string", lineNum, fullPath)
			}
			entry.quote = quoteDouble
			entry.valEnd = entry.valStart + valLen
			entry.jsonRaw = EncodeJSONString(s)
		case '\'':
			s, valLen, err := parseYamlSingleQuoted(valPart)
			if err != nil {
				return nil, fmt.Errorf("yaml line %d (%s): %w", lineNum, fullPath, err)
			}
			if !onlySpacesOrComment(valPart[valLen:]) {
				return nil, fmt.Errorf("yaml line %d (%s): unexpected trailing characters after single-quoted string", lineNum, fullPath)
			}
			entry.quote = quoteSingle
			entry.valEnd = entry.valStart + valLen
			entry.jsonRaw = EncodeJSONString(s)
		default:
			cIdx := scanInlineCommentStart(valPart)
			tok := strings.TrimRight(valPart[:cIdx], " \t")
			jsonTok, err := parseYamlPlainScalar(tok)
			if err != nil {
				return nil, fmt.Errorf("yaml line %d (%s): %w", lineNum, fullPath, err)
			}
			entry.quote = quoteNone
			entry.valEnd = entry.valStart + len(tok)
			entry.jsonRaw = jsonTok
		}
		doc.entries[fullPath] = entry
		recordYamlAncestors(fullPath, ancestors)
		doc.order = append(doc.order, fullPath)
	}
	promoted := false
	for fullPath, meta := range doc.mappings {
		if fullPath == "" || meta.hasChild {
			continue
		}
		delete(doc.mappings, fullPath)
		doc.entries[fullPath] = spanEntry{
			fullPath:  fullPath,
			valStart:  meta.colonPos + 1,
			valEnd:    meta.colonPos + 1,
			lineStart: meta.lineStart,
			lineEnd:   meta.lineEnd,
			quote:     quoteNone,
			jsonRaw:   []byte("null"),
		}
		doc.order = append(doc.order, fullPath)
		promoted = true
	}
	if promoted {
		sort.Slice(doc.order, func(i, j int) bool {
			return doc.entries[doc.order[i]].lineStart < doc.entries[doc.order[j]].lineStart
		})
	}
	return doc, nil
}

func parseYamlPlainScalar(tok string) ([]byte, error) {
	switch tok {
	case "null", "Null", "NULL", "~":
		return []byte("null"), nil
	case "true", "True", "TRUE":
		return []byte("true"), nil
	case "false", "False", "FALSE":
		return []byte("false"), nil
	case ".inf", ".Inf", ".INF", "+.inf", "+.Inf", "+.INF", "-.inf", "-.Inf", "-.INF", ".nan", ".NaN", ".NAN":
		return nil, fmt.Errorf("non-finite YAML float %q is not supported", tok)
	}
	if hasDoubleSignNumber(tok) {
		return nil, fmt.Errorf("invalid double-signed YAML number %q", tok)
	}
	norm, ok := stripSingleLeadingPlus(tok)
	if ok && isStrictJSONNumberString(norm) {
		return []byte(norm), nil
	}
	return EncodeJSONString(tok), nil
}

func needsYamlQuoting(s string) bool {
	if s == "" {
		return true
	}
	switch s {
	case "null", "Null", "NULL", "~",
		"true", "True", "TRUE",
		"false", "False", "FALSE",
		".inf", ".Inf", ".INF", "+.inf", "+.Inf", "+.INF", "-.inf", "-.Inf", "-.INF",
		".nan", ".NaN", ".NAN",
		"---", "...", "<<":
		return true
	}
	if hasDoubleSignNumber(s) {
		return true
	}
	if norm, ok := stripSingleLeadingPlus(s); ok && isStrictJSONNumberString(norm) {
		return true
	}
	first := s[0]
	if strings.ContainsRune("-?:,[]{}#&*!|>'\"%@` \t", rune(first)) {
		return true
	}
	last := s[len(s)-1]
	if last == ' ' || last == '\t' || last == ':' {
		return true
	}
	if strings.Contains(s, ": ") || strings.Contains(s, ":\t") || strings.Contains(s, " #") || strings.Contains(s, "\t#") {
		return true
	}
	for i := 0; i < len(s); i++ {
		if s[i] < 0x20 || s[i] == 0x7f {
			return true
		}
	}
	return false
}

func formatYamlKey(k string) string {
	if needsYamlQuoting(k) {
		return encodeDoubleQuotedEscapingDEL(k)
	}
	return k
}

func formatYamlValue(val *JsonNode, style quoteKind) (string, error) {
	switch val.Kind {
	case JSONNull:
		return "null", nil
	case JSONBool, JSONNumber:
		return string(val.Bytes()), nil
	case JSONString:
		s := val.Str
		if style == quoteSingle && !hasDisallowedTomlLiteralCtrl(s) && !strings.ContainsRune(s, '\t') {
			return "'" + strings.ReplaceAll(s, "'", "''") + "'", nil
		}
		if style == quoteDouble || needsYamlQuoting(s) {
			return encodeDoubleQuotedEscapingDEL(s), nil
		}
		return s, nil
	default:
		return "", fmt.Errorf("yaml values must be string, number, bool, or null")
	}
}

func (d *yamlDoc) Format() string { return "yaml" }

func (d *yamlDoc) GetPath(dotPath string) (*JsonNode, bool) {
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

func (d *yamlDoc) SetPath(dotPath string, rawJSON []byte) error {
	segs, err := ValidateDotPath(dotPath)
	if err != nil {
		return err
	}
	val, err := ParseStrictJSON(rawJSON)
	if err != nil {
		return fmt.Errorf("yaml %s: invalid JSON value: %w", dotPath, err)
	}
	style := quoteNone
	existing, exists := d.entries[dotPath]
	if exists {
		style = existing.quote
	}
	repl, err := formatYamlValue(val, style)
	if err != nil {
		return fmt.Errorf("yaml %s: %w", dotPath, err)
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
		if _, isMap := d.mappings[dotPath]; isMap {
			return fmt.Errorf("yaml: key %q conflicts with existing mapping", dotPath)
		}
		for pLen := 1; pLen < len(segs); pLen++ {
			pref := strings.Join(segs[:pLen], ".")
			if _, isScalar := d.entries[pref]; isScalar {
				return fmt.Errorf("yaml: cannot descend through scalar key %q", pref)
			}
		}
		matchLen := 0
		parentPath := ""
		for pLen := len(segs) - 1; pLen >= 1; pLen-- {
			cand := strings.Join(segs[:pLen], ".")
			if _, isMap := d.mappings[cand]; isMap {
				matchLen = pLen
				parentPath = cand
				break
			}
		}
		pm := d.mappings[parentPath]
		step := d.inferredStep
		if step <= 0 {
			step = 2
		}
		curIndent := 0
		if pm.hasChild {
			curIndent = pm.childIndent
		} else if matchLen > 0 {
			curIndent = pm.indent + step
		}
		insertPos := pm.lastLineEnd
		if matchLen == 0 {
			if insertPos == 0 && len(d.raw) > 0 {
				if d.docEndStart >= 0 {
					insertPos = d.docEndStart
				} else {
					insertPos = len(d.raw)
				}
			}
			if d.docEndStart >= 0 && insertPos > d.docEndStart {
				insertPos = d.docEndStart
			}
		}
		var buf bytes.Buffer
		if insertPos > 0 && d.raw[insertPos-1] != '\n' {
			buf.WriteString(d.eol)
		}
		for i := matchLen; i < len(segs)-1; i++ {
			buf.WriteString(strings.Repeat(" ", curIndent))
			buf.WriteString(formatYamlKey(segs[i]))
			buf.WriteByte(':')
			buf.WriteString(d.eol)
			curIndent += step
		}
		buf.WriteString(strings.Repeat(" ", curIndent))
		buf.WriteString(formatYamlKey(segs[len(segs)-1]))
		buf.WriteString(": ")
		buf.WriteString(repl)
		buf.WriteString(d.eol)
		updated = spliceBytes(d.raw, insertPos, insertPos, buf.Bytes())
	}
	reparsed, err := parseYamlDoc(updated)
	if err != nil {
		return err
	}
	*d = *reparsed
	return nil
}

func (d *yamlDoc) DeletePath(dotPath string) bool {
	existing, exists := d.entries[dotPath]
	if !exists {
		return false
	}
	type byteRange struct {
		start int
		end   int
	}
	ranges := []byteRange{{start: existing.lineStart, end: existing.lineEnd}}
	removed := map[string]bool{dotPath: true}

	cur := dotPath
	for {
		dot := strings.LastIndexByte(cur, '.')
		if dot <= 0 {
			break
		}
		parent := cur[:dot]
		pm, ok := d.mappings[parent]
		if !ok || pm.lineEnd <= pm.lineStart {
			break
		}
		prefix := parent + "."
		hasRemaining := false
		for k := range d.entries {
			if !removed[k] && strings.HasPrefix(k, prefix) {
				hasRemaining = true
				break
			}
		}
		if !hasRemaining {
			for k := range d.mappings {
				if !removed[k] && strings.HasPrefix(k, prefix) {
					hasRemaining = true
					break
				}
			}
		}
		if hasRemaining {
			break
		}
		removed[parent] = true
		ranges = append(ranges, byteRange{start: pm.lineStart, end: pm.lineEnd})
		cur = parent
	}

	sort.Slice(ranges, func(i, j int) bool {
		return ranges[i].start > ranges[j].start
	})
	updated := sliceCopy(d.raw)
	for _, r := range ranges {
		updated = spliceBytes(updated, r.start, r.end, nil)
	}
	reparsed, err := parseYamlDoc(updated)
	if err != nil {
		return false
	}
	*d = *reparsed
	return true
}

func (d *yamlDoc) Bytes() []byte { return sliceCopy(d.raw) }

func (d *yamlDoc) toJSONNode() (*JsonNode, error) {
	return buildJSONTreeFromEntries(d.order, d.entries)
}
