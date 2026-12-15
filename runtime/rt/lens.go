package rt

import (
	"bytes"
	"fmt"
	"path"
	"sort"
	"strconv"
	"strings"
	"unicode"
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

// VerbatimDoc provides format-agnostic bidirectional byte-span editing while
// preserving untouched content, comments, key order, and line endings (CRLF/LF).
type VerbatimDoc interface {
	Format() string
	GetPath(dotPath string) (*JsonNode, bool)
	SetPath(dotPath string, rawJSON []byte) error
	DeletePath(dotPath string) bool
	Bytes() []byte
}

// DetectFormat determines the verbatim document format from filePath using
// platform-independent slash normalization. Defaults to "json".
func DetectFormat(filePath string) string {
	norm := strings.ReplaceAll(filePath, "\\", "/")
	base := strings.ToLower(path.Base(norm))
	if base == ".env" || strings.HasPrefix(base, ".env.") || strings.HasSuffix(base, ".env") {
		return "env"
	}
	switch strings.ToLower(path.Ext(base)) {
	case ".toml":
		return "toml"
	case ".yaml", ".yml":
		return "yaml"
	default:
		return "json"
	}
}

// ParseDocument parses raw using the format inferred from filePath.
func ParseDocument(filePath string, raw []byte) (VerbatimDoc, error) {
	return ParseDocumentWithFormat(DetectFormat(filePath), raw)
}

// ParseDocumentWithFormat parses raw using an explicit format ("json", "env", "toml", "yaml").
func ParseDocumentWithFormat(format string, raw []byte) (VerbatimDoc, error) {
	switch strings.ToLower(format) {
	case "json":
		node, err := ParseStrictJSON(raw)
		if err != nil {
			return nil, err
		}
		if node.Kind != JSONObject {
			return nil, fmt.Errorf("root JSON value must be an object")
		}
		return &jsonDocAdapter{root: node}, nil
	case "env":
		return parseEnvDoc(raw)
	case "toml":
		return parseTomlDoc(raw)
	case "yaml", "yml":
		return parseYamlDoc(raw)
	default:
		return nil, fmt.Errorf("unsupported document format %q", format)
	}
}

type jsonNodeExporter interface {
	toJSONNode() (*JsonNode, error)
}

// DocToJSONNode materializes doc as a *JsonNode object tree suitable for
// compiled schema validation callbacks.
func DocToJSONNode(doc VerbatimDoc) (*JsonNode, error) {
	if doc == nil {
		return nil, fmt.Errorf("nil document")
	}
	if exp, ok := doc.(jsonNodeExporter); ok {
		return exp.toJSONNode()
	}
	return nil, fmt.Errorf("document format %q cannot be materialized as JSON tree", doc.Format())
}

// --- JSON adapter ---

type jsonDocAdapter struct {
	root *JsonNode
}

func (j *jsonDocAdapter) Format() string { return "json" }

func (j *jsonDocAdapter) GetPath(dotPath string) (*JsonNode, bool) {
	return j.root.GetPath(dotPath)
}

func (j *jsonDocAdapter) SetPath(dotPath string, rawJSON []byte) error {
	val, err := ParseStrictJSON(rawJSON)
	if err != nil {
		return err
	}
	return j.root.SetPath(dotPath, val)
}

func (j *jsonDocAdapter) DeletePath(dotPath string) bool {
	deleted, err := j.root.DeletePath(dotPath)
	return err == nil && deleted
}

func (j *jsonDocAdapter) Bytes() []byte {
	return j.root.Bytes()
}

func (j *jsonDocAdapter) toJSONNode() (*JsonNode, error) {
	return j.root, nil
}

// --- Shared byte-span helpers ---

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

// --- .env verbatim byte-span lens ---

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

// --- TOML verbatim byte-span lens ---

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

// --- YAML verbatim byte-span lens (strict mapping subset) ---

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
