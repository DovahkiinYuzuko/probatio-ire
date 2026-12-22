package rt

import (
	"bytes"
	"fmt"
	"math"
	"strconv"
	"strings"
	"unicode/utf16"
	"unicode/utf8"
)

type JSONKind int

const (
	JSONNull JSONKind = iota
	JSONBool
	JSONNumber
	JSONString
	JSONArray
	JSONObject
)

// JSONField preserves object member order.
type JSONField struct {
	Key  string
	Node *JsonNode
}

// JsonNode is a strict RFC 8259 JSON node preserving verbatim Raw bytes for all
// untouched subtrees (avoiding float64 precision loss on >2^53 integers).
// Raw slices produced by ParseStrictJSON share an internal read-only backing
// buffer with cap == len (3-index slice) so parsing is O(N).
type JsonNode struct {
	Kind   JSONKind
	Raw    []byte
	Dirty  bool
	Bool   bool
	Str    string
	Elems  []*JsonNode
	Fields []JSONField
	Index  map[string]int

	rawSrc   *[]byte
	rawStart int
	rawEnd   int
}

func NewEmptyObject() *JsonNode {
	return &JsonNode{
		Kind:  JSONObject,
		Dirty: true,
		Index: make(map[string]int),
	}
}

// Clone returns a deep copy of n so callers cannot mutate internal tree state.
// When n owns a parsed raw span, Clone allocates a single compact backing buffer
// for the subtree (O(N) bytes and no parent-buffer pinning).
func (n *JsonNode) Clone() *JsonNode {
	if n == nil {
		return nil
	}
	if n.rawSrc != nil && n.rawEnd >= n.rawStart && n.rawEnd <= len(*n.rawSrc) && len(n.Raw) == n.rawEnd-n.rawStart {
		if len(n.Raw) == 0 || &n.Raw[0] == &(*n.rawSrc)[n.rawStart] {
			subBuf := sliceCopy(n.Raw)
			newBox := &subBuf
			return n.cloneWithBuf(n.rawSrc, newBox, n.rawStart)
		}
	}
	return n.cloneFallback()
}

func (n *JsonNode) cloneWithBuf(oldSrc, newBox *[]byte, baseOff int) *JsonNode {
	if n == nil {
		return nil
	}
	cp := &JsonNode{
		Kind:  n.Kind,
		Dirty: n.Dirty,
		Bool:  n.Bool,
		Str:   n.Str,
	}
	if n.rawSrc == oldSrc && n.rawStart >= baseOff && n.rawEnd <= baseOff+len(*newBox) && len(n.Raw) == n.rawEnd-n.rawStart &&
		(len(n.Raw) == 0 || &n.Raw[0] == &(*oldSrc)[n.rawStart]) {
		relStart := n.rawStart - baseOff
		relEnd := n.rawEnd - baseOff
		cp.Raw = (*newBox)[relStart:relEnd:relEnd]
		cp.rawSrc = newBox
		cp.rawStart = relStart
		cp.rawEnd = relEnd
	} else if n.Raw != nil {
		cp.Raw = sliceCopy(n.Raw)
	}
	if n.Elems != nil {
		cp.Elems = make([]*JsonNode, len(n.Elems))
		for i, el := range n.Elems {
			if el != nil {
				cp.Elems[i] = el.cloneWithBuf(oldSrc, newBox, baseOff)
			}
		}
	}
	if n.Fields != nil {
		cp.Fields = make([]JSONField, len(n.Fields))
		for i, f := range n.Fields {
			var child *JsonNode
			if f.Node != nil {
				child = f.Node.cloneWithBuf(oldSrc, newBox, baseOff)
			}
			cp.Fields[i] = JSONField{Key: f.Key, Node: child}
		}
	}
	if n.Index != nil {
		cp.Index = make(map[string]int, len(n.Index))
		for k, v := range n.Index {
			cp.Index[k] = v
		}
	}
	return cp
}

func (n *JsonNode) cloneFallback() *JsonNode {
	cp := &JsonNode{
		Kind:  n.Kind,
		Raw:   sliceCopy(n.Raw),
		Dirty: n.Dirty,
		Bool:  n.Bool,
		Str:   n.Str,
	}
	if n.Elems != nil {
		cp.Elems = make([]*JsonNode, len(n.Elems))
		for i, el := range n.Elems {
			cp.Elems[i] = el.Clone()
		}
	}
	if n.Fields != nil {
		cp.Fields = make([]JSONField, len(n.Fields))
		for i, f := range n.Fields {
			cp.Fields[i] = JSONField{Key: f.Key, Node: f.Node.Clone()}
		}
	}
	if n.Index != nil {
		cp.Index = make(map[string]int, len(n.Index))
		for k, v := range n.Index {
			cp.Index[k] = v
		}
	}
	return cp
}

// ParseStrictJSON parses RFC 8259 JSON, rejecting duplicate object keys,
// unescaped control characters, leading number zeros, and trailing content.
func ParseStrictJSON(data []byte) (*JsonNode, error) {
	buf := sliceCopy(data)
	srcBox := &buf
	p := &jsonParser{data: buf, srcBox: srcBox}
	p.skipWS()
	node, err := p.parseValue()
	if err != nil {
		return nil, err
	}
	p.skipWS()
	if p.pos != len(p.data) {
		return nil, fmt.Errorf("unexpected trailing byte %q at offset %d", p.data[p.pos], p.pos)
	}
	return node, nil
}

// Bytes returns a copy of the exact original raw bytes if untouched, or compact JSON if dirty.
func (n *JsonNode) Bytes() []byte {
	if n == nil {
		return nil
	}
	if !n.Dirty && len(n.Raw) > 0 {
		return sliceCopy(n.Raw)
	}
	var b bytes.Buffer
	n.writePretty(&b, 0, false)
	return b.Bytes()
}

// FormatPretty serializes n cleanly while emitting untouched subtrees verbatim.
func (n *JsonNode) FormatPretty() []byte {
	if n == nil {
		return nil
	}
	var b bytes.Buffer
	n.writePretty(&b, 0, true)
	b.WriteByte('\n')
	return b.Bytes()
}

func (n *JsonNode) writePretty(b *bytes.Buffer, depth int, pretty bool) {
	if n == nil {
		b.WriteString("null")
		return
	}
	if !n.Dirty && len(n.Raw) > 0 {
		b.Write(n.Raw)
		return
	}
	switch n.Kind {
	case JSONObject:
		if len(n.Fields) == 0 {
			b.WriteString("{}")
			return
		}
		b.WriteByte('{')
		for i, f := range n.Fields {
			if i > 0 {
				b.WriteByte(',')
			}
			if pretty {
				b.WriteByte('\n')
				writeIndent(b, depth+1)
			}
			writeJSONString(b, f.Key)
			if pretty {
				b.WriteString(": ")
			} else {
				b.WriteByte(':')
			}
			if f.Node == nil {
				b.WriteString("null")
			} else {
				f.Node.writePretty(b, depth+1, pretty)
			}
		}
		if pretty {
			b.WriteByte('\n')
			writeIndent(b, depth)
		}
		b.WriteByte('}')
	case JSONArray:
		if len(n.Elems) == 0 {
			b.WriteString("[]")
			return
		}
		b.WriteByte('[')
		for i, el := range n.Elems {
			if i > 0 {
				b.WriteByte(',')
				if pretty {
					b.WriteByte(' ')
				}
			}
			if el == nil {
				b.WriteString("null")
			} else {
				el.writePretty(b, depth+1, pretty)
			}
		}
		b.WriteByte(']')
	default:
		b.Write(n.Raw)
	}
}

func writeIndent(b *bytes.Buffer, depth int) {
	for i := 0; i < depth; i++ {
		b.WriteString("  ")
	}
}

// ValidateDotPath rejects empty keys or empty segments like ".a" or "a..b".
func ValidateDotPath(dotKey string) ([]string, error) {
	if dotKey == "" {
		return nil, fmt.Errorf("JSON key path must not be empty")
	}
	if !utf8.ValidString(dotKey) {
		return nil, fmt.Errorf("JSON key path must be valid UTF-8")
	}
	parts := strings.Split(dotKey, ".")
	for _, p := range parts {
		if p == "" {
			return nil, fmt.Errorf("invalid JSON key path %q (empty segment)", dotKey)
		}
	}
	return parts, nil
}

// GetPath performs case-sensitive exact dot-path lookup.
func (n *JsonNode) GetPath(dotKey string) (*JsonNode, bool) {
	parts, err := ValidateDotPath(dotKey)
	if err != nil {
		return nil, false
	}
	cur := n
	for _, p := range parts {
		if cur == nil || cur.Kind != JSONObject {
			return nil, false
		}
		idx, ok := cur.Index[p]
		if !ok {
			return nil, false
		}
		cur = cur.Fields[idx].Node
	}
	return cur, true
}

// SetPath replaces or inserts the node at dotKey, marking only ancestor objects
// dirty so every sibling subtree retains its exact original Raw bytes.
func (n *JsonNode) SetPath(dotKey string, val *JsonNode) error {
	parts, err := ValidateDotPath(dotKey)
	if err != nil {
		return err
	}
	if n == nil || n.Kind != JSONObject {
		return fmt.Errorf("JSON root must be an object")
	}
	if val == nil {
		return fmt.Errorf("JSON value node must not be nil")
	}
	if len(parts) > maxJSONDepth || len(parts)+jsonContainerDepth(val, maxJSONDepth-len(parts)) > maxJSONDepth {
		return fmt.Errorf("JSON nesting depth exceeds maximum (%d)", maxJSONDepth)
	}
	probe := n
	for _, p := range parts[:len(parts)-1] {
		idx, ok := probe.Index[p]
		if !ok {
			break
		}
		child := probe.Fields[idx].Node
		if child == nil || child.Kind != JSONObject {
			return fmt.Errorf("cannot descend through non-object segment %q in %q", p, dotKey)
		}
		probe = child
	}
	cur := n
	for _, p := range parts[:len(parts)-1] {
		cur.Dirty = true
		if cur.Index == nil {
			cur.Index = make(map[string]int)
		}
		idx, ok := cur.Index[p]
		if !ok {
			child := NewEmptyObject()
			cur.Index[p] = len(cur.Fields)
			cur.Fields = append(cur.Fields, JSONField{Key: p, Node: child})
			cur = child
			continue
		}
		cur = cur.Fields[idx].Node
	}
	leaf := parts[len(parts)-1]
	cur.Dirty = true
	if cur.Index == nil {
		cur.Index = make(map[string]int)
	}
	if idx, ok := cur.Index[leaf]; ok {
		cur.Fields[idx].Node = val
	} else {
		cur.Index[leaf] = len(cur.Fields)
		cur.Fields = append(cur.Fields, JSONField{Key: leaf, Node: val})
	}
	return nil
}

func jsonContainerDepth(n *JsonNode, limit int) int {
	if n == nil || (n.Kind != JSONObject && n.Kind != JSONArray) {
		return 0
	}
	if limit <= 0 {
		return 1
	}
	maxChild := 0
	switch n.Kind {
	case JSONObject:
		for _, f := range n.Fields {
			d := jsonContainerDepth(f.Node, limit-1)
			if d > maxChild {
				maxChild = d
				if 1+maxChild > limit {
					return 1 + maxChild
				}
			}
		}
	case JSONArray:
		for _, el := range n.Elems {
			d := jsonContainerDepth(el, limit-1)
			if d > maxChild {
				maxChild = d
				if 1+maxChild > limit {
					return 1 + maxChild
				}
			}
		}
	}
	return 1 + maxChild
}

// DeletePath removes the leaf at dotKey, returning true if it existed.
func (n *JsonNode) DeletePath(dotKey string) (bool, error) {
	parts, err := ValidateDotPath(dotKey)
	if err != nil {
		return false, err
	}
	var chain []*JsonNode
	cur := n
	for _, p := range parts[:len(parts)-1] {
		if cur == nil || cur.Kind != JSONObject {
			return false, nil
		}
		idx, ok := cur.Index[p]
		if !ok {
			return false, nil
		}
		chain = append(chain, cur)
		cur = cur.Fields[idx].Node
	}
	if cur == nil || cur.Kind != JSONObject {
		return false, nil
	}
	leaf := parts[len(parts)-1]
	idx, ok := cur.Index[leaf]
	if !ok {
		return false, nil
	}
	cur.Fields = append(cur.Fields[:idx], cur.Fields[idx+1:]...)
	cur.Index = make(map[string]int, len(cur.Fields))
	for i, f := range cur.Fields {
		cur.Index[f.Key] = i
	}
	cur.Dirty = true
	for _, anc := range chain {
		anc.Dirty = true
	}
	return true, nil
}

const jsonHex = "0123456789abcdef"

func appendJSONString(dst []byte, s string) []byte {
	dst = append(dst, '"')
	start := 0
	for i := 0; i < len(s); {
		b := s[i]
		if b < utf8.RuneSelf {
			if b >= 0x20 && b != '\\' && b != '"' {
				i++
				continue
			}
			if start < i {
				dst = append(dst, s[start:i]...)
			}
			switch b {
			case '\\', '"':
				dst = append(dst, '\\', b)
			case '\b':
				dst = append(dst, '\\', 'b')
			case '\f':
				dst = append(dst, '\\', 'f')
			case '\n':
				dst = append(dst, '\\', 'n')
			case '\r':
				dst = append(dst, '\\', 'r')
			case '\t':
				dst = append(dst, '\\', 't')
			default:
				dst = append(dst, '\\', 'u', '0', '0', jsonHex[b>>4], jsonHex[b&0xF])
			}
			i++
			start = i
			continue
		}
		c, size := utf8.DecodeRuneInString(s[i:])
		if c == utf8.RuneError && size == 1 {
			if start < i {
				dst = append(dst, s[start:i]...)
			}
			dst = utf8.AppendRune(dst, utf8.RuneError)
			i++
			start = i
			continue
		}
		if c == '\u2028' || c == '\u2029' {
			if start < i {
				dst = append(dst, s[start:i]...)
			}
			dst = append(dst, '\\', 'u', '2', '0', '2', jsonHex[c&0xF])
			i += size
			start = i
			continue
		}
		i += size
	}
	if start < len(s) {
		dst = append(dst, s[start:]...)
	}
	dst = append(dst, '"')
	return dst
}

func writeJSONString(b *bytes.Buffer, s string) {
	b.WriteByte('"')
	start := 0
	for i := 0; i < len(s); {
		c := s[i]
		if c < utf8.RuneSelf {
			if c >= 0x20 && c != '\\' && c != '"' {
				i++
				continue
			}
			if start < i {
				b.WriteString(s[start:i])
			}
			switch c {
			case '\\', '"':
				b.WriteByte('\\')
				b.WriteByte(c)
			case '\b':
				b.WriteString(`\b`)
			case '\f':
				b.WriteString(`\f`)
			case '\n':
				b.WriteString(`\n`)
			case '\r':
				b.WriteString(`\r`)
			case '\t':
				b.WriteString(`\t`)
			default:
				b.WriteString(`\u00`)
				b.WriteByte(jsonHex[c>>4])
				b.WriteByte(jsonHex[c&0xF])
			}
			i++
			start = i
			continue
		}
		r, size := utf8.DecodeRuneInString(s[i:])
		if r == utf8.RuneError && size == 1 {
			if start < i {
				b.WriteString(s[start:i])
			}
			b.WriteRune(utf8.RuneError)
			i++
			start = i
			continue
		}
		if r == '\u2028' || r == '\u2029' {
			if start < i {
				b.WriteString(s[start:i])
			}
			b.WriteString(`\u202`)
			b.WriteByte(jsonHex[r&0xF])
			i += size
			start = i
			continue
		}
		i += size
	}
	if start < len(s) {
		b.WriteString(s[start:])
	}
	b.WriteByte('"')
}

// EncodeJSONString emits RFC 8259 string JSON without escaping <, >, &.
func EncodeJSONString(s string) []byte {
	return appendJSONString(make([]byte, 0, len(s)+2), s)
}

// EncodeJSONFloat rejects NaN/Inf by panicking with a descriptive error.
func EncodeJSONFloat(f float64) []byte {
	if math.IsNaN(f) || math.IsInf(f, 0) {
		panic(fmt.Sprintf("probatio-ire runtime error: non-finite float %v cannot be encoded as JSON", f))
	}
	return []byte(strconv.FormatFloat(f, 'g', -1, 64))
}

// --- RFC 8259 strict parser ---

const maxJSONDepth = 512

type jsonParser struct {
	data   []byte
	srcBox *[]byte
	pos    int
	depth  int
}

func (p *jsonParser) assignRaw(node *JsonNode, start, end int) {
	node.Raw = p.data[start:end:end]
	node.rawSrc = p.srcBox
	node.rawStart = start
	node.rawEnd = end
}

func (p *jsonParser) skipWS() {
	for p.pos < len(p.data) {
		switch p.data[p.pos] {
		case ' ', '\t', '\r', '\n':
			p.pos++
		default:
			return
		}
	}
}

func (p *jsonParser) parseValue() (*JsonNode, error) {
	if p.pos >= len(p.data) {
		return nil, fmt.Errorf("unexpected end of JSON input")
	}
	switch p.data[p.pos] {
	case '{':
		return p.parseObject()
	case '[':
		return p.parseArray()
	case '"':
		start := p.pos
		s, err := p.parseString()
		if err != nil {
			return nil, err
		}
		node := &JsonNode{Kind: JSONString, Str: s}
		p.assignRaw(node, start, p.pos)
		return node, nil
	case 't':
		if len(p.data)-p.pos >= 4 && p.data[p.pos+1] == 'r' && p.data[p.pos+2] == 'u' && p.data[p.pos+3] == 'e' {
			start := p.pos
			p.pos += 4
			node := &JsonNode{Kind: JSONBool, Bool: true}
			p.assignRaw(node, start, p.pos)
			return node, nil
		}
		return nil, fmt.Errorf("invalid literal at offset %d", p.pos)
	case 'f':
		if len(p.data)-p.pos >= 5 && p.data[p.pos+1] == 'a' && p.data[p.pos+2] == 'l' && p.data[p.pos+3] == 's' && p.data[p.pos+4] == 'e' {
			start := p.pos
			p.pos += 5
			node := &JsonNode{Kind: JSONBool, Bool: false}
			p.assignRaw(node, start, p.pos)
			return node, nil
		}
		return nil, fmt.Errorf("invalid literal at offset %d", p.pos)
	case 'n':
		if len(p.data)-p.pos >= 4 && p.data[p.pos+1] == 'u' && p.data[p.pos+2] == 'l' && p.data[p.pos+3] == 'l' {
			start := p.pos
			p.pos += 4
			node := &JsonNode{Kind: JSONNull}
			p.assignRaw(node, start, p.pos)
			return node, nil
		}
		return nil, fmt.Errorf("invalid literal at offset %d", p.pos)
	default:
		if p.data[p.pos] == '-' || (p.data[p.pos] >= '0' && p.data[p.pos] <= '9') {
			return p.parseNumber()
		}
		return nil, fmt.Errorf("unexpected byte %q at offset %d", p.data[p.pos], p.pos)
	}
}

func (p *jsonParser) parseObject() (*JsonNode, error) {
	p.depth++
	if p.depth > maxJSONDepth {
		return nil, fmt.Errorf("JSON nesting depth exceeds %d at offset %d", maxJSONDepth, p.pos)
	}
	defer func() { p.depth-- }()
	start := p.pos
	p.pos++ // '{'
	p.skipWS()
	node := &JsonNode{Kind: JSONObject, Index: make(map[string]int)}
	if p.pos < len(p.data) && p.data[p.pos] == '}' {
		p.pos++
		p.assignRaw(node, start, p.pos)
		return node, nil
	}
	for {
		p.skipWS()
		if p.pos >= len(p.data) || p.data[p.pos] != '"' {
			return nil, fmt.Errorf("expected object key string at offset %d", p.pos)
		}
		keyOff := p.pos
		key, err := p.parseString()
		if err != nil {
			return nil, err
		}
		if _, dup := node.Index[key]; dup {
			return nil, fmt.Errorf("duplicate JSON key %q at offset %d", key, keyOff)
		}
		p.skipWS()
		if p.pos >= len(p.data) || p.data[p.pos] != ':' {
			return nil, fmt.Errorf("expected ':' after key %q at offset %d", key, p.pos)
		}
		p.pos++
		p.skipWS()
		val, err := p.parseValue()
		if err != nil {
			return nil, err
		}
		node.Index[key] = len(node.Fields)
		node.Fields = append(node.Fields, JSONField{Key: key, Node: val})
		p.skipWS()
		if p.pos >= len(p.data) {
			return nil, fmt.Errorf("unterminated JSON object starting at offset %d", start)
		}
		if p.data[p.pos] == ',' {
			p.pos++
			continue
		}
		if p.data[p.pos] == '}' {
			p.pos++
			p.assignRaw(node, start, p.pos)
			return node, nil
		}
		return nil, fmt.Errorf("expected ',' or '}' at offset %d", p.pos)
	}
}

func (p *jsonParser) parseArray() (*JsonNode, error) {
	p.depth++
	if p.depth > maxJSONDepth {
		return nil, fmt.Errorf("JSON nesting depth exceeds %d at offset %d", maxJSONDepth, p.pos)
	}
	defer func() { p.depth-- }()
	start := p.pos
	p.pos++ // '['
	p.skipWS()
	node := &JsonNode{Kind: JSONArray}
	if p.pos < len(p.data) && p.data[p.pos] == ']' {
		p.pos++
		p.assignRaw(node, start, p.pos)
		return node, nil
	}
	for {
		p.skipWS()
		el, err := p.parseValue()
		if err != nil {
			return nil, err
		}
		node.Elems = append(node.Elems, el)
		p.skipWS()
		if p.pos >= len(p.data) {
			return nil, fmt.Errorf("unterminated JSON array starting at offset %d", start)
		}
		if p.data[p.pos] == ',' {
			p.pos++
			continue
		}
		if p.data[p.pos] == ']' {
			p.pos++
			p.assignRaw(node, start, p.pos)
			return node, nil
		}
		return nil, fmt.Errorf("expected ',' or ']' at offset %d", p.pos)
	}
}

func (p *jsonParser) parseString() (string, error) {
	start := p.pos
	p.pos++ // opening '"'
	contentStart := p.pos
	useBuilder := false
	var b strings.Builder

	for p.pos < len(p.data) {
		c := p.data[p.pos]
		if c == '"' {
			end := p.pos
			p.pos++
			if !useBuilder {
				return string(p.data[contentStart:end]), nil
			}
			return b.String(), nil
		}
		if c < 0x20 {
			return "", fmt.Errorf("unescaped control byte 0x%02x in string at offset %d", c, p.pos)
		}
		if c == '\\' {
			if !useBuilder {
				useBuilder = true
				b.Grow(p.pos - contentStart + 16)
				b.Write(p.data[contentStart:p.pos])
			}
			p.pos++
			if p.pos >= len(p.data) {
				return "", fmt.Errorf("unterminated escape in string at offset %d", start)
			}
			esc := p.data[p.pos]
			p.pos++
			switch esc {
			case '"', '\\', '/':
				b.WriteByte(esc)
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
			case 'u':
				r1, err := p.parseHex4()
				if err != nil {
					return "", err
				}
				if utf16.IsSurrogate(r1) {
					if r1 >= 0xD800 && r1 <= 0xDBFF && p.pos+6 <= len(p.data) && p.data[p.pos] == '\\' && p.data[p.pos+1] == 'u' {
						p.pos += 2
						r2, err := p.parseHex4()
						if err != nil {
							return "", err
						}
						if r2 < 0xDC00 || r2 > 0xDFFF {
							return "", fmt.Errorf("invalid UTF-16 low surrogate at offset %d", p.pos)
						}
						b.WriteRune(utf16.DecodeRune(r1, r2))
					} else {
						return "", fmt.Errorf("unpaired UTF-16 surrogate at offset %d", p.pos)
					}
				} else {
					b.WriteRune(r1)
				}
			default:
				return "", fmt.Errorf("invalid escape \\%c at offset %d", esc, p.pos-1)
			}
			continue
		}
		if c < utf8.RuneSelf {
			if useBuilder {
				b.WriteByte(c)
			}
			p.pos++
			continue
		}
		r, size := utf8.DecodeRune(p.data[p.pos:])
		if r == utf8.RuneError && size == 1 {
			return "", fmt.Errorf("invalid UTF-8 byte at offset %d", p.pos)
		}
		if useBuilder {
			b.Write(p.data[p.pos : p.pos+size])
		}
		p.pos += size
	}
	return "", fmt.Errorf("unterminated JSON string starting at offset %d", start)
}

func (p *jsonParser) parseHex4() (rune, error) {
	if p.pos+4 > len(p.data) {
		return 0, fmt.Errorf("truncated \\u escape at offset %d", p.pos)
	}
	var v rune
	for i := 0; i < 4; i++ {
		c := p.data[p.pos+i]
		var d rune
		switch {
		case c >= '0' && c <= '9':
			d = rune(c - '0')
		case c >= 'a' && c <= 'f':
			d = rune(c-'a') + 10
		case c >= 'A' && c <= 'F':
			d = rune(c-'A') + 10
		default:
			return 0, fmt.Errorf("invalid \\u escape %q at offset %d", string(p.data[p.pos:p.pos+4]), p.pos)
		}
		v = (v << 4) | d
	}
	p.pos += 4
	return v, nil
}

func (p *jsonParser) parseNumber() (*JsonNode, error) {
	start := p.pos
	if p.data[p.pos] == '-' {
		p.pos++
	}
	if p.pos >= len(p.data) {
		return nil, fmt.Errorf("invalid JSON number at offset %d", start)
	}
	if p.data[p.pos] == '0' {
		p.pos++
		if p.pos < len(p.data) && p.data[p.pos] >= '0' && p.data[p.pos] <= '9' {
			return nil, fmt.Errorf("leading zero in JSON number at offset %d", start)
		}
	} else if p.data[p.pos] >= '1' && p.data[p.pos] <= '9' {
		for p.pos < len(p.data) && p.data[p.pos] >= '0' && p.data[p.pos] <= '9' {
			p.pos++
		}
	} else {
		return nil, fmt.Errorf("invalid JSON number at offset %d", start)
	}
	if p.pos < len(p.data) && p.data[p.pos] == '.' {
		p.pos++
		if p.pos >= len(p.data) || p.data[p.pos] < '0' || p.data[p.pos] > '9' {
			return nil, fmt.Errorf("missing fraction digits in JSON number at offset %d", start)
		}
		for p.pos < len(p.data) && p.data[p.pos] >= '0' && p.data[p.pos] <= '9' {
			p.pos++
		}
	}
	if p.pos < len(p.data) && (p.data[p.pos] == 'e' || p.data[p.pos] == 'E') {
		p.pos++
		if p.pos < len(p.data) && (p.data[p.pos] == '+' || p.data[p.pos] == '-') {
			p.pos++
		}
		if p.pos >= len(p.data) || p.data[p.pos] < '0' || p.data[p.pos] > '9' {
			return nil, fmt.Errorf("missing exponent digits in JSON number at offset %d", start)
		}
		for p.pos < len(p.data) && p.data[p.pos] >= '0' && p.data[p.pos] <= '9' {
			p.pos++
		}
	}
	node := &JsonNode{Kind: JSONNumber}
	p.assignRaw(node, start, p.pos)
	return node, nil
}

func sliceCopy(b []byte) []byte {
	cp := make([]byte, len(b))
	copy(cp, b)
	return cp
}
