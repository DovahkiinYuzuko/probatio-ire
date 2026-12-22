package lexer

import (
	"fmt"
	"strings"
	"unicode"
	"unicode/utf8"

	"probatio-ire/internal/ast"
)

type Kind int

const (
	EOF Kind = iota
	IDENT
	INT
	FLOAT
	STRING
	INTERP_START // text before first ${
	INTERP_MID   // text between } and next ${
	INTERP_END   // text between last } and closing "

	// Punctuation / operators
	LPAREN
	RPAREN
	LBRACE
	RBRACE
	LBRACKET
	RBRACKET
	COMMA
	COLON
	SEMI
	DOT
	DOTDOT
	AT
	QUESTION
	ARROW    // ->
	FATARROW // =>
	PIPE     // |
	OR       // ||
	AND      // &&
	EQ       // ==
	NEQ      // !=
	ASSIGN   // =
	LT       // <
	LTE      // <=
	GT       // >
	GTE      // >=
	PLUS     // +
	MINUS    // -
	STAR     // *
	SLASH    // /
	PERCENT  // %
	BANG     // !
)

type Token struct {
	Kind Kind
	Val  string
	Pos  ast.Pos
}

var kindNames = [...]string{
	EOF:          "EOF",
	IDENT:        "identifier",
	INT:          "int",
	FLOAT:        "float",
	STRING:       "string",
	INTERP_START: "string interpolation start",
	INTERP_MID:   "string interpolation middle",
	INTERP_END:   "string interpolation end",
	LPAREN:       "(",
	RPAREN:       ")",
	LBRACE:       "{",
	RBRACE:       "}",
	LBRACKET:     "[",
	RBRACKET:     "]",
	COMMA:        ",",
	COLON:        ":",
	SEMI:         ";",
	DOT:          ".",
	DOTDOT:       "..",
	AT:           "@",
	QUESTION:     "?",
	ARROW:        "->",
	FATARROW:     "=>",
	PIPE:         "|",
	OR:           "||",
	AND:          "&&",
	EQ:           "==",
	NEQ:          "!=",
	ASSIGN:       "=",
	LT:           "<",
	LTE:          "<=",
	GT:           ">",
	GTE:          ">=",
	PLUS:         "+",
	MINUS:        "-",
	STAR:         "*",
	SLASH:        "/",
	PERCENT:      "%",
	BANG:         "!",
}

func (k Kind) String() string {
	if int(k) >= 0 && int(k) < len(kindNames) {
		if s := kindNames[k]; s != "" {
			return s
		}
	}
	return fmt.Sprintf("token(%d)", int(k))
}

const (
	ccWS uint8 = 1 << iota
	ccDigit
	ccIdentStart
	ccIdentCont
)

var (
	charClass      [256]uint8
	singleCharKind [128]Kind
	singleCharText [128]string
)

func init() {
	charClass[' '] |= ccWS
	charClass['\t'] |= ccWS
	charClass['\r'] |= ccWS
	charClass['\n'] |= ccWS
	for c := '0'; c <= '9'; c++ {
		charClass[c] |= ccDigit | ccIdentCont
	}
	for c := 'a'; c <= 'z'; c++ {
		charClass[c] |= ccIdentStart | ccIdentCont
	}
	for c := 'A'; c <= 'Z'; c++ {
		charClass[c] |= ccIdentStart | ccIdentCont
	}
	charClass['_'] |= ccIdentStart | ccIdentCont

	singles := []struct {
		ch byte
		k  Kind
		s  string
	}{
		{'(', LPAREN, "("},
		{')', RPAREN, ")"},
		{'[', LBRACKET, "["},
		{']', RBRACKET, "]"},
		{',', COMMA, ","},
		{':', COLON, ":"},
		{';', SEMI, ";"},
		{'@', AT, "@"},
		{'?', QUESTION, "?"},
		{'+', PLUS, "+"},
		{'*', STAR, "*"},
		{'/', SLASH, "/"},
		{'%', PERCENT, "%"},
	}
	for _, s := range singles {
		singleCharKind[s.ch] = s.k
		singleCharText[s.ch] = s.s
	}
}

type LexError struct {
	Pos ast.Pos
	Msg string
}

func (e *LexError) Error() string {
	return fmt.Sprintf("%s:%d:%d: %s", e.Pos.File, e.Pos.Line, e.Pos.Col, e.Msg)
}

type scanner struct {
	file        string
	src         string
	pos         int
	line        int
	col         int
	interpDepth []int // brace nesting depth inside each active ${ ... }
}

// Lex tokenizes a .ire source string with exact 1-based positions and ${...} interpolation.
func Lex(file, src string) ([]Token, error) {
	sc := &scanner{file: file, src: src, line: 1, col: 1}
	toks := make([]Token, 0, len(src)/4+1)
	for {
		if err := sc.skipWSAndComments(); err != nil {
			return nil, err
		}
		if sc.pos >= len(sc.src) {
			toks = append(toks, Token{Kind: EOF, Pos: sc.here()})
			return toks, nil
		}
		p := sc.here()
		ch := sc.src[sc.pos]

		if ch < utf8.RuneSelf {
			if charClass[ch]&ccIdentStart != 0 {
				toks = append(toks, sc.scanIdentASCII(p))
				continue
			}
			if charClass[ch]&ccDigit != 0 {
				tok, err := sc.scanNumber(p)
				if err != nil {
					return nil, err
				}
				toks = append(toks, tok)
				continue
			}
			if k := singleCharKind[ch]; k != 0 {
				sc.pos++
				sc.col++
				toks = append(toks, Token{Kind: k, Val: singleCharText[ch], Pos: p})
				continue
			}
			switch ch {
			case '"':
				sc.pos++
				sc.col++
				tok, err := sc.scanString(p, true)
				if err != nil {
					return nil, err
				}
				toks = append(toks, tok)
				continue
			case '{':
				sc.pos++
				sc.col++
				if len(sc.interpDepth) > 0 {
					sc.interpDepth[len(sc.interpDepth)-1]++
				}
				toks = append(toks, Token{Kind: LBRACE, Val: "{", Pos: p})
				continue
			case '}':
				sc.pos++
				sc.col++
				if len(sc.interpDepth) > 0 {
					top := len(sc.interpDepth) - 1
					if sc.interpDepth[top] == 0 {
						sc.interpDepth = sc.interpDepth[:top]
						tok, err := sc.scanString(p, false)
						if err != nil {
							return nil, err
						}
						toks = append(toks, tok)
						continue
					}
					sc.interpDepth[top]--
				}
				toks = append(toks, Token{Kind: RBRACE, Val: "}", Pos: p})
				continue
			}
			tok, err := sc.scanOp(p)
			if err != nil {
				return nil, err
			}
			toks = append(toks, tok)
			continue
		}

		// Non-ASCII start byte: decode once.
		r, size := utf8.DecodeRuneInString(sc.src[sc.pos:])
		if unicode.IsLetter(r) {
			start := sc.pos
			sc.pos += size
			sc.col++
			sc.scanIdentTail()
			toks = append(toks, Token{Kind: IDENT, Val: sc.src[start:sc.pos], Pos: p})
			continue
		}

		tok, err := sc.scanOp(p)
		if err != nil {
			return nil, err
		}
		toks = append(toks, tok)
	}
}

func (sc *scanner) scanIdentASCII(p ast.Pos) Token {
	start := sc.pos
	src := sc.src
	pos := start + 1
	for pos < len(src) && charClass[src[pos]]&ccIdentCont != 0 {
		pos++
	}
	sc.col += pos - start
	sc.pos = pos
	if pos < len(src) && src[pos] >= utf8.RuneSelf {
		sc.scanIdentTail()
	}
	return Token{Kind: IDENT, Val: src[start:sc.pos], Pos: p}
}

func (sc *scanner) scanIdentTail() {
	src := sc.src
	for sc.pos < len(src) {
		b := src[sc.pos]
		if b < utf8.RuneSelf {
			if charClass[b]&ccIdentCont != 0 {
				sc.pos++
				sc.col++
				continue
			}
			break
		}
		rr, size := utf8.DecodeRuneInString(src[sc.pos:])
		if unicode.IsLetter(rr) || unicode.IsDigit(rr) || rr == '_' {
			sc.pos += size
			sc.col++
		} else {
			break
		}
	}
}

func (sc *scanner) eof() bool     { return sc.pos >= len(sc.src) }
func (sc *scanner) peek() byte    { return sc.src[sc.pos] }
func (sc *scanner) here() ast.Pos { return ast.Pos{File: sc.file, Line: sc.line, Col: sc.col} }

func (sc *scanner) peekAt(offset int) byte {
	idx := sc.pos + offset
	if idx >= len(sc.src) {
		return 0
	}
	return sc.src[idx]
}

func (sc *scanner) advance() byte {
	ch := sc.src[sc.pos]
	sc.pos++
	if ch == '\n' {
		sc.line++
		sc.col = 1
	} else {
		sc.col++
	}
	return ch
}

func (sc *scanner) skipWSAndComments() error {
	src := sc.src
	n := len(src)
	for sc.pos < n {
		ch := src[sc.pos]
		if charClass[ch]&ccWS != 0 {
			for sc.pos < n {
				c := src[sc.pos]
				if c == '\n' {
					sc.pos++
					sc.line++
					sc.col = 1
				} else if charClass[c]&ccWS != 0 {
					sc.pos++
					sc.col++
				} else {
					break
				}
			}
			continue
		}
		if ch == '/' && sc.pos+1 < n {
			next := src[sc.pos+1]
			if next == '/' {
				idx := strings.IndexByte(src[sc.pos:], '\n')
				if idx < 0 {
					sc.col += n - sc.pos
					sc.pos = n
				} else {
					sc.pos += idx + 1
					sc.line++
					sc.col = 1
				}
				continue
			}
			if next == '*' {
				start := sc.here()
				sc.pos += 2
				sc.col += 2
				closed := false
				for sc.pos < n {
					b := src[sc.pos]
					if b == '*' && sc.pos+1 < n && src[sc.pos+1] == '/' {
						sc.pos += 2
						sc.col += 2
						closed = true
						break
					}
					if b < utf8.RuneSelf {
						sc.pos++
						if b == '\n' {
							sc.line++
							sc.col = 1
						} else {
							sc.col++
						}
					} else {
						_, size := utf8.DecodeRuneInString(src[sc.pos:])
						sc.pos += size
						sc.col++
					}
				}
				if !closed {
					return &LexError{Pos: start, Msg: "unterminated block comment"}
				}
				continue
			}
		}
		break
	}
	return nil
}

func (sc *scanner) scanString(start ast.Pos, opening bool) (Token, error) {
	src := sc.src
	n := len(src)
	segStart := sc.pos
	useBuilder := false
	var b strings.Builder

	emit := func(kindOpen, kindCont Kind) Token {
		var val string
		if useBuilder {
			val = b.String()
		} else {
			val = src[segStart:sc.pos]
		}
		if opening {
			return Token{Kind: kindOpen, Val: val, Pos: start}
		}
		return Token{Kind: kindCont, Val: val, Pos: start}
	}

	ensureBuilder := func() {
		if !useBuilder {
			useBuilder = true
			b.WriteString(src[segStart:sc.pos])
		}
	}

	for sc.pos < n {
		ch := src[sc.pos]
		if ch == '"' {
			tok := emit(STRING, INTERP_END)
			sc.pos++
			sc.col++
			return tok, nil
		}
		if ch == '\n' {
			return Token{}, &LexError{Pos: sc.here(), Msg: "unterminated string literal"}
		}
		if ch == '$' && sc.pos+1 < n && src[sc.pos+1] == '{' {
			tok := emit(INTERP_START, INTERP_MID)
			sc.pos += 2
			sc.col += 2
			sc.interpDepth = append(sc.interpDepth, 0)
			return tok, nil
		}
		if ch == '\\' {
			ensureBuilder()
			sc.pos++
			sc.col++
			if sc.pos >= n {
				return Token{}, &LexError{Pos: start, Msg: "unterminated escape sequence"}
			}
			esc := sc.advance()
			switch esc {
			case 'n':
				b.WriteByte('\n')
			case 'r':
				b.WriteByte('\r')
			case 't':
				b.WriteByte('\t')
			case '\\':
				b.WriteByte('\\')
			case '"':
				b.WriteByte('"')
			case '$':
				b.WriteByte('$')
			case '0':
				b.WriteByte(0)
			default:
				return Token{}, &LexError{Pos: sc.here(), Msg: fmt.Sprintf("unknown escape sequence \\%c", esc)}
			}
			continue
		}
		if ch < utf8.RuneSelf {
			if useBuilder {
				b.WriteByte(ch)
			}
			sc.pos++
			sc.col++
			continue
		}
		r, size := utf8.DecodeRuneInString(src[sc.pos:])
		if r == utf8.RuneError && size == 1 {
			ensureBuilder()
			b.WriteRune(utf8.RuneError)
			sc.pos++
			sc.col++
			continue
		}
		if useBuilder {
			b.WriteString(src[sc.pos : sc.pos+size])
		}
		sc.pos += size
		sc.col++
	}
	return Token{}, &LexError{Pos: start, Msg: "unterminated string literal"}
}

func (sc *scanner) scanNumber(start ast.Pos) (Token, error) {
	src := sc.src
	n := len(src)
	begin := sc.pos
	pos := begin
	isFloat := false
	for pos < n && src[pos] >= '0' && src[pos] <= '9' {
		pos++
	}
	if pos+1 < n && src[pos] == '.' && src[pos+1] >= '0' && src[pos+1] <= '9' {
		isFloat = true
		pos++
		for pos < n && src[pos] >= '0' && src[pos] <= '9' {
			pos++
		}
	}
	sc.col += pos - begin
	sc.pos = pos
	raw := src[begin:pos]
	if pos < n {
		next := src[pos]
		if next < utf8.RuneSelf {
			if charClass[next]&ccIdentStart != 0 {
				return Token{}, &LexError{Pos: sc.here(), Msg: fmt.Sprintf("unexpected suffix on number %s", raw)}
			}
		} else {
			r, _ := utf8.DecodeRuneInString(src[pos:])
			if unicode.IsLetter(r) || r == '_' {
				return Token{}, &LexError{Pos: sc.here(), Msg: fmt.Sprintf("unexpected suffix on number %s", raw)}
			}
		}
	}
	if isFloat {
		return Token{Kind: FLOAT, Val: raw, Pos: start}, nil
	}
	return Token{Kind: INT, Val: raw, Pos: start}, nil
}

func (sc *scanner) scanOp(p ast.Pos) (Token, error) {
	ch := sc.advance()
	next := byte(0)
	if sc.pos < len(sc.src) {
		next = sc.src[sc.pos]
	}
	switch ch {
	case '(':
		return Token{LPAREN, "(", p}, nil
	case ')':
		return Token{RPAREN, ")", p}, nil
	case '[':
		return Token{LBRACKET, "[", p}, nil
	case ']':
		return Token{RBRACKET, "]", p}, nil
	case ',':
		return Token{COMMA, ",", p}, nil
	case ':':
		return Token{COLON, ":", p}, nil
	case ';':
		return Token{SEMI, ";", p}, nil
	case '@':
		return Token{AT, "@", p}, nil
	case '?':
		return Token{QUESTION, "?", p}, nil
	case '+':
		return Token{PLUS, "+", p}, nil
	case '*':
		return Token{STAR, "*", p}, nil
	case '/':
		return Token{SLASH, "/", p}, nil
	case '%':
		return Token{PERCENT, "%", p}, nil
	case '.':
		if next == '.' {
			sc.advance()
			return Token{DOTDOT, "..", p}, nil
		}
		return Token{DOT, ".", p}, nil
	case '-':
		if next == '>' {
			sc.advance()
			return Token{ARROW, "->", p}, nil
		}
		return Token{MINUS, "-", p}, nil
	case '=':
		if next == '=' {
			sc.advance()
			return Token{EQ, "==", p}, nil
		}
		if next == '>' {
			sc.advance()
			return Token{FATARROW, "=>", p}, nil
		}
		return Token{ASSIGN, "=", p}, nil
	case '!':
		if next == '=' {
			sc.advance()
			return Token{NEQ, "!=", p}, nil
		}
		return Token{BANG, "!", p}, nil
	case '<':
		if next == '=' {
			sc.advance()
			return Token{LTE, "<=", p}, nil
		}
		return Token{LT, "<", p}, nil
	case '>':
		if next == '=' {
			sc.advance()
			return Token{GTE, ">=", p}, nil
		}
		return Token{GT, ">", p}, nil
	case '|':
		if next == '|' {
			sc.advance()
			return Token{OR, "||", p}, nil
		}
		return Token{PIPE, "|", p}, nil
	case '&':
		if next == '&' {
			sc.advance()
			return Token{AND, "&&", p}, nil
		}
		return Token{}, &LexError{Pos: p, Msg: "single '&' is not supported; Probatio Ire has no raw pointers (use '&&' for logical AND)"}
	default:
		return Token{}, &LexError{Pos: p, Msg: fmt.Sprintf("unexpected character %q", ch)}
	}
}
