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

func (k Kind) String() string {
	names := map[Kind]string{
		EOF: "EOF", IDENT: "identifier", INT: "int", FLOAT: "float", STRING: "string",
		INTERP_START: "string interpolation start", INTERP_MID: "string interpolation middle", INTERP_END: "string interpolation end",
		LPAREN: "(", RPAREN: ")", LBRACE: "{", RBRACE: "}", LBRACKET: "[", RBRACKET: "]",
		COMMA: ",", COLON: ":", SEMI: ";", DOT: ".", DOTDOT: "..", AT: "@", QUESTION: "?",
		ARROW: "->", FATARROW: "=>", PIPE: "|", OR: "||", AND: "&&", EQ: "==", NEQ: "!=",
		ASSIGN: "=", LT: "<", LTE: "<=", GT: ">", GTE: ">=", PLUS: "+", MINUS: "-",
		STAR: "*", SLASH: "/", PERCENT: "%", BANG: "!",
	}
	if s, ok := names[k]; ok {
		return s
	}
	return fmt.Sprintf("token(%d)", int(k))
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
	var toks []Token
	for {
		if err := sc.skipWSAndComments(); err != nil {
			return nil, err
		}
		if sc.eof() {
			toks = append(toks, Token{Kind: EOF, Pos: sc.here()})
			return toks, nil
		}
		p := sc.here()
		ch := sc.peek()

		if ch == '"' {
			sc.advance()
			tok, err := sc.scanString(p, true)
			if err != nil {
				return nil, err
			}
			toks = append(toks, tok)
			continue
		}

		if ch == '{' {
			sc.advance()
			if len(sc.interpDepth) > 0 {
				sc.interpDepth[len(sc.interpDepth)-1]++
			}
			toks = append(toks, Token{Kind: LBRACE, Val: "{", Pos: p})
			continue
		}

		if ch == '}' {
			sc.advance()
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

		if ch >= '0' && ch <= '9' {
			tok, err := sc.scanNumber(p)
			if err != nil {
				return nil, err
			}
			toks = append(toks, tok)
			continue
		}

		r, _ := utf8.DecodeRuneInString(sc.src[sc.pos:])
		if unicode.IsLetter(r) || r == '_' {
			start := sc.pos
			for !sc.eof() {
				rr, _ := utf8.DecodeRuneInString(sc.src[sc.pos:])
				if unicode.IsLetter(rr) || unicode.IsDigit(rr) || rr == '_' {
					sc.advanceRune()
				} else {
					break
				}
			}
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

func (sc *scanner) advanceRune() rune {
	r, size := utf8.DecodeRuneInString(sc.src[sc.pos:])
	sc.pos += size
	if r == '\n' {
		sc.line++
		sc.col = 1
	} else {
		sc.col++
	}
	return r
}

func (sc *scanner) skipWSAndComments() error {
	for !sc.eof() {
		ch := sc.peek()
		if ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n' {
			sc.advance()
			continue
		}
		if ch == '/' && sc.peekAt(1) == '/' {
			for !sc.eof() && sc.peek() != '\n' {
				sc.advance()
			}
			continue
		}
		if ch == '/' && sc.peekAt(1) == '*' {
			start := sc.here()
			sc.advance()
			sc.advance()
			closed := false
			for !sc.eof() {
				if sc.peek() == '*' && sc.peekAt(1) == '/' {
					sc.advance()
					sc.advance()
					closed = true
					break
				}
				sc.advanceRune()
			}
			if !closed {
				return &LexError{Pos: start, Msg: "unterminated block comment"}
			}
			continue
		}
		break
	}
	return nil
}

func (sc *scanner) scanString(start ast.Pos, opening bool) (Token, error) {
	var b strings.Builder
	for !sc.eof() {
		ch := sc.peek()
		if ch == '"' {
			sc.advance()
			if opening {
				return Token{Kind: STRING, Val: b.String(), Pos: start}, nil
			}
			return Token{Kind: INTERP_END, Val: b.String(), Pos: start}, nil
		}
		if ch == '\n' {
			return Token{}, &LexError{Pos: sc.here(), Msg: "unterminated string literal"}
		}
		if ch == '$' && sc.peekAt(1) == '{' {
			sc.advance()
			sc.advance()
			sc.interpDepth = append(sc.interpDepth, 0)
			if opening {
				return Token{Kind: INTERP_START, Val: b.String(), Pos: start}, nil
			}
			return Token{Kind: INTERP_MID, Val: b.String(), Pos: start}, nil
		}
		if ch == '\\' {
			sc.advance()
			if sc.eof() {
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
		b.WriteRune(sc.advanceRune())
	}
	return Token{}, &LexError{Pos: start, Msg: "unterminated string literal"}
}

func (sc *scanner) scanNumber(start ast.Pos) (Token, error) {
	begin := sc.pos
	isFloat := false
	for !sc.eof() && sc.peek() >= '0' && sc.peek() <= '9' {
		sc.advance()
	}
	if !sc.eof() && sc.peek() == '.' && sc.peekAt(1) >= '0' && sc.peekAt(1) <= '9' {
		isFloat = true
		sc.advance()
		for !sc.eof() && sc.peek() >= '0' && sc.peek() <= '9' {
			sc.advance()
		}
	}
	raw := sc.src[begin:sc.pos]
	if !sc.eof() {
		r, _ := utf8.DecodeRuneInString(sc.src[sc.pos:])
		if unicode.IsLetter(r) || r == '_' {
			return Token{}, &LexError{Pos: sc.here(), Msg: fmt.Sprintf("unexpected suffix on number %s", raw)}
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
	if !sc.eof() {
		next = sc.peek()
	}
	two := func(k Kind, v string) Token {
		sc.advance()
		return Token{Kind: k, Val: v, Pos: p}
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
			return two(DOTDOT, ".."), nil
		}
		return Token{DOT, ".", p}, nil
	case '-':
		if next == '>' {
			return two(ARROW, "->"), nil
		}
		return Token{MINUS, "-", p}, nil
	case '=':
		if next == '=' {
			return two(EQ, "=="), nil
		}
		if next == '>' {
			return two(FATARROW, "=>"), nil
		}
		return Token{ASSIGN, "=", p}, nil
	case '!':
		if next == '=' {
			return two(NEQ, "!="), nil
		}
		return Token{BANG, "!", p}, nil
	case '<':
		if next == '=' {
			return two(LTE, "<="), nil
		}
		return Token{LT, "<", p}, nil
	case '>':
		if next == '=' {
			return two(GTE, ">="), nil
		}
		return Token{GT, ">", p}, nil
	case '|':
		if next == '|' {
			return two(OR, "||"), nil
		}
		return Token{PIPE, "|", p}, nil
	case '&':
		if next == '&' {
			return two(AND, "&&"), nil
		}
		return Token{}, &LexError{Pos: p, Msg: "single '&' is not supported; Probatio Ire has no raw pointers (use '&&' for logical AND)"}
	default:
		return Token{}, &LexError{Pos: p, Msg: fmt.Sprintf("unexpected character %q", ch)}
	}
}
