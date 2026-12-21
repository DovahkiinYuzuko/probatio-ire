package parser

import (
	"fmt"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/lexer"
)

const maxParseDepth = 256

type parser struct {
	depth          int
	toks           []lexer.Token
	pos            int
	diags          []diag.Diagnostic
	inContractExpr bool
}

// ParseSource lexes and parses one .ire source text.
func ParseSource(file, src string) (*ast.File, []diag.Diagnostic) {
	toks, err := lexer.Lex(file, src)
	if err != nil {
		le, ok := err.(*lexer.LexError)
		d := diag.Diagnostic{
			File:     file,
			Code:     "E_LEX",
			Rule:     "syntax",
			Category: diag.CatCodeFix,
			Message:  err.Error(),
		}
		if ok {
			d.Line = le.Pos.Line
			d.Col = le.Pos.Col
			d.Message = le.Msg
		}
		return nil, []diag.Diagnostic{d}
	}
	p := &parser{toks: toks}
	f := &ast.File{Path: file}
	for p.peek().Kind != lexer.EOF {
		p.skipSemis()
		if p.peek().Kind == lexer.EOF {
			break
		}
		d := p.parseDecl()
		if d != nil {
			f.Decls = append(f.Decls, d)
			if td, ok := d.(*ast.TerminalDecl); ok {
				f.Terminals = append(f.Terminals, td)
			}
		} else {
			p.syncTop()
		}
	}
	return f, p.diags
}

func (p *parser) peek() lexer.Token { return p.toks[p.pos] }

func (p *parser) peekAt(off int) lexer.Token {
	idx := p.pos + off
	if idx >= len(p.toks) {
		return p.toks[len(p.toks)-1]
	}
	return p.toks[idx]
}

func (p *parser) next() lexer.Token {
	t := p.toks[p.pos]
	if p.pos < len(p.toks)-1 {
		p.pos++
	}
	return t
}

func (p *parser) match(k lexer.Kind) bool {
	if p.peek().Kind == k {
		p.next()
		return true
	}
	return false
}

func (p *parser) matchKw(kw string) bool {
	if p.peek().Kind == lexer.IDENT && p.peek().Val == kw {
		p.next()
		return true
	}
	return false
}

func (p *parser) isKw(kw string) bool {
	return p.peek().Kind == lexer.IDENT && p.peek().Val == kw
}

func (p *parser) skipSemis() {
	for p.peek().Kind == lexer.SEMI {
		p.next()
	}
}

func (p *parser) expect(k lexer.Kind) (lexer.Token, bool) {
	t := p.peek()
	if t.Kind != k {
		p.errorAt(t.Pos, "expected %s, got %s (%q)", k.String(), t.Kind.String(), t.Val)
		return t, false
	}
	return p.next(), true
}

func (p *parser) expectIdent() (lexer.Token, bool) {
	t := p.peek()
	if t.Kind != lexer.IDENT {
		p.errorAt(t.Pos, "expected identifier, got %s (%q)", t.Kind.String(), t.Val)
		return t, false
	}
	return p.next(), true
}

func (p *parser) errorAt(pos ast.Pos, format string, args ...any) {
	p.diags = append(p.diags, diag.Diagnostic{
		File:     pos.File,
		Line:     pos.Line,
		Col:      pos.Col,
		Code:     "E_PARSE",
		Rule:     "syntax",
		Category: diag.CatCodeFix,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (p *parser) syncTop() {
	p.next()
	for p.peek().Kind != lexer.EOF {
		if p.peek().Kind == lexer.IDENT {
			switch p.peek().Val {
			case "type", "tag", "terminal", "invariant", "struct", "schema", "const", "extern", "fn", "flow", "entry":
				return
			}
		}
		p.next()
	}
}

func (p *parser) syncStmt() {
	for p.peek().Kind != lexer.EOF && p.peek().Kind != lexer.RBRACE {
		if p.peek().Kind == lexer.SEMI {
			p.next()
			return
		}
		if p.peek().Kind == lexer.IDENT {
			switch p.peek().Val {
			case "let", "var", "return", "emit", "if", "for", "while", "break", "continue":
				return
			}
		}
		p.next()
	}
}
