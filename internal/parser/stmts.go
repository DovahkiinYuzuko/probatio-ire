package parser

import (
	"probatio-ire/internal/ast"
	"probatio-ire/internal/lexer"
	"strings"
)

func (p *parser) enterDepth(pos ast.Pos) bool {
	p.depth++
	if p.depth > maxParseDepth {
		p.errorAt(pos, "nesting depth exceeds maximum limit (%d)", maxParseDepth)
		return false
	}
	return true
}

func (p *parser) parseBlock() *ast.BlockStmt {
	if !p.enterDepth(p.peek().Pos) {
		p.depth--
		return nil
	}
	defer func() { p.depth-- }()
	lb, ok := p.expect(lexer.LBRACE)
	if !ok {
		return nil
	}
	blk := &ast.BlockStmt{Pos: lb.Pos}
	for p.peek().Kind != lexer.RBRACE && p.peek().Kind != lexer.EOF {
		p.skipSemis()
		if p.peek().Kind == lexer.RBRACE {
			break
		}
		st := p.parseStmt()
		if st != nil {
			blk.Stmts = append(blk.Stmts, st)
		} else {
			p.syncStmt()
		}
		p.skipSemis()
	}
	if _, ok := p.expect(lexer.RBRACE); !ok {
		return nil
	}
	return blk
}

func (p *parser) parseStmt() ast.Stmt {
	t := p.peek()
	if t.Kind == lexer.IDENT {
		switch t.Val {
		case "let", "var":
			return p.parseLetStmt()
		case "return":
			return p.parseReturnStmt()
		case "emit":
			return p.parseEmitStmt()
		case "if":
			return p.parseIfStmt()
		case "for":
			return p.parseForStmt()
		case "while":
			return p.parseWhileStmt()
		case "break", "continue":
			p.next()
			return &ast.BranchStmt{Pos: t.Pos, Kind: t.Val}
		}
		if p.peekAt(1).Kind == lexer.ASSIGN {
			p.next()
			p.next()
			val := p.parseExpr(true)
			if val == nil {
				return nil
			}
			return &ast.AssignStmt{Pos: t.Pos, Name: t.Val, Value: val}
		}
	}
	if t.Kind == lexer.LBRACE {
		return p.parseBlock()
	}
	expr := p.parseExpr(true)
	if expr == nil {
		return nil
	}
	return &ast.ExprStmt{Pos: expr.GetPos(), Expr: expr}
}

func (p *parser) parseLetStmt() *ast.LetStmt {
	kw := p.next()
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	var tr *ast.TypeRef
	if p.match(lexer.COLON) {
		tr = p.parseTypeRef()
		if tr == nil {
			return nil
		}
	}
	if _, ok := p.expect(lexer.ASSIGN); !ok {
		return nil
	}
	val := p.parseExpr(true)
	if val == nil {
		return nil
	}
	return &ast.LetStmt{Pos: kw.Pos, Mutable: kw.Val == "var", Name: name.Val, Type: tr, Value: val}
}

func (p *parser) parseReturnStmt() *ast.ReturnStmt {
	kw := p.next()
	if p.peek().Kind == lexer.RBRACE || p.peek().Kind == lexer.SEMI || p.peek().Kind == lexer.EOF {
		return &ast.ReturnStmt{Pos: kw.Pos}
	}
	// Bare return when the next token begins on a later line and starts a statement or '}'
	if p.peek().Pos.Line > kw.Pos.Line {
		return &ast.ReturnStmt{Pos: kw.Pos}
	}
	val := p.parseExpr(true)
	return &ast.ReturnStmt{Pos: kw.Pos, Value: val}
}

func (p *parser) parseEmitStmt() *ast.EmitStmt {
	kw := p.next()
	schemaTok, ok := p.expectIdent()
	if !ok {
		return nil
	}
	var segs []string
	for p.match(lexer.DOT) {
		seg, ok := p.expectIdent()
		if !ok {
			return nil
		}
		segs = append(segs, seg.Val)
	}
	if len(segs) == 0 {
		p.errorAt(p.peek().Pos, "expected .<path>.set(val), .setDynamic(key, val), or .deleteDynamic(key)")
		return nil
	}
	method := segs[len(segs)-1]
	keyPath := strings.Join(segs[:len(segs)-1], ".")
	if _, ok := p.expect(lexer.LPAREN); !ok {
		return nil
	}
	switch method {
	case "set":
		if keyPath == "" {
			p.errorAt(kw.Pos, "emit %s.set requires a schema field path (e.g. %s.ui.theme.set(val))", schemaTok.Val, schemaTok.Val)
			return nil
		}
		val := p.parseExpr(true)
		if val == nil {
			return nil
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return nil
		}
		return &ast.EmitStmt{Pos: kw.Pos, Kind: ast.EmitSet, Schema: schemaTok.Val, Key: keyPath, Value: val}
	case "setDynamic":
		if keyPath != "" {
			p.errorAt(kw.Pos, "setDynamic must be called directly on schema %s", schemaTok.Val)
			return nil
		}
		keyExp := p.parseExpr(true)
		if keyExp == nil {
			return nil
		}
		if _, ok := p.expect(lexer.COMMA); !ok {
			return nil
		}
		val := p.parseExpr(true)
		if val == nil {
			return nil
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return nil
		}
		return &ast.EmitStmt{Pos: kw.Pos, Kind: ast.EmitSetDynamic, Schema: schemaTok.Val, KeyExp: keyExp, Value: val}
	case "deleteDynamic":
		if keyPath != "" {
			p.errorAt(kw.Pos, "deleteDynamic must be called directly on schema %s", schemaTok.Val)
			return nil
		}
		keyExp := p.parseExpr(true)
		if keyExp == nil {
			return nil
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return nil
		}
		return &ast.EmitStmt{Pos: kw.Pos, Kind: ast.EmitDeleteDynamic, Schema: schemaTok.Val, KeyExp: keyExp}
	default:
		p.errorAt(kw.Pos, "unknown emit operation %q (expected set, setDynamic, or deleteDynamic)", method)
		return nil
	}
}

func (p *parser) parseIfStmt() *ast.IfStmt {
	kw := p.next()
	cond := p.parseExpr(false)
	if cond == nil {
		return nil
	}
	body := p.parseBlock()
	if body == nil {
		return nil
	}
	stmt := &ast.IfStmt{Pos: kw.Pos, Branches: []ast.IfBranch{{Pos: kw.Pos, Cond: cond, Body: body}}}
	for p.matchKw("else") {
		if p.isKw("if") {
			ek := p.next()
			ec := p.parseExpr(false)
			if ec == nil {
				return nil
			}
			eb := p.parseBlock()
			if eb == nil {
				return nil
			}
			stmt.Branches = append(stmt.Branches, ast.IfBranch{Pos: ek.Pos, Cond: ec, Body: eb})
		} else {
			elseBlk := p.parseBlock()
			if elseBlk == nil {
				return nil
			}
			stmt.Else = elseBlk
			break
		}
	}
	return stmt
}

func (p *parser) parseForStmt() *ast.ForInStmt {
	kw := p.next()
	v, ok := p.expectIdent()
	if !ok {
		return nil
	}
	if !p.matchKw("in") {
		p.errorAt(p.peek().Pos, "expected 'in' in for loop")
		return nil
	}
	iter := p.parseExpr(false)
	if iter == nil {
		return nil
	}
	body := p.parseBlock()
	if body == nil {
		return nil
	}
	return &ast.ForInStmt{Pos: kw.Pos, Var: v.Val, Iter: iter, Body: body}
}

func (p *parser) parseWhileStmt() *ast.WhileStmt {
	kw := p.next()
	cond := p.parseExpr(false)
	if cond == nil {
		return nil
	}
	body := p.parseBlock()
	if body == nil {
		return nil
	}
	return &ast.WhileStmt{Pos: kw.Pos, Cond: cond, Body: body}
}
