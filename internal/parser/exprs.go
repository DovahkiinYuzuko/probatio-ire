package parser

import (
	"math"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/lexer"
	"strconv"
)

func (p *parser) parseExpr(allowStruct bool) ast.Expr {
	return p.parsePrec(1, allowStruct)
}

func binPrec(k lexer.Kind) int {
	switch k {
	case lexer.OR:
		return 1
	case lexer.AND:
		return 2
	case lexer.EQ, lexer.NEQ:
		return 3
	case lexer.LT, lexer.LTE, lexer.GT, lexer.GTE:
		return 4
	case lexer.PLUS, lexer.MINUS:
		return 5
	case lexer.STAR, lexer.SLASH, lexer.PERCENT:
		return 6
	default:
		return 0
	}
}

func (p *parser) parsePrec(minPrec int, allowStruct bool) ast.Expr {
	if !p.enterDepth(p.peek().Pos) {
		p.depth--
		return nil
	}
	defer func() { p.depth-- }()
	left := p.parseUnary(allowStruct)
	if left == nil {
		return nil
	}
	for {
		if allowStruct && p.isKw("with") {
			wk := p.next()
			updates, ok := p.parseFieldInits()
			if !ok {
				return nil
			}
			left = &ast.WithExpr{Pos: wk.Pos, Base: left, Updates: updates}
			continue
		}
		prec := binPrec(p.peek().Kind)
		if prec < minPrec {
			break
		}
		op := p.next()
		right := p.parsePrec(prec+1, allowStruct)
		if right == nil {
			return nil
		}
		left = &ast.BinaryExpr{Pos: op.Pos, Op: op.Val, X: left, Y: right}
	}
	return left
}

func (p *parser) parseUnary(allowStruct bool) ast.Expr {
	if !p.enterDepth(p.peek().Pos) {
		p.depth--
		return nil
	}
	defer func() { p.depth-- }()
	t := p.peek()
	if t.Kind == lexer.MINUS || t.Kind == lexer.BANG {
		p.next()
		// Keep negative int64 boundary (-9223372036854775808) lossless as literal.
		if t.Kind == lexer.MINUS && p.peek().Kind == lexer.INT {
			nt := p.next()
			raw := "-" + nt.Val
			iv, err := strconv.ParseInt(raw, 10, 64)
			if err != nil {
				return &ast.LitExpr{Lit: ast.Literal{Pos: t.Pos, Kind: ast.LitInt, Raw: raw}}
			}
			return &ast.LitExpr{Lit: ast.Literal{Pos: t.Pos, Kind: ast.LitInt, Int: iv, Raw: raw}}
		}
		x := p.parseUnary(allowStruct)
		if x == nil {
			return nil
		}
		return &ast.UnaryExpr{Pos: t.Pos, Op: t.Val, X: x}
	}
	return p.parsePostfix(allowStruct)
}

func (p *parser) parsePostfix(allowStruct bool) ast.Expr {
	expr := p.parsePrimary(allowStruct)
	if expr == nil {
		return nil
	}
	for {
		switch p.peek().Kind {
		case lexer.LPAREN:
			lp := p.next()
			var args []ast.Expr
			for p.peek().Kind != lexer.RPAREN && p.peek().Kind != lexer.EOF {
				a := p.parseExpr(true)
				if a == nil {
					return nil
				}
				args = append(args, a)
				if !p.match(lexer.COMMA) {
					break
				}
			}
			if _, ok := p.expect(lexer.RPAREN); !ok {
				return nil
			}
			expr = &ast.CallExpr{Pos: lp.Pos, Fun: expr, Args: args}
		case lexer.DOT:
			dot := p.next()
			f, ok := p.expectIdent()
			if !ok {
				return nil
			}
			expr = &ast.FieldExpr{Pos: dot.Pos, X: expr, Field: f.Val}
		case lexer.QUESTION:
			q := p.next()
			expr = &ast.TryExpr{Pos: q.Pos, X: expr}
		default:
			return expr
		}
	}
}

func (p *parser) parsePrimary(allowStruct bool) ast.Expr {
	t := p.peek()
	switch t.Kind {
	case lexer.INT:
		p.next()
		iv, _ := strconv.ParseInt(t.Val, 10, 64)
		return &ast.LitExpr{Lit: ast.Literal{Pos: t.Pos, Kind: ast.LitInt, Int: iv, Raw: t.Val}}
	case lexer.FLOAT:
		p.next()
		fv, err := strconv.ParseFloat(t.Val, 64)
		if err != nil || math.IsInf(fv, 0) || math.IsNaN(fv) {
			p.errorAt(t.Pos, "invalid float64 literal %s", t.Val)
			return nil
		}
		return &ast.LitExpr{Lit: ast.Literal{Pos: t.Pos, Kind: ast.LitFloat, Float: fv, Raw: t.Val}}
	case lexer.STRING:
		p.next()
		return &ast.LitExpr{Lit: ast.Literal{Pos: t.Pos, Kind: ast.LitString, Str: t.Val, Raw: strconv.Quote(t.Val)}}
	case lexer.INTERP_START:
		return p.parseInterp()
	case lexer.IDENT:
		if t.Val == "true" || t.Val == "false" {
			p.next()
			return &ast.LitExpr{Lit: ast.Literal{Pos: t.Pos, Kind: ast.LitBool, Bool: t.Val == "true", Raw: t.Val}}
		}
		if t.Val == "match" {
			return p.parseMatchExpr()
		}
		if t.Val == "if" {
			p.errorAt(t.Pos, "`if` is a statement in Probatio Ire, not an expression; assign inside an `if`/`else` block using `var`, or use `match`")
			return nil
		}
		p.next()
		if allowStruct && p.peek().Kind == lexer.LBRACE && len(t.Val) > 0 && t.Val[0] >= 'A' && t.Val[0] <= 'Z' {
			fields, ok := p.parseFieldInits()
			if !ok {
				return nil
			}
			return &ast.StructLitExpr{Pos: t.Pos, Name: t.Val, Fields: fields}
		}
		return &ast.IdentExpr{Pos: t.Pos, Name: t.Val}
	case lexer.LPAREN:
		p.next()
		var inner ast.Expr
		if p.inContractExpr {
			inner = p.parseImpliesExpr()
		} else {
			inner = p.parseExpr(true)
		}
		if inner == nil {
			return nil
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return nil
		}
		return inner
	case lexer.LBRACKET:
		lb := p.next()
		var elems []ast.Expr
		for p.peek().Kind != lexer.RBRACKET && p.peek().Kind != lexer.EOF {
			e := p.parseExpr(true)
			if e == nil {
				return nil
			}
			elems = append(elems, e)
			if !p.match(lexer.COMMA) {
				break
			}
		}
		if _, ok := p.expect(lexer.RBRACKET); !ok {
			return nil
		}
		return &ast.ListLitExpr{Pos: lb.Pos, Elems: elems}
	case lexer.LBRACE:
		return p.parseMapLit()
	default:
		p.errorAt(t.Pos, "expected expression, got %s (%q)", t.Kind.String(), t.Val)
		return nil
	}
}

func (p *parser) parseInterp() *ast.InterpExpr {
	start := p.next()
	out := &ast.InterpExpr{Pos: start.Pos}
	if start.Val != "" {
		out.Parts = append(out.Parts, ast.InterpPart{Text: start.Val})
	}
	for {
		expr := p.parseExpr(true)
		if expr == nil {
			return nil
		}
		out.Parts = append(out.Parts, ast.InterpPart{IsExpr: true, Expr: expr})
		t := p.next()
		if t.Kind == lexer.INTERP_MID {
			if t.Val != "" {
				out.Parts = append(out.Parts, ast.InterpPart{Text: t.Val})
			}
			continue
		}
		if t.Kind == lexer.INTERP_END {
			if t.Val != "" {
				out.Parts = append(out.Parts, ast.InterpPart{Text: t.Val})
			}
			break
		}
		p.errorAt(t.Pos, "unterminated string interpolation")
		return nil
	}
	return out
}

func (p *parser) parseFieldInits() ([]ast.FieldInit, bool) {
	if _, ok := p.expect(lexer.LBRACE); !ok {
		return nil, false
	}
	var fields []ast.FieldInit
	for p.peek().Kind != lexer.RBRACE && p.peek().Kind != lexer.EOF {
		nm, ok := p.expectIdent()
		if !ok {
			return nil, false
		}
		if _, ok := p.expect(lexer.COLON); !ok {
			return nil, false
		}
		val := p.parseExpr(true)
		if val == nil {
			return nil, false
		}
		fields = append(fields, ast.FieldInit{Pos: nm.Pos, Name: nm.Val, Value: val})
		if !p.match(lexer.COMMA) {
			break
		}
	}
	if _, ok := p.expect(lexer.RBRACE); !ok {
		return nil, false
	}
	return fields, true
}

func (p *parser) parseMapLit() *ast.MapLitExpr {
	lb := p.next()
	var entries []ast.MapEntry
	for p.peek().Kind != lexer.RBRACE && p.peek().Kind != lexer.EOF {
		k := p.parseExpr(true)
		if k == nil {
			return nil
		}
		if _, ok := p.expect(lexer.COLON); !ok {
			return nil
		}
		v := p.parseExpr(true)
		if v == nil {
			return nil
		}
		entries = append(entries, ast.MapEntry{Pos: k.GetPos(), Key: k, Value: v})
		if !p.match(lexer.COMMA) {
			break
		}
	}
	if _, ok := p.expect(lexer.RBRACE); !ok {
		return nil
	}
	return &ast.MapLitExpr{Pos: lb.Pos, Entries: entries}
}

func (p *parser) parseMatchExpr() *ast.MatchExpr {
	kw := p.next()
	subj := p.parseExpr(false)
	if subj == nil {
		return nil
	}
	if _, ok := p.expect(lexer.LBRACE); !ok {
		return nil
	}
	var arms []ast.MatchArm
	for p.peek().Kind != lexer.RBRACE && p.peek().Kind != lexer.EOF {
		pat, ok := p.parsePattern()
		if !ok {
			return nil
		}
		if _, ok := p.expect(lexer.FATARROW); !ok {
			return nil
		}
		arm := ast.MatchArm{Pos: pat.Pos, Pattern: pat}
		if p.peek().Kind == lexer.LBRACE && !p.looksLikeMapLit() {
			blk := p.parseBlock()
			if blk == nil {
				return nil
			}
			arm.Body = blk
		} else {
			ex := p.parseExpr(true)
			if ex == nil {
				return nil
			}
			arm.Expr = ex
		}
		p.match(lexer.COMMA)
		arms = append(arms, arm)
	}
	if _, ok := p.expect(lexer.RBRACE); !ok {
		return nil
	}
	return &ast.MatchExpr{Pos: kw.Pos, Subject: subj, Arms: arms}
}

func (p *parser) looksLikeMapLit() bool {
	if p.peek().Kind != lexer.LBRACE {
		return false
	}
	if p.peekAt(1).Kind == lexer.RBRACE {
		return false
	}
	return p.peekAt(1).Kind == lexer.STRING && p.peekAt(2).Kind == lexer.COLON
}

func (p *parser) parsePattern() (ast.Pattern, bool) {
	t := p.peek()
	if t.Kind == lexer.IDENT {
		switch t.Val {
		case "_":
			p.next()
			return ast.Pattern{Pos: t.Pos, Kind: ast.PatWildcard}, true
		case "None":
			p.next()
			return ast.Pattern{Pos: t.Pos, Kind: ast.PatNone}, true
		case "Some", "Ok", "Err":
			p.next()
			if _, ok := p.expect(lexer.LPAREN); !ok {
				return ast.Pattern{}, false
			}
			bind, ok := p.expectIdent()
			if !ok {
				return ast.Pattern{}, false
			}
			if _, ok := p.expect(lexer.RPAREN); !ok {
				return ast.Pattern{}, false
			}
			kind := ast.PatSome
			if t.Val == "Ok" {
				kind = ast.PatOk
			} else if t.Val == "Err" {
				kind = ast.PatErr
			}
			return ast.Pattern{Pos: t.Pos, Kind: kind, Bind: bind.Val}, true
		}
	}
	lit, ok := p.parseSignedLiteral()
	if !ok {
		return ast.Pattern{}, false
	}
	lits := []ast.Literal{lit}
	for p.match(lexer.PIPE) {
		nl, ok := p.parseSignedLiteral()
		if !ok {
			return ast.Pattern{}, false
		}
		lits = append(lits, nl)
	}
	return ast.Pattern{Pos: t.Pos, Kind: ast.PatLiterals, Literals: lits}, true
}
