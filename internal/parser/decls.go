package parser

import (
	"math"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/lexer"
	"strconv"
	"strings"
)

func (p *parser) parseDecl() ast.Decl {
	t := p.peek()
	if t.Kind != lexer.IDENT {
		p.errorAt(t.Pos, "expected top-level declaration (type, tag, struct, schema, const, extern, fn, flow), got %q", t.Val)
		return nil
	}
	switch t.Val {
	case "import":
		return p.parseImportDecl()
	case "opaque":
		return p.parseOpaqueDecl()
	case "type":
		return p.parseTypeDecl()
	case "tag":
		return p.parseTagDecl()
	case "terminal":
		return p.parseTerminalDecl()
	case "invariant":
		return p.parseInvariantDecl()
	case "struct":
		return p.parseStructDecl()
	case "schema":
		return p.parseSchemaDecl()
	case "const":
		return p.parseConstDecl()
	case "extern":
		return p.parseExternDecl()
	case "fn":
		return p.parseFuncDecl(false)
	case "flow":
		return p.parseFuncDecl(true)
	case "entry":
		p.next()
		if !p.isKw("flow") {
			p.errorAt(p.peek().Pos, "expected 'flow' after 'entry'")
			return nil
		}
		return p.parseFuncDecl(true)
	default:
		p.errorAt(t.Pos, "unknown top-level keyword %q", t.Val)
		return nil
	}
}

func (p *parser) parseTypeDecl() *ast.TypeDecl {
	kw := p.next()
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	if _, ok := p.expect(lexer.ASSIGN); !ok {
		return nil
	}
	body := p.parseTypeRef()
	if body == nil {
		return nil
	}
	d := &ast.TypeDecl{Pos: kw.Pos, Name: name.Val, Body: body}
	for p.isKw("accept") || p.isKw("reject") {
		isAccept := p.next().Val == "accept"
		if _, ok := p.expect(lexer.LPAREN); !ok {
			return d
		}
		for p.peek().Kind != lexer.RPAREN && p.peek().Kind != lexer.EOF {
			lit, ok := p.parseSignedLiteral()
			if !ok {
				return d
			}
			if isAccept {
				d.Accepts = append(d.Accepts, lit)
			} else {
				d.Rejects = append(d.Rejects, lit)
			}
			if !p.match(lexer.COMMA) {
				break
			}
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return d
		}
	}
	return d
}

func (p *parser) parseTagDecl() *ast.TagDecl {
	kw := p.next()
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	var params []ast.TagParam
	if p.match(lexer.LPAREN) {
		for {
			pid, ok := p.expectIdent()
			if !ok {
				return nil
			}
			var tref *ast.TypeRef
			if p.match(lexer.COLON) {
				tref = p.parseTypeRef()
				if tref == nil {
					return nil
				}
			}
			params = append(params, ast.TagParam{Name: pid.Val, Type: tref})
			if !p.match(lexer.COMMA) {
				break
			}
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return nil
		}
	}
	var proves ast.Expr
	var scopedUnder []string
	seenProves := false
	seenScoped := false
	for p.peek().Kind == lexer.IDENT && (p.peek().Val == "proves" || p.peek().Val == "scoped") {
		kwTok := p.next()
		if kwTok.Val == "proves" {
			if seenProves {
				p.errorAt(kwTok.Pos, "duplicate 'proves' clause in tag %q", name.Val)
				return nil
			}
			seenProves = true
			if _, ok := p.expect(lexer.LPAREN); !ok {
				return nil
			}
			proves = p.parseContractExpr()
			if proves == nil {
				return nil
			}
			if _, ok := p.expect(lexer.RPAREN); !ok {
				return nil
			}
			continue
		}
		if seenScoped {
			p.errorAt(kwTok.Pos, "duplicate 'scoped under' clause in tag %q", name.Val)
			return nil
		}
		seenScoped = true
		if !p.matchKw("under") {
			p.errorAt(p.peek().Pos, "expected 'under' after 'scoped' in tag %q", name.Val)
			return nil
		}
		for {
			parent, ok := p.expectIdent()
			if !ok {
				return nil
			}
			scopedUnder = append(scopedUnder, parent.Val)
			if !p.match(lexer.COMMA) {
				break
			}
		}
	}
	single := ""
	if len(params) == 1 {
		single = params[0].Name
	}
	return &ast.TagDecl{Pos: kw.Pos, Name: name.Val, Param: single, Params: params, Proves: proves, ScopedUnder: scopedUnder}
}

func (p *parser) parseTerminalDecl() *ast.TerminalDecl {
	kw := p.next()
	d := &ast.TerminalDecl{Pos: kw.Pos}
	if p.match(lexer.SEMI) || p.peek().Kind == lexer.EOF {
		return d
	}
	if p.match(lexer.LPAREN) {
		if !p.match(lexer.RPAREN) {
			for {
				id, ok := p.expectIdent()
				if !ok {
					return nil
				}
				d.Tags = append(d.Tags, id.Val)
				if !p.match(lexer.COMMA) {
					break
				}
			}
			if _, ok := p.expect(lexer.RPAREN); !ok {
				return nil
			}
		}
		p.match(lexer.SEMI)
		return d
	}
	if p.peek().Pos.Line > kw.Pos.Line {
		return d
	}
	for {
		id, ok := p.expectIdent()
		if !ok {
			return nil
		}
		d.Tags = append(d.Tags, id.Val)
		if !p.match(lexer.COMMA) {
			break
		}
	}
	p.match(lexer.SEMI)
	return d
}

func (p *parser) parseInvariantDecl() *ast.InvariantDecl {
	kw := p.next()
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	if _, ok := p.expect(lexer.LPAREN); !ok {
		return nil
	}
	expr := p.parseContractExpr()
	if expr == nil {
		return nil
	}
	if _, ok := p.expect(lexer.RPAREN); !ok {
		return nil
	}
	p.match(lexer.SEMI)
	return &ast.InvariantDecl{Pos: kw.Pos, Name: name.Val, Expr: expr}
}

func (p *parser) parseContractExpr() ast.Expr {
	prev := p.inContractExpr
	p.inContractExpr = true
	defer func() { p.inContractExpr = prev }()
	return p.parseImpliesExpr()
}

func (p *parser) parseImpliesExpr() ast.Expr {
	if !p.enterDepth(p.peek().Pos) {
		p.depth--
		return nil
	}
	defer func() { p.depth-- }()
	left := p.parseExpr(true)
	if left == nil {
		return nil
	}
	if p.peek().Kind == lexer.FATARROW {
		op := p.next()
		right := p.parseImpliesExpr()
		if right == nil {
			return nil
		}
		return &ast.BinaryExpr{Pos: op.Pos, Op: "=>", X: left, Y: right}
	}
	return left
}

func (p *parser) parseStructDecl() *ast.StructDecl {
	kw := p.next()
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	fields, ok := p.parseFieldBlock(false)
	if !ok {
		return nil
	}
	return &ast.StructDecl{Pos: kw.Pos, Name: name.Val, Fields: fields}
}

func (p *parser) parseSchemaDecl() *ast.SchemaDecl {
	kw := p.next()
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	if _, ok := p.expect(lexer.AT); !ok {
		return nil
	}
	fileTok, ok := p.expect(lexer.STRING)
	if !ok {
		return nil
	}
	fields, ok := p.parseFieldBlock(true)
	if !ok {
		return nil
	}
	return &ast.SchemaDecl{Pos: kw.Pos, Name: name.Val, File: fileTok.Val, Fields: fields}
}

func (p *parser) parseFieldBlock(allowDots bool) ([]ast.FieldDecl, bool) {
	if _, ok := p.expect(lexer.LBRACE); !ok {
		return nil, false
	}
	var fields []ast.FieldDecl
	for p.peek().Kind != lexer.RBRACE && p.peek().Kind != lexer.EOF {
		p.skipSemis()
		if p.peek().Kind == lexer.RBRACE {
			break
		}
		first, ok := p.expectIdent()
		if !ok {
			return nil, false
		}
		name := first.Val
		if allowDots {
			for p.match(lexer.DOT) {
				seg, ok := p.expectIdent()
				if !ok {
					return nil, false
				}
				name += "." + seg.Val
			}
		}
		if _, ok := p.expect(lexer.COLON); !ok {
			return nil, false
		}
		tr := p.parseTypeRef()
		if tr == nil {
			return nil, false
		}
		fields = append(fields, ast.FieldDecl{Pos: first.Pos, Name: name, Type: tr})
		p.match(lexer.COMMA)
	}
	if _, ok := p.expect(lexer.RBRACE); !ok {
		return nil, false
	}
	return fields, true
}

func (p *parser) parseConstDecl() *ast.ConstDecl {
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
	return &ast.ConstDecl{Pos: kw.Pos, Name: name.Val, Type: tr, Value: val}
}

func (p *parser) parseExternDecl() *ast.ExternDecl {
	kw := p.next()
	pure := p.matchKw("pure")
	if !p.matchKw("fn") {
		p.errorAt(p.peek().Pos, "expected 'fn' in extern declaration")
		return nil
	}
	var goPkg string
	if p.peek().Kind == lexer.STRING {
		goPkg = p.next().Val
	} else {
		tok, ok := p.expectIdent()
		if !ok {
			return nil
		}
		goPkg = tok.Val
		for p.match(lexer.SLASH) {
			seg, ok := p.expectIdent()
			if !ok {
				return nil
			}
			goPkg += "/" + seg.Val
		}
	}
	if _, ok := p.expect(lexer.DOT); !ok {
		return nil
	}
	sym, ok := p.expectIdent()
	if !ok {
		return nil
	}
	params, ok := p.parseExternParams()
	if !ok {
		return nil
	}
	var ret *ast.TypeRef
	var retGo string
	var liftMode string
	if p.match(lexer.ARROW) {
		ret = p.parseTypeRef()
		if ret == nil {
			return nil
		}
		if p.matchKw("as") {
			wTok := p.peek()
			if wTok.Kind == lexer.IDENT && isExternGoWidth(wTok.Val) {
				p.next()
				retGo = wTok.Val
			} else {
				// `as <alias>` with no `from` clause
				alias, ok := p.expectIdent()
				if !ok {
					return nil
				}
				ret, retGo = normalizeExternTypeRef(ret, "")
				return &ast.ExternDecl{
					Pos:          kw.Pos,
					Pure:         pure,
					GoPkg:        goPkg,
					GoSymbol:     sym.Val,
					LocalName:    alias.Val,
					Params:       params,
					Return:       ret,
					ReturnGoType: retGo,
				}
			}
		}
		ret, retGo = normalizeExternTypeRef(ret, retGo)
		if p.matchKw("from") {
			modeTok, ok := p.expectIdent()
			if !ok {
				return nil
			}
			if modeTok.Val != "error" && modeTok.Val != "bool" {
				p.errorAt(modeTok.Pos, "expected 'error' or 'bool' after 'from', got %q", modeTok.Val)
				return nil
			}
			liftMode = modeTok.Val
		}
	}
	local := sym.Val
	if p.matchKw("as") {
		alias, ok := p.expectIdent()
		if !ok {
			return nil
		}
		local = alias.Val
	}
	return &ast.ExternDecl{
		Pos:          kw.Pos,
		Pure:         pure,
		GoPkg:        goPkg,
		GoSymbol:     sym.Val,
		LocalName:    local,
		Params:       params,
		Return:       ret,
		ReturnGoType: retGo,
		LiftMode:     liftMode,
	}
}

func (p *parser) parseImportDecl() *ast.ImportDecl {
	kw := p.next()
	var path string
	if p.peek().Kind == lexer.STRING {
		path = p.next().Val
	} else {
		tok, ok := p.expectIdent()
		if !ok {
			return nil
		}
		path = tok.Val
		for p.match(lexer.SLASH) {
			seg, ok := p.expectIdent()
			if !ok {
				return nil
			}
			path += "/" + seg.Val
		}
	}
	return &ast.ImportDecl{Pos: kw.Pos, Path: path}
}

func (p *parser) parseOpaqueDecl() *ast.OpaqueTypeDecl {
	kw := p.next()
	if !p.matchKw("type") {
		p.errorAt(p.peek().Pos, "expected 'type' after 'opaque'")
		return nil
	}
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	if _, ok := p.expect(lexer.ASSIGN); !ok {
		return nil
	}
	isPtr := p.match(lexer.STAR)
	var goPkg string
	if p.peek().Kind == lexer.STRING {
		goPkg = p.next().Val
	} else {
		tok, ok := p.expectIdent()
		if !ok {
			return nil
		}
		goPkg = tok.Val
		for p.match(lexer.SLASH) {
			seg, ok := p.expectIdent()
			if !ok {
				return nil
			}
			goPkg += "/" + seg.Val
		}
	}
	if _, ok := p.expect(lexer.DOT); !ok {
		return nil
	}
	goType, ok := p.expectIdent()
	if !ok {
		return nil
	}
	return &ast.OpaqueTypeDecl{
		Pos:       kw.Pos,
		Name:      name.Val,
		GoPkg:     goPkg,
		GoType:    goType.Val,
		IsPointer: isPtr,
	}
}

func isExternGoWidth(s string) bool {
	switch s {
	case "int", "int64", "int32", "rune", "uint8", "byte":
		return true
	}
	return false
}

func normalizeExternTypeRef(tr *ast.TypeRef, explicit string) (*ast.TypeRef, string) {
	if tr == nil {
		return nil, explicit
	}
	if tr.Kind == ast.TypeNamed && isExternGoWidth(tr.Name) && tr.Name != "int" {
		w := tr.Name
		cp := *tr
		cp.Name = "int"
		if explicit != "" {
			w = explicit
		}
		return &cp, w
	}
	if tr.Kind == ast.TypeGeneric && tr.Name == "Result" && len(tr.Args) == 2 {
		inner, w := normalizeExternTypeRef(tr.Args[0], explicit)
		cp := *tr
		cp.Args = []*ast.TypeRef{inner, tr.Args[1]}
		return &cp, w
	}
	if tr.Kind == ast.TypeGeneric && tr.Name == "Option" && len(tr.Args) == 1 {
		inner, w := normalizeExternTypeRef(tr.Args[0], explicit)
		cp := *tr
		cp.Args = []*ast.TypeRef{inner}
		return &cp, w
	}
	if tr.Kind == ast.TypeGeneric && tr.Name == "List" && len(tr.Args) == 1 {
		inner, w := normalizeExternTypeRef(tr.Args[0], "")
		cp := *tr
		cp.Args = []*ast.TypeRef{inner}
		if explicit != "" {
			return &cp, explicit
		}
		if w != "" {
			return &cp, "[]" + w
		}
		return &cp, ""
	}
	if tr.Kind == ast.TypeGeneric && tr.Name == "Map" && len(tr.Args) == 2 {
		inner, w := normalizeExternTypeRef(tr.Args[1], "")
		cp := *tr
		cp.Args = []*ast.TypeRef{tr.Args[0], inner}
		if explicit != "" {
			return &cp, explicit
		}
		if w != "" {
			return &cp, "map[string]" + w
		}
		return &cp, ""
	}
	return tr, explicit
}

func (p *parser) parseExternParams() ([]ast.Param, bool) {
	if _, ok := p.expect(lexer.LPAREN); !ok {
		return nil, false
	}
	var params []ast.Param
	for p.peek().Kind != lexer.RPAREN && p.peek().Kind != lexer.EOF {
		nm, ok := p.expectIdent()
		if !ok {
			return nil, false
		}
		if _, ok := p.expect(lexer.COLON); !ok {
			return nil, false
		}
		tr := p.parseTypeRef()
		if tr == nil {
			return nil, false
		}
		goType := ""
		if p.matchKw("as") {
			wt, ok := p.expectIdent()
			if !ok {
				return nil, false
			}
			if !isExternGoWidth(wt.Val) {
				p.errorAt(wt.Pos, "unsupported extern Go width %q (expected int, int64, int32, rune, uint8, or byte)", wt.Val)
				return nil, false
			}
			goType = wt.Val
		}
		tr, goType = normalizeExternTypeRef(tr, goType)
		params = append(params, ast.Param{Pos: nm.Pos, Name: nm.Val, Type: tr, GoType: goType})
		if !p.match(lexer.COMMA) {
			break
		}
	}
	if _, ok := p.expect(lexer.RPAREN); !ok {
		return nil, false
	}
	return params, true
}

func (p *parser) parseFuncDecl(isFlow bool) *ast.FuncDecl {
	kw := p.next()
	name, ok := p.expectIdent()
	if !ok {
		return nil
	}
	params, ok := p.parseParams()
	if !ok {
		return nil
	}
	var ret *ast.TypeRef
	if p.match(lexer.ARROW) {
		ret = p.parseTypeRef()
		if ret == nil {
			return nil
		}
	}
	fn := &ast.FuncDecl{
		Pos:    kw.Pos,
		IsFlow: isFlow,
		Name:   name.Val,
		Params: params,
		Return: ret,
	}
	for p.peek().Kind == lexer.IDENT {
		clause := p.next()
		switch clause.Val {
		case "read", "write":
			if !isFlow {
				p.errorAt(clause.Pos, "pure 'fn' cannot declare '%s' capability; change 'fn' to 'flow'", clause.Val)
			}
			refs, ok := p.parseCapList()
			if !ok {
				return nil
			}
			if clause.Val == "read" {
				fn.Reads = append(fn.Reads, refs...)
			} else {
				fn.Writes = append(fn.Writes, refs...)
			}
		case "requires", "consumes", "produces":
			if !isFlow {
				p.errorAt(clause.Pos, "pure 'fn' cannot declare '%s' proof tag; change 'fn' to 'flow'", clause.Val)
			}
			for {
				id, ok := p.expectIdent()
				if !ok {
					return nil
				}
				tagRef := id.Val
				if p.match(lexer.LPAREN) {
					var targs []string
					for {
						arg, ok := p.expectIdent()
						if !ok {
							return nil
						}
						targs = append(targs, arg.Val)
						if !p.match(lexer.COMMA) {
							break
						}
					}
					if _, ok := p.expect(lexer.RPAREN); !ok {
						return nil
					}
					tagRef = id.Val + "(" + strings.Join(targs, ", ") + ")"
				}
				switch clause.Val {
				case "requires":
					fn.Requires = append(fn.Requires, tagRef)
				case "consumes":
					fn.Consumes = append(fn.Consumes, tagRef)
				default:
					fn.Produces = append(fn.Produces, tagRef)
				}
				if !p.match(lexer.COMMA) {
					break
				}
			}
		default:
			p.errorAt(clause.Pos, "unexpected clause %q before function body", clause.Val)
			return nil
		}
	}
	body := p.parseBlock()
	if body == nil {
		return nil
	}
	fn.Body = body
	return fn
}

func (p *parser) parseParams() ([]ast.Param, bool) {
	if _, ok := p.expect(lexer.LPAREN); !ok {
		return nil, false
	}
	var params []ast.Param
	for p.peek().Kind != lexer.RPAREN && p.peek().Kind != lexer.EOF {
		nm, ok := p.expectIdent()
		if !ok {
			return nil, false
		}
		if _, ok := p.expect(lexer.COLON); !ok {
			return nil, false
		}
		tr := p.parseTypeRef()
		if tr == nil {
			return nil, false
		}
		params = append(params, ast.Param{Pos: nm.Pos, Name: nm.Val, Type: tr})
		if !p.match(lexer.COMMA) {
			break
		}
	}
	if _, ok := p.expect(lexer.RPAREN); !ok {
		return nil, false
	}
	return params, true
}

func (p *parser) parseCapList() ([]ast.CapRef, bool) {
	var refs []ast.CapRef
	for {
		sc, ok := p.expectIdent()
		if !ok {
			return nil, false
		}
		var parts []string
		for p.match(lexer.DOT) {
			seg, ok := p.expectIdent()
			if !ok {
				return nil, false
			}
			parts = append(parts, seg.Val)
		}
		refs = append(refs, ast.CapRef{Pos: sc.Pos, Schema: sc.Val, Key: strings.Join(parts, ".")})
		if !p.match(lexer.COMMA) {
			break
		}
	}
	return refs, true
}

func (p *parser) parseTypeRef() *ast.TypeRef {
	if !p.enterDepth(p.peek().Pos) {
		p.depth--
		return nil
	}
	defer func() { p.depth-- }()
	t := p.peek()
	if t.Kind == lexer.STRING || t.Kind == lexer.INT || t.Kind == lexer.MINUS {
		lit, ok := p.parseSignedLiteral()
		if !ok {
			return nil
		}
		if lit.Kind != ast.LitString && lit.Kind != ast.LitInt {
			p.errorAt(lit.Pos, "literal union members must be string or int literals")
			return nil
		}
		lits := []ast.Literal{lit}
		for p.match(lexer.PIPE) {
			nl, ok := p.parseSignedLiteral()
			if !ok {
				return nil
			}
			if nl.Kind != lit.Kind {
				p.errorAt(nl.Pos, "cannot mix string and int literals in one union type")
				return nil
			}
			lits = append(lits, nl)
		}
		tr := &ast.TypeRef{Pos: t.Pos, Kind: ast.TypeUnion, Literals: lits}
		tr.Optional = p.match(lexer.QUESTION)
		return tr
	}

	id, ok := p.expectIdent()
	if !ok {
		return nil
	}
	tr := &ast.TypeRef{Pos: id.Pos, Kind: ast.TypeNamed, Name: id.Val}
	if p.match(lexer.LT) {
		tr.Kind = ast.TypeGeneric
		for p.peek().Kind != lexer.GT && p.peek().Kind != lexer.EOF {
			arg := p.parseTypeRef()
			if arg == nil {
				return nil
			}
			tr.Args = append(tr.Args, arg)
			if !p.match(lexer.COMMA) {
				break
			}
		}
		if _, ok := p.expect(lexer.GT); !ok {
			return nil
		}
	} else if p.matchKw("where") {
		tr.Kind = ast.TypeRefined
		for {
			c, ok := p.parseConstraint(tr.Name)
			if !ok {
				return nil
			}
			tr.Constraints = append(tr.Constraints, c)
			if !p.nextAfterCommaStartsConstraint() {
				break
			}
			p.next()
		}
	}
	tr.Optional = p.match(lexer.QUESTION)
	return tr
}

func (p *parser) nextAfterCommaStartsConstraint() bool {
	if p.peek().Kind != lexer.COMMA {
		return false
	}
	t1 := p.peekAt(1)
	t2 := p.peekAt(2)
	if t1.Kind == lexer.INT || t1.Kind == lexer.FLOAT || t1.Kind == lexer.MINUS {
		return true
	}
	if t1.Kind == lexer.IDENT {
		if t2.Kind == lexer.COLON {
			return false
		}
		if t1.Val == "nonempty" {
			return true
		}
		switch t1.Val {
		case "len", "pattern", "contains", "prefix", "suffix":
			return t2.Kind == lexer.LPAREN
		}
	}
	return false
}

func (p *parser) parseConstraint(base string) (ast.Constraint, bool) {
	t := p.peek()
	if t.Kind == lexer.INT || t.Kind == lexer.FLOAT || t.Kind == lexer.MINUS {
		return p.parseRange(base)
	}
	id, ok := p.expectIdent()
	if !ok {
		return ast.Constraint{}, false
	}
	switch id.Val {
	case "nonempty":
		return ast.Constraint{Pos: id.Pos, Kind: "nonempty"}, true
	case "len":
		if _, ok := p.expect(lexer.LPAREN); !ok {
			return ast.Constraint{}, false
		}
		c, ok := p.parseRange("int")
		if !ok {
			return ast.Constraint{}, false
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return ast.Constraint{}, false
		}
		c.Pos = id.Pos
		c.Kind = "len"
		return c, true
	case "pattern", "contains", "prefix", "suffix":
		if _, ok := p.expect(lexer.LPAREN); !ok {
			return ast.Constraint{}, false
		}
		s, ok := p.expect(lexer.STRING)
		if !ok {
			return ast.Constraint{}, false
		}
		if _, ok := p.expect(lexer.RPAREN); !ok {
			return ast.Constraint{}, false
		}
		return ast.Constraint{Pos: id.Pos, Kind: id.Val, Arg: s.Val}, true
	default:
		p.errorAt(id.Pos, "unknown constraint %q", id.Val)
		return ast.Constraint{}, false
	}
}

func (p *parser) parseRange(base string) (ast.Constraint, bool) {
	lo, ok := p.parseSignedLiteral()
	if !ok {
		return ast.Constraint{}, false
	}
	if _, ok := p.expect(lexer.DOTDOT); !ok {
		return ast.Constraint{}, false
	}
	hi, ok := p.parseSignedLiteral()
	if !ok {
		return ast.Constraint{}, false
	}
	isFlt := base == "float64" || lo.Kind == ast.LitFloat || hi.Kind == ast.LitFloat
	if isFlt {
		lf, ok1 := litAsFloat(lo)
		hf, ok2 := litAsFloat(hi)
		if !ok1 || !ok2 {
			p.errorAt(lo.Pos, "expected numeric range bounds")
			return ast.Constraint{}, false
		}
		return ast.Constraint{Pos: lo.Pos, Kind: "range", MinFlt: lf, MaxFlt: hf, IsFloat: true}, true
	}
	if lo.Kind != ast.LitInt || hi.Kind != ast.LitInt {
		p.errorAt(lo.Pos, "expected integer range bounds")
		return ast.Constraint{}, false
	}
	return ast.Constraint{Pos: lo.Pos, Kind: "range", MinInt: lo.Int, MaxInt: hi.Int}, true
}

func litAsFloat(l ast.Literal) (float64, bool) {
	if l.Kind == ast.LitFloat {
		return l.Float, true
	}
	if l.Kind == ast.LitInt {
		return float64(l.Int), true
	}
	return 0, false
}

func (p *parser) parseSignedLiteral() (ast.Literal, bool) {
	neg := false
	start := p.peek().Pos
	if p.match(lexer.MINUS) {
		neg = true
	}
	t := p.next()
	switch t.Kind {
	case lexer.STRING:
		if neg {
			p.errorAt(start, "cannot negate a string literal")
			return ast.Literal{}, false
		}
		return ast.Literal{Pos: start, Kind: ast.LitString, Str: t.Val, Raw: strconv.Quote(t.Val)}, true
	case lexer.INT:
		raw := t.Val
		if neg {
			raw = "-" + raw
		}
		iv, err := strconv.ParseInt(raw, 10, 64)
		if err != nil {
			p.errorAt(start, "integer literal %s overflows int64", raw)
			return ast.Literal{}, false
		}
		return ast.Literal{Pos: start, Kind: ast.LitInt, Int: iv, Raw: raw}, true
	case lexer.FLOAT:
		raw := t.Val
		if neg {
			raw = "-" + raw
		}
		fv, err := strconv.ParseFloat(raw, 64)
		if err != nil || math.IsInf(fv, 0) || math.IsNaN(fv) {
			p.errorAt(start, "invalid float64 literal %s", raw)
			return ast.Literal{}, false
		}
		return ast.Literal{Pos: start, Kind: ast.LitFloat, Float: fv, Raw: raw}, true
	case lexer.IDENT:
		if !neg && (t.Val == "true" || t.Val == "false") {
			return ast.Literal{Pos: start, Kind: ast.LitBool, Bool: t.Val == "true", Raw: t.Val}, true
		}
	}
	p.errorAt(t.Pos, "expected literal, got %s (%q)", t.Kind.String(), t.Val)
	return ast.Literal{}, false
}
