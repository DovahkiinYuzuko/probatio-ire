package parser

import (
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/lexer"
	"probatio-ire/stdlib"
)

const maxParseDepth = 256

type parser struct {
	depth          int
	toks           []lexer.Token
	pos            int
	diags          []diag.Diagnostic
	inContractExpr bool
}

// ParseTarget loads and parses a single .ire file or all .ire files in a directory.
func ParseTarget(target string) (*ast.Program, []diag.Diagnostic) {
	info, err := os.Stat(target)
	if err != nil {
		return nil, []diag.Diagnostic{{
			File:     target,
			Code:     "E_IO",
			Rule:     "input",
			Category: diag.CatCodeFix,
			Message:  err.Error(),
		}}
	}
	var paths []string
	if info.IsDir() {
		entries, err := os.ReadDir(target)
		if err != nil {
			return nil, []diag.Diagnostic{{
				File:     target,
				Code:     "E_IO",
				Rule:     "input",
				Category: diag.CatCodeFix,
				Message:  err.Error(),
			}}
		}
		for _, e := range entries {
			if !e.IsDir() && strings.HasSuffix(e.Name(), ".ire") {
				paths = append(paths, filepath.Join(target, e.Name()))
			}
		}
		sort.Strings(paths)
	} else {
		paths = []string{target}
	}
	if len(paths) == 0 {
		return nil, []diag.Diagnostic{{
			File:     target,
			Code:     "E_NO_FILES",
			Rule:     "input",
			Category: diag.CatCodeFix,
			Message:  "no .ire files found",
		}}
	}
	prog := &ast.Program{}
	var allDiags []diag.Diagnostic
	for _, path := range paths {
		raw, err := os.ReadFile(path)
		if err != nil {
			allDiags = append(allDiags, diag.Diagnostic{
				File:     path,
				Code:     "E_IO",
				Rule:     "input",
				Category: diag.CatCodeFix,
				Message:  err.Error(),
			})
			continue
		}
		f, ds := ParseSource(path, string(raw))
		allDiags = append(allDiags, ds...)
		if f != nil {
			prog.Files = append(prog.Files, f)
		}
	}
	allDiags = append(allDiags, ResolveImports(prog)...)
	return prog, allDiags
}

// ResolveImports expands `import "std/..."` declarations from the bundled embedded stdlib.
func ResolveImports(prog *ast.Program) []diag.Diagnostic {
	return ResolveImportsWith(prog, stdlib.ReadModule)
}

// ResolveImportsWith expands `import` declarations using loader, deduplicating modules and reporting cycles.
func ResolveImportsWith(prog *ast.Program, loader func(string) (string, bool)) []diag.Diagnostic {
	if prog == nil {
		return nil
	}
	loaded := make(map[string]bool)
	visiting := make(map[string]bool)
	var stack []string
	var importedFiles []*ast.File
	var diags []diag.Diagnostic

	var visit func(imp *ast.ImportDecl)
	visit = func(imp *ast.ImportDecl) {
		path := imp.Path
		if visiting[path] {
			chain := append(append([]string(nil), stack...), path)
			diags = append(diags, diag.Diagnostic{
				File:     imp.Pos.File,
				Line:     imp.Pos.Line,
				Col:      imp.Pos.Col,
				Code:     "E_IMPORT_CYCLE",
				Rule:     "import",
				Category: diag.CatCodeFix,
				Symbol:   path,
				Message:  fmt.Sprintf("cyclic import detected: %s", strings.Join(chain, " -> ")),
			})
			return
		}
		if loaded[path] {
			return
		}
		src, ok := loader(path)
		if !ok {
			diags = append(diags, diag.Diagnostic{
				File:     imp.Pos.File,
				Line:     imp.Pos.Line,
				Col:      imp.Pos.Col,
				Code:     "E_UNKNOWN_IMPORT",
				Rule:     "import",
				Category: diag.CatCodeFix,
				Symbol:   path,
				Hint:     "Available bundled modules: " + strings.Join(stdlib.ListModules(), ", "),
				Message:  fmt.Sprintf("unknown standard library module %q", path),
			})
			return
		}
		visiting[path] = true
		stack = append(stack, path)
		f, ds := ParseSource("<"+path+">", src)
		diags = append(diags, ds...)
		if f != nil {
			f.IsStdlib = strings.HasPrefix(path, "std/")
			for _, d := range f.Decls {
				if sub, ok := d.(*ast.ImportDecl); ok {
					visit(sub)
				}
			}
			importedFiles = append(importedFiles, f)
		}
		stack = stack[:len(stack)-1]
		delete(visiting, path)
		loaded[path] = true
	}

	for _, f := range prog.Files {
		for _, d := range f.Decls {
			if imp, ok := d.(*ast.ImportDecl); ok {
				visit(imp)
			}
		}
	}
	if len(importedFiles) > 0 {
		prog.Files = append(importedFiles, prog.Files...)
	}
	return diags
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

// --- Top-level declarations ---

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
	if p.peek().Kind == lexer.IDENT && p.peek().Val == "proves" {
		p.next()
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
	}
	single := ""
	if len(params) == 1 {
		single = params[0].Name
	}
	return &ast.TagDecl{Pos: kw.Pos, Name: name.Val, Param: single, Params: params, Proves: proves}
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

// --- Type references ---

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

// --- Statements ---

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

// --- Expressions (Pratt parser) ---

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
