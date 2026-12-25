package query

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"math"
	"sort"
	"strconv"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

const queryFormatVersion = "probatio-ire-query-v1"

func writeField(h io.Writer, s string) {
	var lenBuf [8]byte
	binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(s)))
	_, _ = h.Write(lenBuf[:])
	_, _ = io.WriteString(h, s)
}

func writeInt(h io.Writer, n int64) {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], uint64(n))
	_, _ = h.Write(buf[:])
}

func writeBool(h io.Writer, b bool) {
	if b {
		_, _ = h.Write([]byte{1})
	} else {
		_, _ = h.Write([]byte{0})
	}
}

func writeTypeRef(h io.Writer, tr *ast.TypeRef) {
	if tr == nil {
		writeField(h, "<nil-typeref>")
		return
	}
	writeInt(h, int64(tr.Kind))
	writeField(h, tr.Name)
	writeBool(h, tr.Optional)
	writeInt(h, int64(len(tr.Args)))
	for _, a := range tr.Args {
		writeTypeRef(h, a)
	}
	writeInt(h, int64(len(tr.Literals)))
	for _, l := range tr.Literals {
		writeLiteral(h, l)
	}
	writeInt(h, int64(len(tr.Constraints)))
	for _, c := range tr.Constraints {
		writeField(h, c.Kind)
		writeBool(h, c.IsFloat)
		writeInt(h, c.MinInt)
		writeInt(h, c.MaxInt)
		writeInt(h, int64(math.Float64bits(c.MinFlt)))
		writeInt(h, int64(math.Float64bits(c.MaxFlt)))
		writeField(h, c.Arg)
	}
}

func writeLiteral(h io.Writer, l ast.Literal) {
	writeInt(h, int64(l.Kind))
	switch l.Kind {
	case ast.LitString:
		writeField(h, l.Str)
	case ast.LitInt:
		writeInt(h, l.Int)
	case ast.LitFloat:
		writeInt(h, int64(math.Float64bits(l.Float)))
	case ast.LitBool:
		writeBool(h, l.Bool)
	}
}

func writeExpr(h io.Writer, e ast.Expr) {
	if e == nil {
		writeField(h, "<nil-expr>")
		return
	}
	switch x := e.(type) {
	case *ast.LitExpr:
		writeField(h, "lit")
		writeLiteral(h, x.Lit)
	case *ast.IdentExpr:
		writeField(h, "ident")
		writeField(h, x.Name)
	case *ast.UnaryExpr:
		writeField(h, "unary")
		writeField(h, x.Op)
		writeExpr(h, x.X)
	case *ast.BinaryExpr:
		writeField(h, "binary")
		writeField(h, x.Op)
		writeExpr(h, x.X)
		writeExpr(h, x.Y)
	case *ast.FieldExpr:
		writeField(h, "field")
		writeField(h, x.Field)
		writeExpr(h, x.X)
	case *ast.CallExpr:
		writeField(h, "call")
		writeExpr(h, x.Fun)
		writeInt(h, int64(len(x.Args)))
		for _, a := range x.Args {
			writeExpr(h, a)
		}
	case *ast.TryExpr:
		writeField(h, "try")
		writeExpr(h, x.X)
	case *ast.InterpExpr:
		writeField(h, "interp")
		writeInt(h, int64(len(x.Parts)))
		for _, p := range x.Parts {
			writeBool(h, p.IsExpr)
			if p.IsExpr {
				writeExpr(h, p.Expr)
			} else {
				writeField(h, p.Text)
			}
		}
	case *ast.StructLitExpr:
		writeField(h, "structlit")
		writeField(h, x.Name)
		writeInt(h, int64(len(x.Fields)))
		for _, f := range x.Fields {
			writeField(h, f.Name)
			writeExpr(h, f.Value)
		}
	case *ast.WithExpr:
		writeField(h, "with")
		writeExpr(h, x.Base)
		writeInt(h, int64(len(x.Updates)))
		for _, u := range x.Updates {
			writeField(h, u.Name)
			writeExpr(h, u.Value)
		}
	case *ast.ListLitExpr:
		writeField(h, "listlit")
		writeInt(h, int64(len(x.Elems)))
		for _, el := range x.Elems {
			writeExpr(h, el)
		}
	case *ast.MapLitExpr:
		writeField(h, "maplit")
		writeInt(h, int64(len(x.Entries)))
		for _, en := range x.Entries {
			writeExpr(h, en.Key)
			writeExpr(h, en.Value)
		}
	case *ast.MatchExpr:
		writeField(h, "match")
		writeExpr(h, x.Subject)
		writeInt(h, int64(len(x.Arms)))
		for _, arm := range x.Arms {
			writeInt(h, int64(arm.Pattern.Kind))
			writeField(h, arm.Pattern.Bind)
			writeInt(h, int64(len(arm.Pattern.Literals)))
			for _, l := range arm.Pattern.Literals {
				writeLiteral(h, l)
			}
			writeBlock(h, arm.Body)
			writeExpr(h, arm.Expr)
		}
	default:
		writeField(h, fmt.Sprintf("expr:%T", e))
	}
}

func writeStmt(h io.Writer, s ast.Stmt) {
	if s == nil {
		writeField(h, "<nil-stmt>")
		return
	}
	switch x := s.(type) {
	case *ast.BlockStmt:
		writeField(h, "block")
		writeBlock(h, x)
	case *ast.LetStmt:
		writeField(h, "let")
		writeBool(h, x.Mutable)
		writeField(h, x.Name)
		writeTypeRef(h, x.Type)
		writeExpr(h, x.Value)
	case *ast.AssignStmt:
		writeField(h, "assign")
		writeField(h, x.Name)
		writeExpr(h, x.Value)
	case *ast.ReturnStmt:
		writeField(h, "return")
		writeExpr(h, x.Value)
	case *ast.IfStmt:
		writeField(h, "if")
		writeInt(h, int64(len(x.Branches)))
		for _, br := range x.Branches {
			writeExpr(h, br.Cond)
			writeBlock(h, br.Body)
		}
		writeBlock(h, x.Else)
	case *ast.WhileStmt:
		writeField(h, "while")
		writeExpr(h, x.Cond)
		writeBlock(h, x.Body)
	case *ast.ForInStmt:
		writeField(h, "forin")
		writeField(h, x.Var)
		writeExpr(h, x.Iter)
		writeBlock(h, x.Body)
	case *ast.BranchStmt:
		writeField(h, "branch")
		writeField(h, x.Kind)
	case *ast.EmitStmt:
		writeField(h, "emit")
		writeInt(h, int64(x.Kind))
		writeField(h, x.Schema)
		writeField(h, x.Key)
		writeExpr(h, x.KeyExp)
		writeExpr(h, x.Value)
	case *ast.ExprStmt:
		writeField(h, "exprstmt")
		writeExpr(h, x.Expr)
	default:
		writeField(h, fmt.Sprintf("stmt:%T", s))
	}
}

func writeBlock(h io.Writer, blk *ast.BlockStmt) {
	if blk == nil {
		writeInt(h, -1)
		return
	}
	writeInt(h, int64(len(blk.Stmts)))
	for _, s := range blk.Stmts {
		writeStmt(h, s)
	}
}

// FuncBodyFingerprint returns a deterministic structural SHA-256 hash of a
// function or flow body, independent of whitespace or comments.
func FuncBodyFingerprint(fn *ast.FuncDecl) string {
	h := sha256.New()
	writeField(h, queryFormatVersion)
	writeField(h, "fn_body")
	if fn != nil {
		writeField(h, fn.Name)
		writeBool(h, fn.IsFlow)
		writeBlock(h, fn.Body)
	}
	return hex.EncodeToString(h.Sum(nil))
}

func writeResolvedType(h io.Writer, t *types.Type) {
	if t == nil {
		writeField(h, "<nil-type>")
		return
	}
	writeField(h, t.String())
	writeInt(h, int64(t.Kind))
	writeInt(h, int64(t.Base))
	writeBool(h, t.IsUnion)
	for _, l := range t.Literals {
		writeLiteral(h, l)
	}
	for _, c := range t.Constraints {
		writeField(h, c.Kind)
		writeBool(h, c.IsFloat)
		writeInt(h, c.MinInt)
		writeInt(h, c.MaxInt)
		writeInt(h, int64(math.Float64bits(c.MinFlt)))
		writeInt(h, int64(math.Float64bits(c.MaxFlt)))
		writeField(h, c.Arg)
	}
}

// DeclFingerprint computes a deterministic SHA-256 digest of every non-body
// declaration in cp (types, structs, opaques, schemas, tags + proves predicates,
// terminals, invariants, constants, externs, and all function/flow signatures).
// Any change to this digest invalidates function-scoped caches cleanly.
func DeclFingerprint(cp *checker.CheckedProgram) string {
	h := sha256.New()
	writeField(h, queryFormatVersion)
	writeField(h, "decls")
	if cp == nil {
		return hex.EncodeToString(h.Sum(nil))
	}

	writeField(h, "types")
	for _, name := range cp.TypeOrder {
		writeField(h, name)
		writeResolvedType(h, cp.Types[name])
	}

	writeField(h, "structs")
	for _, name := range cp.StructOrder {
		st := cp.Structs[name]
		writeField(h, name)
		if st != nil {
			for _, f := range st.Fields {
				writeField(h, f.Name)
				writeResolvedType(h, f.Type)
			}
		}
	}

	writeField(h, "opaques")
	for _, name := range cp.OpaqueOrder {
		ot := cp.Opaques[name]
		writeField(h, name)
		if ot != nil {
			writeField(h, ot.GoPkg)
			writeField(h, ot.GoType)
			writeBool(h, ot.IsPointer)
		}
	}

	writeField(h, "schemas")
	for _, name := range cp.SchemaOrder {
		sc := cp.Schemas[name]
		writeField(h, name)
		if sc != nil {
			writeField(h, sc.File)
			for _, f := range sc.Fields {
				writeField(h, f.Path)
				writeBool(h, f.Optional)
				writeResolvedType(h, f.Type)
			}
		}
	}

	writeField(h, "tags")
	for _, name := range cp.TagOrder {
		writeField(h, name)
		base := checker.TagBaseName(name)
		writeField(h, cp.TagParams[base])
		if td := cp.TagDecls[base]; td != nil && td.Proves != nil {
			writeExpr(h, td.Proves)
		}
		if parents := cp.TagParents[base]; len(parents) > 0 {
			writeField(h, "scoped_under:"+strings.Join(parents, ","))
		}
	}

	writeField(h, "terminals")
	for _, term := range cp.Terminals {
		writeField(h, strings.Join(term, ","))
	}

	writeField(h, "invariants")
	for _, name := range cp.InvariantOrder {
		inv := cp.Invariants[name]
		writeField(h, name)
		if inv != nil {
			writeField(h, inv.ExprText)
		}
	}

	writeField(h, "consts")
	for _, name := range cp.ConstOrder {
		ci := cp.Consts[name]
		writeField(h, name)
		if ci != nil {
			writeResolvedType(h, ci.Type)
			if ci.Decl != nil {
				writeExpr(h, ci.Decl.Value)
			}
		}
	}

	writeField(h, "externs")
	for _, name := range cp.ExternOrder {
		ei := cp.Externs[name]
		writeField(h, name)
		if ei != nil && ei.Decl != nil {
			writeField(h, ei.Decl.GoPkg)
			writeField(h, ei.Decl.GoSymbol)
			writeBool(h, ei.Decl.Pure)
			writeField(h, ei.Decl.LiftMode)
			for _, p := range ei.Params {
				writeResolvedType(h, p)
			}
			writeResolvedType(h, ei.Return)
		}
	}

	writeField(h, "func_sigs")
	for _, name := range cp.FuncOrder {
		fi := cp.Funcs[name]
		writeField(h, name)
		if fi != nil && fi.Decl != nil {
			writeBool(h, fi.Decl.IsFlow)
			for i, p := range fi.Decl.Params {
				writeField(h, p.Name)
				if i < len(fi.Params) {
					writeResolvedType(h, fi.Params[i])
				}
			}
			writeResolvedType(h, fi.Return)
			writeField(h, strings.Join(fi.Reads, ","))
			writeField(h, strings.Join(fi.Writes, ","))
			writeField(h, strings.Join(fi.Requires, ","))
			writeField(h, strings.Join(fi.Consumes, ","))
			writeField(h, strings.Join(fi.Produces, ","))
		}
	}

	return hex.EncodeToString(h.Sum(nil))
}

// ProgramDeclFingerprint hashes all top-level non-body declarations directly from an
// unchecked AST Program so incremental `check` can decide whether declaration tables
// changed before running a full type check.
func ProgramDeclFingerprint(prog *ast.Program) string {
	h := sha256.New()
	writeField(h, queryFormatVersion)
	writeField(h, "ast_decls")
	if prog == nil {
		return hex.EncodeToString(h.Sum(nil))
	}
	for _, f := range prog.Files {
		writeBool(h, f.IsStdlib)
		for _, td := range f.Terminals {
			writeField(h, "file_terminal")
			writeField(h, strings.Join(td.Tags, ","))
		}
		for _, d := range f.Decls {
			switch x := d.(type) {
			case *ast.ImportDecl:
				writeField(h, "import")
				writeField(h, x.Path)
			case *ast.OpaqueTypeDecl:
				writeField(h, "opaque")
				writeField(h, x.Name)
				writeField(h, x.GoPkg)
				writeField(h, x.GoType)
				writeBool(h, x.IsPointer)
			case *ast.TypeDecl:
				writeField(h, "type")
				writeField(h, x.Name)
				writeTypeRef(h, x.Body)
				for _, a := range x.Accepts {
					writeLiteral(h, a)
				}
				for _, r := range x.Rejects {
					writeLiteral(h, r)
				}
			case *ast.StructDecl:
				writeField(h, "struct")
				writeField(h, x.Name)
				for _, sf := range x.Fields {
					writeField(h, sf.Name)
					writeTypeRef(h, sf.Type)
				}
			case *ast.SchemaDecl:
				writeField(h, "schema")
				writeField(h, x.Name)
				writeField(h, x.File)
				for _, sf := range x.Fields {
					writeField(h, sf.Name)
					writeTypeRef(h, sf.Type)
				}
			case *ast.TagDecl:
				writeField(h, "tag")
				writeField(h, x.Name)
				writeField(h, x.Param)
				for _, tp := range x.Params {
					writeField(h, tp.Name)
					writeTypeRef(h, tp.Type)
				}
				writeExpr(h, x.Proves)
				if len(x.ScopedUnder) > 0 {
					ps := append([]string(nil), x.ScopedUnder...)
					sort.Strings(ps)
					writeField(h, "scoped_under:"+strings.Join(ps, ","))
				}
			case *ast.TerminalDecl:
				writeField(h, "terminal")
				writeField(h, strings.Join(x.Tags, ","))
			case *ast.InvariantDecl:
				writeField(h, "invariant")
				writeField(h, x.Name)
				writeExpr(h, x.Expr)
			case *ast.ConstDecl:
				writeField(h, "const")
				writeField(h, x.Name)
				writeTypeRef(h, x.Type)
				writeExpr(h, x.Value)
			case *ast.ExternDecl:
				writeField(h, "extern")
				writeField(h, x.LocalName)
				writeField(h, x.GoPkg)
				writeField(h, x.GoSymbol)
				writeBool(h, x.Pure)
				writeField(h, x.LiftMode)
				writeField(h, x.ReturnGoType)
				for _, ep := range x.Params {
					writeField(h, ep.Name)
					writeTypeRef(h, ep.Type)
					writeField(h, ep.GoType)
				}
				writeTypeRef(h, x.Return)
			case *ast.FuncDecl:
				writeField(h, "func_sig")
				writeField(h, x.Name)
				writeBool(h, x.IsFlow)
				for _, p := range x.Params {
					writeField(h, p.Name)
					writeTypeRef(h, p.Type)
				}
				writeTypeRef(h, x.Return)
				for _, cr := range x.Reads {
					writeField(h, "read:"+cr.Schema+"."+cr.Key)
				}
				for _, cr := range x.Writes {
					writeField(h, "write:"+cr.Schema+"."+cr.Key)
				}
				writeField(h, strings.Join(x.Requires, ","))
				writeField(h, strings.Join(x.Consumes, ","))
				writeField(h, strings.Join(x.Produces, ","))
			}
		}
	}
	return hex.EncodeToString(h.Sum(nil))
}

// ProgramFuncMap returns a map of function name -> FuncDecl and deterministic order.
func ProgramFuncMap(prog *ast.Program) (map[string]*ast.FuncDecl, []string) {
	out := make(map[string]*ast.FuncDecl)
	var order []string
	if prog == nil {
		return out, nil
	}
	for _, f := range prog.Files {
		for _, d := range f.Decls {
			if fn, ok := d.(*ast.FuncDecl); ok {
				out[fn.Name] = fn
				order = append(order, fn.Name)
			}
		}
	}
	return out, order
}

// FlowClosureBodyFingerprint computes a deterministic hash covering fnName's body
// plus the bodies of all pure helper functions transitively called by fnName
// (because tag-proof / SMT encoders inline pure helper calls).
func FlowClosureBodyFingerprint(cp *checker.CheckedProgram, fnName string) string {
	h := sha256.New()
	writeField(h, queryFormatVersion)
	writeField(h, "flow_closure")
	if cp == nil {
		return hex.EncodeToString(h.Sum(nil))
	}
	visited := make(map[string]bool)
	var names []string
	var dfs func(string)
	dfs = func(name string) {
		if visited[name] {
			return
		}
		fi := cp.Funcs[name]
		if fi == nil || fi.Decl == nil {
			return
		}
		visited[name] = true
		names = append(names, name)
		for _, callee := range cp.CallGraph[name] {
			if cfi := cp.Funcs[callee]; cfi != nil && cfi.Decl != nil && !cfi.Decl.IsFlow {
				dfs(callee)
			}
		}
	}
	dfs(fnName)
	sort.Strings(names)
	writeField(h, strconv.Itoa(len(names)))
	for _, n := range names {
		writeField(h, n)
		writeField(h, FuncBodyFingerprint(cp.Funcs[n].Decl))
	}
	return hex.EncodeToString(h.Sum(nil))
}

// AffectedFuncs computes which functions must be recomputed given previous and
// current body hashes along with the call graph. When declChanged is true, all
// functions are marked affected.
func AffectedFuncs(declChanged bool, prevBodies, currBodies map[string]string, callGraph map[string][]string, funcOrder []string) []string {
	if declChanged {
		out := make([]string, len(funcOrder))
		copy(out, funcOrder)
		return out
	}
	changed := make(map[string]bool)
	for _, name := range funcOrder {
		if prevBodies[name] != currBodies[name] {
			changed[name] = true
		}
	}
	if len(changed) == 0 {
		return nil
	}
	// Build reverse call graph (callee -> callers) so callers of modified pure
	// helpers are also marked affected for downstream proofs/inlining.
	rev := make(map[string][]string)
	for caller, callees := range callGraph {
		for _, callee := range callees {
			rev[callee] = append(rev[callee], caller)
		}
	}
	affected := make(map[string]bool, len(changed))
	queue := make([]string, 0, len(changed))
	for name := range changed {
		affected[name] = true
		queue = append(queue, name)
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, caller := range rev[cur] {
			if !affected[caller] {
				affected[caller] = true
				queue = append(queue, caller)
			}
		}
	}
	var out []string
	for _, name := range funcOrder {
		if affected[name] {
			out = append(out, name)
		}
	}
	return out
}
