package smt

import (
	"context"
	"fmt"
	"math"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

// TagProofResult records the verification outcome of one flow's obligation to
// establish a `tag Name(...) proves (<expr>)` predicate on every Ok return path.
type TagProofResult struct {
	Flow           string            `json:"flow"`
	Tag            string            `json:"tag"`
	Predicate      string            `json:"predicate"`
	File           string            `json:"file"`
	Line           int               `json:"line"`
	Status         string            `json:"status"` // "PROVED", "COUNTEREXAMPLE", "UNVERIFIED"
	Method         string            `json:"method,omitempty"`
	Counterexample map[string]string `json:"counterexample,omitempty"`
	Detail         string            `json:"detail,omitempty"`
}

type tagProofTask struct {
	fi       *checker.FuncInfo
	td       *ast.TagDecl
	prodRef  string
	predText string
}

func collectFlowTagProofTasks(cp *checker.CheckedProgram, fi *checker.FuncInfo) []tagProofTask {
	if cp == nil || fi == nil || fi.Decl == nil || !fi.Decl.IsFlow || cp.Core == nil || cp.Core.Funcs[fi.Decl.Name] == nil {
		return nil
	}
	var tasks []tagProofTask
	for _, prod := range fi.Produces {
		base := checker.TagBaseName(prod)
		td := cp.TagDecls[base]
		if td == nil || td.Proves == nil {
			continue
		}
		predText := cp.TagProvesText[base]
		if predText == "" {
			predText = ast.FormatExpr(td.Proves)
		}
		tasks = append(tasks, tagProofTask{
			fi:       fi,
			td:       td,
			prodRef:  prod,
			predText: predText,
		})
	}
	return tasks
}

// CheckFlowTagProofs evaluates `proves (<expr>)` contracts for a single flow
// producing predicate-carrying tags.
func CheckFlowTagProofs(ctx context.Context, cp *checker.CheckedProgram, flowName, solverBin string) []TagProofResult {
	if cp == nil {
		return nil
	}
	tasks := collectFlowTagProofTasks(cp, cp.Funcs[flowName])
	if len(tasks) == 0 {
		return nil
	}
	out := make([]TagProofResult, len(tasks))
	for i, tk := range tasks {
		out[i] = checkOneFlowTagProof(ctx, cp, tk.fi, tk.td, tk.prodRef, tk.predText, solverBin)
	}
	return out
}

// CheckFlowTagProofsAllProved reports whether flowName produces at least one
// predicate-carrying tag and every one of them verifies as PROVED, short-circuiting
// on the first non-PROVED obligation.
func CheckFlowTagProofsAllProved(ctx context.Context, cp *checker.CheckedProgram, flowName, solverBin string) bool {
	if cp == nil {
		return false
	}
	tasks := collectFlowTagProofTasks(cp, cp.Funcs[flowName])
	if len(tasks) == 0 {
		return false
	}
	for _, tk := range tasks {
		res := checkOneFlowTagProof(ctx, cp, tk.fi, tk.td, tk.prodRef, tk.predText, solverBin)
		if res.Status != "PROVED" {
			return false
		}
	}
	return true
}

// CheckTagProofs evaluates `proves (<expr>)` contracts for every flow producing a
// predicate-carrying tag. It runs a lightweight sound symbolic path discharger
// first and, when solverBin is non-empty, sends unresolved obligations to the
// external SMT-LIB2 solver in QF_BV (in parallel across a bounded worker pool,
// preserving deterministic declaration order).
func CheckTagProofs(ctx context.Context, cp *checker.CheckedProgram, solverBin string) []TagProofResult {
	if cp == nil {
		return nil
	}
	var tasks []tagProofTask
	for _, fname := range cp.FuncOrder {
		tasks = append(tasks, collectFlowTagProofTasks(cp, cp.Funcs[fname])...)
	}
	if len(tasks) == 0 {
		return nil
	}
	out := make([]TagProofResult, len(tasks))
	if solverBin == "" || len(tasks) == 1 {
		for i, tk := range tasks {
			out[i] = checkOneFlowTagProof(ctx, cp, tk.fi, tk.td, tk.prodRef, tk.predText, solverBin)
		}
		return out
	}

	isLean := IsLeanBVSolver(solverBin)
	if !isLean {
		_, _, _ = resolveSolverMetadata(solverBin)
	}
	workers := runtime.GOMAXPROCS(0)
	if workers < 1 {
		workers = 1
	}
	if len(tasks) < workers {
		workers = len(tasks)
	}
	if isLean && workers > 4 {
		workers = 4
	}
	if !isLean && !HasSolverPool(ctx, solverBin) {
		pool := NewSolverPool(solverBin, workers)
		defer pool.Close()
		ctx = WithSolverPool(ctx, pool)
	}
	if workers == 1 {
		for i, tk := range tasks {
			out[i] = checkOneFlowTagProof(ctx, cp, tk.fi, tk.td, tk.prodRef, tk.predText, solverBin)
		}
		return out
	}
	jobs := make(chan int, len(tasks))
	for i := range tasks {
		jobs <- i
	}
	close(jobs)
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for idx := range jobs {
				tk := tasks[idx]
				out[idx] = checkOneFlowTagProof(ctx, cp, tk.fi, tk.td, tk.prodRef, tk.predText, solverBin)
			}
		}()
	}
	wg.Wait()
	return out
}

func checkOneFlowTagProof(ctx context.Context, cp *checker.CheckedProgram, fi *checker.FuncInfo, td *ast.TagDecl, prodRef, predText, solverBin string) TagProofResult {
	res := TagProofResult{
		Flow:      fi.Decl.Name,
		Tag:       prodRef,
		Predicate: predText,
		File:      filepath.Base(fi.Decl.Pos.File),
		Line:      fi.Decl.Pos.Line,
	}

	// Build tag param -> flow param substitution map (names).
	tagParamNames := cp.TagParamNames[td.Name]
	argNames := checker.TagArgNames(prodRef)
	paramSubst := make(map[string]string, len(tagParamNames))
	for i := 0; i < len(tagParamNames) && i < len(argNames); i++ {
		paramSubst[tagParamNames[i]] = argNames[i]
	}

	// 1. Lightweight sound straight-line path fact discharger (no external solver needed).
	bRes, bDetail, bCE := tryBuiltinTagProof(cp, fi, td.Proves, paramSubst)
	if bRes == triTrue {
		res.Status = "PROVED"
		res.Method = "builtin"
		return res
	}

	// 2. If no external solver is configured, return COUNTEREXAMPLE whenever a reachable
	// domain-witnessed Ok exit violates the predicate; otherwise stay UNVERIFIED (sound).
	if solverBin == "" {
		if bRes == triFalse {
			res.Status = "COUNTEREXAMPLE"
			res.Method = "builtin"
			res.Detail = bDetail
			res.Counterexample = bCE
			return res
		}
		res.Status = "UNVERIFIED"
		res.Detail = "requires --solver (e.g. z3) to discharge predicate"
		return res
	}

	// 3. Encode into SMT-LIB2 (QF_BV by default; QF_SLIA or ALL when string constraints/len are present).
	unit, strDecode, unsupNotes, errMsg := encodeFlowTagProof(cp, fi, td, paramSubst)
	if errMsg != "" {
		if bRes == triFalse {
			res.Status = "COUNTEREXAMPLE"
			res.Method = "builtin"
			res.Detail = bDetail
			res.Counterexample = bCE
			return res
		}
		res.Status = "UNVERIFIED"
		res.Detail = errMsg
		return res
	}
	if len(unit.VCs) == 0 {
		// No Ok exit path exists; vacuously true.
		res.Status = "PROVED"
		res.Method = "solver"
		return res
	}
	if IsLeanBVSolver(solverBin) && unit.Logic != "" && unit.Logic != "QF_BV" {
		if bRes == triFalse && len(unsupNotes) == 0 {
			res.Status = "COUNTEREXAMPLE"
			res.Method = "builtin"
			res.Detail = bDetail
			res.Counterexample = bCE
			return res
		}
		res.Status = "UNVERIFIED"
		res.Detail = fmt.Sprintf("lean-bv-decide supports pure QF_BV tag proofs only (got %s)", unit.Logic)
		return res
	}
	fr := CheckUnit(ctx, solverBin, unit)
	res.Status = fr.Status
	res.Method = "solver"
	if fr.Status == "COUNTEREXAMPLE" {
		if len(unsupNotes) > 0 {
			// Over-approximated assumptions (e.g. unsupported regex features) cannot witness a genuine counterexample.
			res.Status = "UNVERIFIED"
			res.Detail = strings.Join(unsupNotes, "; ")
			return res
		}
		for _, vr := range fr.Results {
			if vr.Status == "COUNTEREXAMPLE" {
				ce := make(map[string]string, len(vr.Counterexample))
				for k, v := range vr.Counterexample {
					if dec, isStr := strDecode[k]; isStr {
						if iv, err := strconv.ParseInt(v, 10, 64); err == nil {
							if s, ok := dec[iv]; ok {
								ce[k] = strconv.Quote(s)
								continue
							}
						}
						ce[k] = "<other string>"
						continue
					}
					ce[k] = v
				}
				res.Counterexample = ce
				break
			}
		}
	} else if fr.Status == "UNVERIFIED" {
		if bRes == triFalse && len(unsupNotes) == 0 {
			res.Status = "COUNTEREXAMPLE"
			res.Method = "builtin"
			res.Detail = bDetail
			res.Counterexample = bCE
			return res
		}
		var details []string
		details = append(details, unsupNotes...)
		for _, vr := range fr.Results {
			if vr.Detail != "" {
				details = append(details, vr.Detail)
			}
		}
		if len(details) > 0 {
			res.Detail = strings.Join(details, "; ")
		}
	}
	return res
}

func evalFlowIntConst(cp *checker.CheckedProgram, expr ast.Expr) (int64, bool) {
	switch x := expr.(type) {
	case *ast.LitExpr:
		if x.Lit.Kind == ast.LitInt {
			return x.Lit.Int, true
		}
	case *ast.UnaryExpr:
		if x.Op == "-" {
			if v, ok := evalFlowIntConst(cp, x.X); ok && v != math.MinInt64 {
				return -v, true
			}
		}
	case *ast.IdentExpr:
		if sid, ok := cp.IdentSymID[x]; ok && sid > 0 {
			return 0, false
		}
		if ci, ok := cp.Consts[x.Name]; ok && ci.Value != nil && ci.Value.Kind == ast.LitInt {
			return ci.Value.Int, true
		}
	}
	return 0, false
}

func matchStringLenCall(cp *checker.CheckedProgram, expr ast.Expr) (ast.Expr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil, false
	}
	id, ok := call.Fun.(*ast.IdentExpr)
	if !ok || id.Name != "len" || (cp != nil && cp.IdentSymID[id] != 0) {
		return nil, false
	}
	arg := call.Args[0]
	if t := cp.ExprTypes[arg]; t != nil && t.PrimitiveKind() == types.KString {
		return arg, true
	}
	if lit, ok := arg.(*ast.LitExpr); ok && lit.Lit.Kind == ast.LitString {
		return arg, true
	}
	return nil, false
}

func typeHasStringConstraints(t *types.Type) bool {
	if t != nil && t.Kind == types.KOption {
		t = t.Elem
	}
	return t != nil && t.Kind == types.KNamed && t.Base == types.KString && !t.IsUnion && len(t.Constraints) > 0
}

func flowNeedsNativeStrings(cp *checker.CheckedProgram, fi *checker.FuncInfo, td *ast.TagDecl) bool {
	for _, ref := range cp.TagProvesReads[td.Name] {
		scName, keyPath, _ := strings.Cut(ref, ".")
		if sc := cp.Schemas[scName]; sc != nil {
			if fld, ok := sc.FieldMap[keyPath]; ok && typeHasStringConstraints(fld.Type) {
				return true
			}
		}
	}
	for _, pt := range fi.Params {
		if typeHasStringConstraints(pt) {
			return true
		}
	}
	found := false
	var visitProvesExpr func(ast.Expr)
	visitProvesExpr = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		if typeHasStringConstraints(cp.ExprTypes[e]) {
			found = true
			return
		}
		switch x := e.(type) {
		case *ast.UnaryExpr:
			visitProvesExpr(x.X)
		case *ast.BinaryExpr:
			switch x.Op {
			case "+", "<", "<=", ">", ">=":
				if isStringExpr(cp, x.X) || isStringExpr(cp, x.Y) {
					found = true
					return
				}
			}
			visitProvesExpr(x.X)
			visitProvesExpr(x.Y)
		case *ast.FieldExpr:
			visitProvesExpr(x.X)
		}
	}
	visitProvesExpr(td.Proves)
	if found || cp.Core == nil || cp.Core.Funcs[fi.Decl.Name] == nil {
		return found
	}

	var visitCoreStmts func([]checker.CoreStmt)
	visitCoreStmts = func(stmts []checker.CoreStmt) {
		for i := range stmts {
			if found {
				return
			}
			s := &stmts[i]
			if typeHasStringConstraints(s.Type) {
				found = true
				return
			}
			for _, a := range s.Args {
				if typeHasStringConstraints(a.Type) {
					found = true
					return
				}
			}
			switch s.Op {
			case checker.CoreOpCall:
				if s.CallKind == checker.CoreCallBuiltin && s.Text == "len" && len(s.Args) == 1 &&
					s.Args[0].Type != nil && s.Args[0].Type.PrimitiveKind() == types.KString {
					found = true
					return
				}
			case checker.CoreOpBinary:
				switch s.Text {
				case "+", "<", "<=", ">", ">=":
					if (len(s.Args) > 0 && s.Args[0].Type != nil && s.Args[0].Type.PrimitiveKind() == types.KString) ||
						(len(s.Args) > 1 && s.Args[1].Type != nil && s.Args[1].Type.PrimitiveKind() == types.KString) {
						found = true
						return
					}
				}
			case checker.CoreOpSchemaRead:
				if sc := cp.Schemas[s.Schema]; sc != nil {
					if fld, ok := sc.FieldMap[s.Key]; ok && typeHasStringConstraints(fld.Type) {
						found = true
						return
					}
				}
			case checker.CoreOpEmit:
				if s.EmitKind == ast.EmitSet {
					if sc := cp.Schemas[s.Schema]; sc != nil {
						if fld, ok := sc.FieldMap[s.Key]; ok && typeHasStringConstraints(fld.Type) {
							found = true
							return
						}
					}
				}
			}
			visitCoreStmts(s.RHSPrep)
			for j := range s.Branches {
				visitCoreStmts(s.Branches[j].Prep)
				visitCoreStmts(s.Branches[j].Body)
			}
			visitCoreStmts(s.Else)
			visitCoreStmts(s.LoopPrep)
			visitCoreStmts(s.Body)
			for j := range s.Arms {
				visitCoreStmts(s.Arms[j].Body)
			}
		}
	}
	visitCoreStmts(cp.Core.Funcs[fi.Decl.Name].Body)
	return found
}

func encodeBinOp(op, l, r string, lt *types.Type) string {
	switch op {
	case "&&":
		return smtAnd(l, r)
	case "||":
		return smtOr(l, r)
	case "==":
		return fmt.Sprintf("(= %s %s)", l, r)
	case "!=":
		return fmt.Sprintf("(not (= %s %s))", l, r)
	case "<":
		return fmt.Sprintf("(bvslt %s %s)", l, r)
	case "<=":
		return fmt.Sprintf("(bvsle %s %s)", l, r)
	case ">":
		return fmt.Sprintf("(bvsgt %s %s)", l, r)
	case ">=":
		return fmt.Sprintf("(bvsge %s %s)", l, r)
	case "+":
		return fmt.Sprintf("(bvadd %s %s)", l, r)
	case "-":
		return fmt.Sprintf("(bvsub %s %s)", l, r)
	case "*":
		return fmt.Sprintf("(bvmul %s %s)", l, r)
	case "/":
		return fmt.Sprintf("(bvsdiv %s %s)", l, r)
	case "%":
		return fmt.Sprintf("(bvsrem %s %s)", l, r)
	default:
		_ = lt
		return "false"
	}
}

func matchSchemaGetCall(cp *checker.CheckedProgram, e ast.Expr) (string, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || len(call.Args) != 0 {
		return "", false
	}
	parts, ok := ast.FlattenFieldChain(call.Fun)
	if !ok || len(parts) < 3 || parts[len(parts)-1] != "get" {
		return "", false
	}
	if _, isSchema := cp.Schemas[parts[0]]; !isSchema {
		return "", false
	}
	return parts[0] + "." + strings.Join(parts[1:len(parts)-1], "."), true
}

func unwrapCall(e ast.Expr) *ast.CallExpr {
	if tr, ok := e.(*ast.TryExpr); ok {
		e = tr.X
	}
	c, _ := e.(*ast.CallExpr)
	return c
}

func resolveFlowCallee(cp *checker.CheckedProgram, call *ast.CallExpr) *checker.FuncInfo {
	id, ok := call.Fun.(*ast.IdentExpr)
	if !ok {
		return nil
	}
	fi := cp.Funcs[id.Name]
	if fi == nil || !fi.Decl.IsFlow {
		return nil
	}
	return fi
}

func isOkConstructor(cp *checker.CheckedProgram, e ast.Expr) bool {
	c, ok := e.(*ast.CallExpr)
	if !ok {
		return false
	}
	id, ok := c.Fun.(*ast.IdentExpr)
	return ok && id.Name == "Ok" && (cp == nil || cp.IdentSymID[id] == 0)
}

func isErrConstructor(cp *checker.CheckedProgram, e ast.Expr) bool {
	c, ok := e.(*ast.CallExpr)
	if !ok {
		return false
	}
	id, ok := c.Fun.(*ast.IdentExpr)
	return ok && id.Name == "Err" && (cp == nil || cp.IdentSymID[id] == 0)
}

func schemaCapOverlaps(writeCap, readCap string) bool {
	ws, wk, _ := strings.Cut(writeCap, ".")
	rs, rk, _ := strings.Cut(readCap, ".")
	if ws != rs {
		return false
	}
	return wk == "" || rk == "" || wk == rk || strings.HasPrefix(wk, rk+".") || strings.HasPrefix(rk, wk+".")
}

func exprType(cp *checker.CheckedProgram, e ast.Expr) *types.Type {
	if e == nil {
		return nil
	}
	if cp != nil {
		if t := cp.ExprTypes[e]; t != nil {
			return t
		}
	}
	switch x := e.(type) {
	case *ast.LitExpr:
		switch x.Lit.Kind {
		case ast.LitInt:
			return types.TInt
		case ast.LitFloat:
			return types.TFloat
		case ast.LitBool:
			return types.TBool
		case ast.LitString:
			return types.TString
		}
	case *ast.InterpExpr:
		return types.TString
	case *ast.IdentExpr:
		if cp != nil {
			if sid, ok := cp.IdentSymID[x]; ok && sid > 0 {
				return nil
			}
			if ci, ok := cp.Consts[x.Name]; ok && ci != nil && ci.Type != nil {
				return ci.Type
			}
		}
	case *ast.FieldExpr:
		if cp != nil {
			if parts, ok := ast.FlattenFieldChain(x); ok && len(parts) >= 2 {
				return schemaFieldType(cp, parts[0]+"."+strings.Join(parts[1:], "."))
			}
		}
	case *ast.TryExpr:
		if cp != nil {
			if capPath, ok := matchSchemaGetCall(cp, x.X); ok {
				return schemaFieldType(cp, capPath)
			}
		}
	}
	return nil
}

func isStringExpr(cp *checker.CheckedProgram, e ast.Expr) bool {
	t := exprType(cp, e)
	return t != nil && t.PrimitiveKind() == types.KString
}

// collectFlowCalls returns every nested *ast.CallExpr resolving to a flow inside expr in post-order.
func collectFlowCalls(cp *checker.CheckedProgram, expr ast.Expr) []*ast.CallExpr {
	if cp == nil || expr == nil {
		return nil
	}
	var out []*ast.CallExpr
	var walkExpr func(ast.Expr)
	var walkBlock func(*ast.BlockStmt)
	walkExpr = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *ast.CallExpr:
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
			}
			if resolveFlowCallee(cp, x) != nil {
				out = append(out, x)
			}
		case *ast.TryExpr:
			walkExpr(x.X)
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.InterpExpr:
			for _, part := range x.Parts {
				if part.IsExpr {
					walkExpr(part.Expr)
				}
			}
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ast.WithExpr:
			walkExpr(x.Base)
			for _, u := range x.Updates {
				walkExpr(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkExpr(en.Key)
				walkExpr(en.Value)
			}
		case *ast.MatchExpr:
			walkExpr(x.Subject)
			for i := range x.Arms {
				walkBlock(x.Arms[i].Body)
				walkExpr(x.Arms[i].Expr)
			}
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil {
			return
		}
		for _, s := range b.Stmts {
			switch x := s.(type) {
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.EmitStmt:
				walkExpr(x.KeyExp)
				walkExpr(x.Value)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			case *ast.BlockStmt:
				walkBlock(x)
			case *ast.IfStmt:
				for _, br := range x.Branches {
					walkExpr(br.Cond)
					walkBlock(br.Body)
				}
				walkBlock(x.Else)
			case *ast.WhileStmt:
				walkExpr(x.Cond)
				walkBlock(x.Body)
			case *ast.ForInStmt:
				walkExpr(x.Iter)
				walkBlock(x.Body)
			}
		}
	}
	walkExpr(expr)
	return out
}

func exprContainsMatch(e ast.Expr) bool {
	if e == nil {
		return false
	}
	switch x := e.(type) {
	case *ast.MatchExpr:
		return true
	case *ast.CallExpr:
		if exprContainsMatch(x.Fun) {
			return true
		}
		for _, a := range x.Args {
			if exprContainsMatch(a) {
				return true
			}
		}
	case *ast.TryExpr:
		return exprContainsMatch(x.X)
	case *ast.UnaryExpr:
		return exprContainsMatch(x.X)
	case *ast.BinaryExpr:
		return exprContainsMatch(x.X) || exprContainsMatch(x.Y)
	case *ast.FieldExpr:
		return exprContainsMatch(x.X)
	case *ast.InterpExpr:
		for _, p := range x.Parts {
			if p.IsExpr && exprContainsMatch(p.Expr) {
				return true
			}
		}
	case *ast.StructLitExpr:
		for _, f := range x.Fields {
			if exprContainsMatch(f.Value) {
				return true
			}
		}
	case *ast.WithExpr:
		if exprContainsMatch(x.Base) {
			return true
		}
		for _, u := range x.Updates {
			if exprContainsMatch(u.Value) {
				return true
			}
		}
	case *ast.ListLitExpr:
		for _, el := range x.Elems {
			if exprContainsMatch(el) {
				return true
			}
		}
	case *ast.MapLitExpr:
		for _, en := range x.Entries {
			if exprContainsMatch(en.Key) || exprContainsMatch(en.Value) {
				return true
			}
		}
	}
	return false
}

func exprHasOpaqueTry(cp *checker.CheckedProgram, e ast.Expr) bool {
	if e == nil {
		return false
	}
	switch x := e.(type) {
	case *ast.TryExpr:
		if _, ok := matchSchemaGetCall(cp, x.X); !ok {
			return true
		}
		return exprHasOpaqueTry(cp, x.X)
	case *ast.MatchExpr:
		return exprHasOpaqueTry(cp, x.Subject)
	case *ast.CallExpr:
		if exprHasOpaqueTry(cp, x.Fun) {
			return true
		}
		for _, a := range x.Args {
			if exprHasOpaqueTry(cp, a) {
				return true
			}
		}
	case *ast.UnaryExpr:
		return exprHasOpaqueTry(cp, x.X)
	case *ast.BinaryExpr:
		return exprHasOpaqueTry(cp, x.X) || exprHasOpaqueTry(cp, x.Y)
	case *ast.FieldExpr:
		return exprHasOpaqueTry(cp, x.X)
	case *ast.InterpExpr:
		for _, p := range x.Parts {
			if p.IsExpr && exprHasOpaqueTry(cp, p.Expr) {
				return true
			}
		}
	case *ast.StructLitExpr:
		for _, f := range x.Fields {
			if exprHasOpaqueTry(cp, f.Value) {
				return true
			}
		}
	case *ast.WithExpr:
		if exprHasOpaqueTry(cp, x.Base) {
			return true
		}
		for _, u := range x.Updates {
			if exprHasOpaqueTry(cp, u.Value) {
				return true
			}
		}
	case *ast.ListLitExpr:
		for _, el := range x.Elems {
			if exprHasOpaqueTry(cp, el) {
				return true
			}
		}
	case *ast.MapLitExpr:
		for _, en := range x.Entries {
			if exprHasOpaqueTry(cp, en.Key) || exprHasOpaqueTry(cp, en.Value) {
				return true
			}
		}
	}
	return false
}
