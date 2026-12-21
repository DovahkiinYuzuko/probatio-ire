package prove

import (
	"context"
	"fmt"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/smt"
	"strings"
)

func severityRank(sev string) int {
	switch sev {
	case "HIGH":
		return 0
	case "MEDIUM":
		return 1
	case "LOW":
		return 2
	default:
		return 3
	}
}

func formatAuditPos(pos ast.Pos) string {
	if pos.File == "" {
		return ""
	}
	if pos.Line > 0 {
		return fmt.Sprintf("%s:%d", filepath.Base(pos.File), pos.Line)
	}
	return filepath.Base(pos.File)
}

func isSensitiveTagName(name string) bool {
	low := strings.ToLower(name)
	for _, kw := range sensitiveTagKeywords {
		if strings.Contains(low, kw) {
			return true
		}
	}
	return false
}

func classifyTagProves(ctx context.Context, cp *checker.CheckedProgram, base string, pred ast.Expr, solverBin string) smt.PredicateVacuity {
	if solverBin != "" {
		return smt.CheckPredicateVacuity(ctx, cp, base, solverBin)
	}
	if lit, ok := pred.(*ast.LitExpr); ok && lit.Lit.Kind == ast.LitBool {
		if lit.Lit.Bool {
			return smt.PredicateVacuity{Status: "VACUOUS_TRUE"}
		}
		return smt.PredicateVacuity{Status: "UNSAT"}
	}
	return smt.PredicateVacuity{Status: "UNVERIFIED", Detail: "solver not configured"}
}

func allTransitiveWritesGated(cp *checker.CheckedProgram, start string) bool {
	visited := map[string]bool{start: true}
	queue := []string{start}
	foundGated := false
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		curHasWritingFlowCallee := false
		for _, callee := range cp.CallGraph[cur] {
			fi := cp.Funcs[callee]
			if fi == nil || fi.Decl == nil || !fi.Decl.IsFlow {
				continue
			}
			if len(fi.Writes) > 0 {
				curHasWritingFlowCallee = true
			}
			if visited[callee] {
				continue
			}
			visited[callee] = true
			if len(fi.Requires) > 0 || len(fi.Consumes) > 0 {
				if len(fi.Writes) > 0 {
					foundGated = true
				}
				continue
			}
			if fi.Decl.Body == nil || blockHasDirectEmit(fi.Decl.Body) {
				if len(fi.Writes) > 0 || (fi.Decl.Body != nil && blockHasDirectEmit(fi.Decl.Body)) {
					return false
				}
				continue
			}
			queue = append(queue, callee)
		}
		if cur != start {
			if cfi := cp.Funcs[cur]; cfi != nil && len(cfi.Writes) > 0 && !curHasWritingFlowCallee {
				return false
			}
		}
	}
	return foundGated
}

func blockHasDirectEmit(blk *ast.BlockStmt) bool {
	found := false
	var walkBlock func(*ast.BlockStmt)
	var walkExpr func(ast.Expr)
	walkExpr = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch x := e.(type) {
		case *ast.MatchExpr:
			walkExpr(x.Subject)
			for i := range x.Arms {
				walkBlock(x.Arms[i].Body)
				walkExpr(x.Arms[i].Expr)
			}
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.TryExpr:
			walkExpr(x.X)
		case *ast.CallExpr:
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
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
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil || found {
			return
		}
		for _, s := range b.Stmts {
			switch x := s.(type) {
			case *ast.EmitStmt:
				found = true
				return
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
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			}
		}
	}
	walkBlock(blk)
	return found
}

func isAuditSchemaGetCall(cp *checker.CheckedProgram, e ast.Expr) bool {
	call, ok := e.(*ast.CallExpr)
	if !ok || len(call.Args) != 0 {
		return false
	}
	parts, ok := ast.FlattenFieldChain(call.Fun)
	if !ok || len(parts) < 3 || parts[len(parts)-1] != "get" {
		return false
	}
	_, exists := cp.Schemas[parts[0]]
	return exists
}

func blockHasGateCheck(cp *checker.CheckedProgram, blk *ast.BlockStmt) bool {
	found := false
	var walkBlock func(*ast.BlockStmt)
	var walkExpr func(ast.Expr)
	walkExpr = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch x := e.(type) {
		case *ast.MatchExpr:
			found = true
		case *ast.TryExpr:
			if !isAuditSchemaGetCall(cp, x.X) {
				found = true
				return
			}
		case *ast.CallExpr:
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if id.Name == "Err" {
					found = true
					return
				}
				if fi := cp.Funcs[id.Name]; fi != nil && fi.Decl.IsFlow {
					found = true
					return
				}
				if _, isExt := cp.Externs[id.Name]; isExt {
					found = true
					return
				}
			}
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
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
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil || found {
			return
		}
		for _, s := range b.Stmts {
			switch x := s.(type) {
			case *ast.IfStmt, *ast.WhileStmt, *ast.ForInStmt:
				found = true
				return
			case *ast.BlockStmt:
				walkBlock(x)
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
			}
		}
	}
	walkBlock(blk)
	return found
}
