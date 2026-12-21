package checker

import (
	"probatio-ire/internal/ast"
	"probatio-ire/internal/types"
)

// CollectFlowCallsInExpr walks every subexpression (and embedded match arm block)
// reachable from e in strict left-to-right evaluation order (callee, arguments left
// to right, then the call itself) and returns all calls targeting declared flows.
func CollectFlowCallsInExpr(cp *CheckedProgram, e ast.Expr) []*ast.CallExpr {
	if cp == nil || e == nil {
		return nil
	}
	var out []*ast.CallExpr
	var walkExpr func(ast.Expr)
	var walkBlock func(*ast.BlockStmt)
	var walkStmt func(ast.Stmt)

	walkExpr = func(expr ast.Expr) {
		if expr == nil {
			return
		}
		switch x := expr.(type) {
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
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
			for _, arg := range x.Args {
				walkExpr(arg)
			}
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if fi, exists := cp.Funcs[id.Name]; exists && fi != nil && fi.Decl != nil && fi.Decl.IsFlow {
					out = append(out, x)
				}
			}
		case *ast.FieldExpr:
			walkExpr(x.X)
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
				if x.Arms[i].Body != nil {
					walkBlock(x.Arms[i].Body)
				}
				walkExpr(x.Arms[i].Expr)
			}
		}
	}
	walkStmt = func(st ast.Stmt) {
		if st == nil {
			return
		}
		switch x := st.(type) {
		case *ast.BlockStmt:
			walkBlock(x)
		case *ast.LetStmt:
			walkExpr(x.Value)
		case *ast.AssignStmt:
			walkExpr(x.Value)
		case *ast.ReturnStmt:
			walkExpr(x.Value)
		case *ast.EmitStmt:
			walkExpr(x.KeyExp)
			walkExpr(x.Value)
		case *ast.IfStmt:
			for _, br := range x.Branches {
				walkExpr(br.Cond)
				walkBlock(br.Body)
			}
			walkBlock(x.Else)
		case *ast.ForInStmt:
			walkExpr(x.Iter)
			walkBlock(x.Body)
		case *ast.WhileStmt:
			walkExpr(x.Cond)
			walkBlock(x.Body)
		case *ast.ExprStmt:
			walkExpr(x.Expr)
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil {
			return
		}
		for _, st := range b.Stmts {
			walkStmt(st)
		}
	}

	walkExpr(e)
	return out
}

// ExprMutatedSyms returns the set of local symbol IDs (from cp.AssignSymID) assigned
// inside any nested block or match arm reachable from e.
func ExprMutatedSyms(cp *CheckedProgram, e ast.Expr) map[int]bool {
	out := make(map[int]bool)
	if cp == nil || e == nil {
		return out
	}
	collectMutatedSymsExpr(cp, e, out)
	return out
}

// BlockMutatedSyms returns the set of local symbol IDs (from cp.AssignSymID) assigned
// anywhere in b, including nested statements and expressions such as embedded MatchExpr arms.
func BlockMutatedSyms(cp *CheckedProgram, b *ast.BlockStmt) map[int]bool {
	out := make(map[int]bool)
	if cp == nil || b == nil {
		return out
	}
	collectMutatedSymsBlock(cp, b, out)
	return out
}

func collectMutatedSymsExpr(cp *CheckedProgram, e ast.Expr, out map[int]bool) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *ast.InterpExpr:
		for _, p := range x.Parts {
			if p.IsExpr {
				collectMutatedSymsExpr(cp, p.Expr, out)
			}
		}
	case *ast.UnaryExpr:
		collectMutatedSymsExpr(cp, x.X, out)
	case *ast.BinaryExpr:
		collectMutatedSymsExpr(cp, x.X, out)
		collectMutatedSymsExpr(cp, x.Y, out)
	case *ast.TryExpr:
		collectMutatedSymsExpr(cp, x.X, out)
	case *ast.CallExpr:
		collectMutatedSymsExpr(cp, x.Fun, out)
		for _, arg := range x.Args {
			collectMutatedSymsExpr(cp, arg, out)
		}
	case *ast.FieldExpr:
		collectMutatedSymsExpr(cp, x.X, out)
	case *ast.StructLitExpr:
		for _, f := range x.Fields {
			collectMutatedSymsExpr(cp, f.Value, out)
		}
	case *ast.WithExpr:
		collectMutatedSymsExpr(cp, x.Base, out)
		for _, u := range x.Updates {
			collectMutatedSymsExpr(cp, u.Value, out)
		}
	case *ast.ListLitExpr:
		for _, el := range x.Elems {
			collectMutatedSymsExpr(cp, el, out)
		}
	case *ast.MapLitExpr:
		for _, en := range x.Entries {
			collectMutatedSymsExpr(cp, en.Key, out)
			collectMutatedSymsExpr(cp, en.Value, out)
		}
	case *ast.MatchExpr:
		collectMutatedSymsExpr(cp, x.Subject, out)
		for i := range x.Arms {
			if x.Arms[i].Body != nil {
				collectMutatedSymsBlock(cp, x.Arms[i].Body, out)
			}
			collectMutatedSymsExpr(cp, x.Arms[i].Expr, out)
		}
	}
}

func collectMutatedSymsBlock(cp *CheckedProgram, b *ast.BlockStmt, out map[int]bool) {
	if b == nil {
		return
	}
	for _, st := range b.Stmts {
		switch x := st.(type) {
		case *ast.BlockStmt:
			collectMutatedSymsBlock(cp, x, out)
		case *ast.LetStmt:
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.AssignStmt:
			if sid, ok := cp.AssignSymID[x]; ok && sid > 0 {
				out[sid] = true
			}
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.ReturnStmt:
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.EmitStmt:
			collectMutatedSymsExpr(cp, x.KeyExp, out)
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.IfStmt:
			for _, br := range x.Branches {
				collectMutatedSymsExpr(cp, br.Cond, out)
				collectMutatedSymsBlock(cp, br.Body, out)
			}
			collectMutatedSymsBlock(cp, x.Else, out)
		case *ast.ForInStmt:
			collectMutatedSymsExpr(cp, x.Iter, out)
			collectMutatedSymsBlock(cp, x.Body, out)
		case *ast.WhileStmt:
			collectMutatedSymsExpr(cp, x.Cond, out)
			collectMutatedSymsBlock(cp, x.Body, out)
		case *ast.ExprStmt:
			collectMutatedSymsExpr(cp, x.Expr, out)
		}
	}
}

// IsStmtModeUnitMatch reports whether e is a Unit-typed statement-mode match
// expression (containing block arms or expression arms with nested local mutations).
func IsStmtModeUnitMatch(cp *CheckedProgram, e ast.Expr) bool {
	m, ok := e.(*ast.MatchExpr)
	if !ok || m == nil {
		return false
	}
	hasBlock := false
	hasMutExpr := false
	for i := range m.Arms {
		if m.Arms[i].Body != nil {
			hasBlock = true
		} else if m.Arms[i].Expr != nil {
			if len(ExprMutatedSyms(cp, m.Arms[i].Expr)) > 0 || IsStmtModeUnitMatch(cp, m.Arms[i].Expr) {
				hasMutExpr = true
			}
		}
	}
	if !hasBlock && !hasMutExpr {
		return false
	}
	if cp != nil {
		if vm, known := cp.MatchValueMode[m]; known {
			return !vm
		}
		if t := cp.ExprTypes[m]; t != nil && t.Kind != types.KUnit && t.Kind != types.KInvalid {
			return false
		}
	}
	return true
}

func exprRefsAnySym(cp *CheckedProgram, e ast.Expr, syms map[int]bool) bool {
	if cp == nil || e == nil || len(syms) == 0 {
		return false
	}
	found := false
	var walkExpr func(ast.Expr)
	var walkBlock func(*ast.BlockStmt)
	walkExpr = func(expr ast.Expr) {
		if expr == nil || found {
			return
		}
		switch x := expr.(type) {
		case *ast.IdentExpr:
			if sid, ok := cp.IdentSymID[x]; ok && syms[sid] {
				found = true
			}
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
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
		if b == nil || found {
			return
		}
		for _, st := range b.Stmts {
			if found {
				return
			}
			switch x := st.(type) {
			case *ast.BlockStmt:
				walkBlock(x)
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			case *ast.EmitStmt:
				walkExpr(x.KeyExp)
				walkExpr(x.Value)
			case *ast.IfStmt:
				for _, br := range x.Branches {
					walkExpr(br.Cond)
					walkBlock(br.Body)
				}
				walkBlock(x.Else)
			case *ast.ForInStmt:
				walkExpr(x.Iter)
				walkBlock(x.Body)
			case *ast.WhileStmt:
				walkExpr(x.Cond)
				walkBlock(x.Body)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			}
		}
	}
	walkExpr(e)
	return found
}
