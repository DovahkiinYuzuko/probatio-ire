package prove

import (
	"context"
	"fmt"
	"runtime"
	"strings"
	"sync"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/query"
	"probatio-ire/internal/types"
)

const maxMutationsPerFlow = 16

type constTri int

const (
	constUnknown constTri = iota
	constTrue
	constFalse
)

// evalConstBoolExpr evaluates side-effect-free constant boolean expressions
// (including self-comparisons like x == x, x != x, x < x, x <= x).
func evalConstBoolExpr(e ast.Expr) constTri {
	if e == nil {
		return constUnknown
	}
	switch x := e.(type) {
	case *ast.LitExpr:
		if x.Lit.Kind == ast.LitBool {
			if x.Lit.Bool {
				return constTrue
			}
			return constFalse
		}
	case *ast.UnaryExpr:
		if x.Op == "!" {
			switch evalConstBoolExpr(x.X) {
			case constTrue:
				return constFalse
			case constFalse:
				return constTrue
			}
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case "&&":
			l := evalConstBoolExpr(x.X)
			r := evalConstBoolExpr(x.Y)
			if l == constFalse || r == constFalse {
				return constFalse
			}
			if l == constTrue && r == constTrue {
				return constTrue
			}
		case "||":
			l := evalConstBoolExpr(x.X)
			r := evalConstBoolExpr(x.Y)
			if l == constTrue || r == constTrue {
				return constTrue
			}
			if l == constFalse && r == constFalse {
				return constFalse
			}
		case "==", "!=", "<", "<=", ">", ">=":
			if exprIsPureSimple(x.X) && exprIsPureSimple(x.Y) {
				lx := ast.FormatExpr(x.X)
				ly := ast.FormatExpr(x.Y)
				if lx == ly {
					switch x.Op {
					case "==", "<=", ">=":
						return constTrue
					case "!=", "<", ">":
						return constFalse
					}
				}
			}
			if ll, lok := x.X.(*ast.LitExpr); lok {
				if rl, rok := x.Y.(*ast.LitExpr); rok {
					if ll.Lit.Kind == ast.LitInt && rl.Lit.Kind == ast.LitInt {
						return evalIntCmp(x.Op, ll.Lit.Int, rl.Lit.Int)
					}
					if ll.Lit.Kind == ast.LitString && rl.Lit.Kind == ast.LitString {
						switch x.Op {
						case "==":
							return boolToTri(ll.Lit.Str == rl.Lit.Str)
						case "!=":
							return boolToTri(ll.Lit.Str != rl.Lit.Str)
						}
					}
					if ll.Lit.Kind == ast.LitBool && rl.Lit.Kind == ast.LitBool {
						switch x.Op {
						case "==":
							return boolToTri(ll.Lit.Bool == rl.Lit.Bool)
						case "!=":
							return boolToTri(ll.Lit.Bool != rl.Lit.Bool)
						}
					}
				}
			}
		}
	}
	return constUnknown
}

func boolToTri(b bool) constTri {
	if b {
		return constTrue
	}
	return constFalse
}

func evalIntCmp(op string, a, b int64) constTri {
	switch op {
	case "==":
		return boolToTri(a == b)
	case "!=":
		return boolToTri(a != b)
	case "<":
		return boolToTri(a < b)
	case "<=":
		return boolToTri(a <= b)
	case ">":
		return boolToTri(a > b)
	case ">=":
		return boolToTri(a >= b)
	}
	return constUnknown
}

func exprIsPureSimple(e ast.Expr) bool {
	switch x := e.(type) {
	case *ast.IdentExpr, *ast.LitExpr:
		return true
	case *ast.FieldExpr:
		return exprIsPureSimple(x.X)
	case *ast.UnaryExpr:
		return exprIsPureSimple(x.X)
	case *ast.BinaryExpr:
		return exprIsPureSimple(x.X) && exprIsPureSimple(x.Y)
	default:
		return false
	}
}

// blockCanReject reports whether a reachable execution path in blk can reject
// (return Err(...), propagate a non-schema-get `?`, call a flow/extern, or match).
// Statically dead branches (e.g. `if false { return Err(...) }`, `if x != x { ... }`)
// are pruned so dummy guards cannot masquerade as real checks.
func blockCanReject(cp *checker.CheckedProgram, blk *ast.BlockStmt) bool {
	if blk == nil {
		return false
	}
	var exprCanReject func(ast.Expr) bool
	exprCanReject = func(e ast.Expr) bool {
		if e == nil {
			return false
		}
		switch x := e.(type) {
		case *ast.MatchExpr:
			if exprCanReject(x.Subject) {
				return true
			}
			for i := range x.Arms {
				if blockCanReject(cp, x.Arms[i].Body) || exprCanReject(x.Arms[i].Expr) {
					return true
				}
			}
			return false
		case *ast.TryExpr:
			if !isAuditSchemaGetCall(cp, x.X) {
				return true
			}
			return false
		case *ast.CallExpr:
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if id.Name == "Err" && (cp == nil || cp.IdentSymID[id] == 0) {
					return true
				}
				if fi := cp.Funcs[id.Name]; fi != nil && fi.Decl != nil && fi.Decl.IsFlow {
					return true
				}
				if fi := cp.Funcs[id.Name]; fi != nil && fi.Return != nil && fi.Return.Kind == types.KResult {
					return true
				}
				if ex, isExt := cp.Externs[id.Name]; isExt && ex != nil && ex.Decl != nil && !ex.Decl.Pure {
					return true
				}
			}
			if exprCanReject(x.Fun) {
				return true
			}
			for _, a := range x.Args {
				if exprCanReject(a) {
					return true
				}
			}
		case *ast.UnaryExpr:
			return exprCanReject(x.X)
		case *ast.BinaryExpr:
			return exprCanReject(x.X) || exprCanReject(x.Y)
		case *ast.FieldExpr:
			return exprCanReject(x.X)
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr && exprCanReject(p.Expr) {
					return true
				}
			}
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				if exprCanReject(f.Value) {
					return true
				}
			}
		case *ast.WithExpr:
			if exprCanReject(x.Base) {
				return true
			}
			for _, u := range x.Updates {
				if exprCanReject(u.Value) {
					return true
				}
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				if exprCanReject(el) {
					return true
				}
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				if exprCanReject(en.Key) || exprCanReject(en.Value) {
					return true
				}
			}
		}
		return false
	}

	for _, s := range blk.Stmts {
		switch x := s.(type) {
		case *ast.IfStmt:
			allEarlierTrue := false
			for _, br := range x.Branches {
				if allEarlierTrue {
					break
				}
				if exprCanReject(br.Cond) {
					return true
				}
				cv := evalConstBoolExpr(br.Cond)
				if cv == constFalse {
					// Statically unreachable branch.
					continue
				}
				if blockCanReject(cp, br.Body) {
					return true
				}
				if cv == constTrue {
					allEarlierTrue = true
				}
			}
			if !allEarlierTrue && blockCanReject(cp, x.Else) {
				return true
			}
		case *ast.WhileStmt:
			if exprCanReject(x.Cond) {
				return true
			}
			if evalConstBoolExpr(x.Cond) != constFalse && blockCanReject(cp, x.Body) {
				return true
			}
		case *ast.ForInStmt:
			if exprCanReject(x.Iter) || blockCanReject(cp, x.Body) {
				return true
			}
		case *ast.BlockStmt:
			if blockCanReject(cp, x) {
				return true
			}
		case *ast.LetStmt:
			if exprCanReject(x.Value) {
				return true
			}
		case *ast.AssignStmt:
			if exprCanReject(x.Value) {
				return true
			}
		case *ast.EmitStmt:
			if exprCanReject(x.KeyExp) || exprCanReject(x.Value) {
				return true
			}
		case *ast.ExprStmt:
			if exprCanReject(x.Expr) {
				return true
			}
		case *ast.ReturnStmt:
			if exprCanReject(x.Value) {
				return true
			}
			// An unconditional return makes following statements unreachable.
			return false
		}
	}
	return false
}

func flowHasProvesTag(cp *checker.CheckedProgram, fi *checker.FuncInfo) bool {
	for _, prod := range fi.Produces {
		base := checker.TagBaseName(prod)
		if td := cp.TagDecls[base]; td != nil && td.Proves != nil {
			return true
		}
	}
	return false
}

// runProvesMutationAudit mutates each `if` branch condition in a flow that produces
// `proves (...)` tags (negating it and deleting it). If the mutated program still
// type-checks and proves all produced `proves` tags as PROVED, the guard condition
// is ineffective and reported as HIGH MUTATION_SURVIVED_GATE.
func runProvesMutationAudit(ctx context.Context, cp *checker.CheckedProgram, fi *checker.FuncInfo, opts AuditGapsOptions) []GapFinding {
	if cp == nil || cp.Program == nil || fi == nil || fi.Decl == nil || fi.Decl.Body == nil {
		return nil
	}
	if !flowHasProvesTag(cp, fi) {
		return nil
	}
	eng := query.FromContext(ctx)
	declFP := query.DeclFingerprint(cp)

	// Only mutate if all produced proves tags for this flow currently verify as PROVED.
	// Reuse Stage 2 PrecomputedTagProofs when available; otherwise verify only this flow.
	baselineProved := false
	if len(opts.PrecomputedTagProofs) > 0 {
		sawAny := false
		allOK := true
		for _, pr := range opts.PrecomputedTagProofs {
			if pr.Flow != fi.Decl.Name {
				continue
			}
			sawAny = true
			if pr.Status != "PROVED" {
				allOK = false
				break
			}
		}
		if sawAny {
			baselineProved = allOK
		} else {
			baselineProved = eng.CheckFlowTagProofsAllProved(ctx, cp, fi.Decl.Name, opts.Solver, declFP, "")
		}
	} else {
		baselineProved = eng.CheckFlowTagProofsAllProved(ctx, cp, fi.Decl.Name, opts.Solver, declFP, "")
	}
	if !baselineProved {
		return nil
	}

	// Collect pointers to candidate IfBranch nodes in fi.Decl.Body.
	var branches []*ast.IfBranch
	var collectBlock func(*ast.BlockStmt)
	collectBlock = func(b *ast.BlockStmt) {
		if b == nil {
			return
		}
		for _, s := range b.Stmts {
			switch x := s.(type) {
			case *ast.IfStmt:
				for i := range x.Branches {
					branches = append(branches, &x.Branches[i])
					collectBlock(x.Branches[i].Body)
				}
				collectBlock(x.Else)
			case *ast.BlockStmt:
				collectBlock(x)
			case *ast.WhileStmt:
				collectBlock(x.Body)
			case *ast.ForInStmt:
				collectBlock(x.Body)
			}
		}
	}
	collectBlock(fi.Decl.Body)

	type branchMeta struct {
		condText string
		loc      string
		survived [2]bool
	}
	type mutTask struct {
		branchIdx int
		mutIdx    int
		kind      string
		bodyFP    string
		mCP       *checker.CheckedProgram
	}

	metas := make([]branchMeta, len(branches))
	var tasks []mutTask
	mutationsRun := 0
	for bIdx, br := range branches {
		if mutationsRun >= maxMutationsPerFlow || ctx.Err() != nil {
			break
		}
		origCond := br.Cond
		if origCond == nil {
			continue
		}
		condText := ast.FormatExpr(origCond)
		loc := formatAuditPos(br.Pos)
		if loc == "" {
			loc = formatAuditPos(fi.Decl.Pos)
		}
		metas[bIdx] = branchMeta{condText: condText, loc: loc}

		// Test two mutations: negate condition (!cond) and delete branch (false).
		muts := [2]struct {
			kind string
			expr ast.Expr
		}{
			{kind: "negated", expr: &ast.UnaryExpr{Op: "!", X: origCond}},
			{kind: "deleted", expr: &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitBool, Bool: false}}},
		}
		for mIdx, m := range muts {
			if mutationsRun >= maxMutationsPerFlow || ctx.Err() != nil {
				break
			}
			mutationsRun++
			mCP, mDiags, mutBodyFP := func() (*checker.CheckedProgram, []diag.Diagnostic, string) {
				br.Cond = m.expr
				defer func() { br.Cond = origCond }()
				bfp := query.FlowClosureBodyFingerprint(cp, fi.Decl.Name)
				rcp, rdiags := eng.RecheckFunc(cp, fi.Decl.Name, declFP, bfp)
				return rcp, rdiags, bfp
			}()
			if len(mDiags) > 0 || mCP == nil {
				// Mutation broke type-checking/contract: guard is load-bearing.
				continue
			}
			tasks = append(tasks, mutTask{
				branchIdx: bIdx,
				mutIdx:    mIdx,
				kind:      m.kind,
				bodyFP:    mutBodyFP,
				mCP:       mCP,
			})
		}
	}

	if len(tasks) > 0 {
		taskSurvived := make([]bool, len(tasks))
		workers := 1
		if opts.Solver != "" && len(tasks) > 1 {
			workers = runtime.GOMAXPROCS(0)
			if workers < 1 {
				workers = 1
			}
			if len(tasks) < workers {
				workers = len(tasks)
			}
		}
		if workers == 1 {
			for i, tk := range tasks {
				if ctx.Err() != nil {
					break
				}
				taskSurvived[i] = eng.CheckFlowTagProofsAllProved(ctx, tk.mCP, fi.Decl.Name, opts.Solver, declFP, tk.bodyFP)
			}
		} else {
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
						if ctx.Err() != nil {
							continue
						}
						tk := tasks[idx]
						taskSurvived[idx] = eng.CheckFlowTagProofsAllProved(ctx, tk.mCP, fi.Decl.Name, opts.Solver, declFP, tk.bodyFP)
					}
				}()
			}
			wg.Wait()
		}
		for i, tk := range tasks {
			if taskSurvived[i] {
				metas[tk.branchIdx].survived[tk.mutIdx] = true
			}
		}
	}

	var findings []GapFinding
	mutKinds := [2]string{"negated", "deleted"}
	for bIdx := range metas {
		var survived []string
		for mIdx := 0; mIdx < 2; mIdx++ {
			if metas[bIdx].survived[mIdx] {
				survived = append(survived, mutKinds[mIdx])
			}
		}
		if len(survived) > 0 {
			findings = append(findings, GapFinding{
				Severity:   "HIGH",
				Code:       "MUTATION_SURVIVED_GATE",
				Symbol:     fi.Decl.Name,
				Location:   metas[bIdx].loc,
				Message:    fmt.Sprintf("guard condition (%s) in flow %q can be %s without breaking type-check or proves verification", metas[bIdx].condText, fi.Decl.Name, strings.Join(survived, "/")),
				Suggestion: "remove ineffective dummy conditions or strengthen the tag's `proves (...)` predicate so it depends on this guard",
			})
		}
	}
	return findings
}

func blockDirectEffectfulExterns(cp *checker.CheckedProgram, blk *ast.BlockStmt) []string {
	seen := make(map[string]bool)
	var walkBlock func(*ast.BlockStmt)
	var walkExpr func(ast.Expr)
	walkExpr = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *ast.CallExpr:
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if ex, isExt := cp.Externs[id.Name]; isExt && ex != nil && ex.Decl != nil && !ex.Decl.Pure {
					seen[id.Name] = true
				}
			}
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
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
	if len(seen) == 0 {
		return nil
	}
	out := make([]string, 0, len(seen))
	for name := range seen {
		out = append(out, name)
	}
	return uniqueSorted(out)
}

func flowTransitiveEffectfulExterns(cp *checker.CheckedProgram, start string) (externs []string, allGated bool) {
	visited := map[string]bool{start: true}
	queue := []string{start}
	found := make(map[string]bool)
	ungatedPath := false
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, callee := range cp.CallGraph[cur] {
			if ex, isExt := cp.Externs[callee]; isExt && ex != nil && ex.Decl != nil && !ex.Decl.Pure {
				found[callee] = true
				if cur == start {
					ungatedPath = true
				}
				continue
			}
			fi := cp.Funcs[callee]
			if fi == nil || fi.Decl == nil || !fi.Decl.IsFlow {
				continue
			}
			if visited[callee] {
				continue
			}
			visited[callee] = true
			if len(fi.Requires) > 0 || len(fi.Consumes) > 0 {
				continue
			}
			if len(blockDirectEffectfulExterns(cp, fi.Decl.Body)) > 0 {
				ungatedPath = true
			}
			queue = append(queue, callee)
		}
	}
	if len(found) == 0 {
		return nil, true
	}
	out := make([]string, 0, len(found))
	for k := range found {
		out = append(out, k)
	}
	return uniqueSorted(out), !ungatedPath
}
