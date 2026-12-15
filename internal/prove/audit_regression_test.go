package prove

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

func writeFakeSolverScript(t *testing.T, body string) string {
	t.Helper()
	p := filepath.Join(t.TempDir(), "mock-solver")
	if err := os.WriteFile(p, []byte("#!/bin/sh\n"+body+"\n"), 0755); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestS2PureFunctionSMTUnverifiedFailsClosedAndPreservesFail(t *testing.T) {
	unknownSolver := writeFakeSolverScript(t, "echo unknown")

	// Pure function returning UNVERIFIED must flip PASS -> UNVERIFIED with SMT_UNVERIFIED.
	cp := checkProveSource(t, `
type Small = int where 0..10
fn add(a: Small, b: Small) -> int {
  return a + b
}
flow main() -> Result<Unit, Error> {
  return Ok(unit())
}
`, false)
	rep := Run(context.Background(), "test.ire", cp, Options{Solver: unknownSolver})
	if rep.Verdict != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED verdict, got %q (findings=%+v)", rep.Verdict, rep.Findings)
	}
	if !hasFinding(rep.Findings, "SMT_UNVERIFIED", "add") {
		t.Fatalf("expected SMT_UNVERIFIED finding for add, got %+v", rep.Findings)
	}

	// Existing FAIL verdict must take precedence over SMT_UNVERIFIED.
	cpFail := checkProveSource(t, `
type Small = int where 0..10
tag Gate
fn add(a: Small, b: Small) -> int {
  return a + b
}
flow secret() -> Result<Unit, Error>
  requires Gate
{
  return Ok(unit())
}
flow main() -> Result<Unit, Error> {
  secret()?
  return Ok(unit())
}
`, true)
	repFail := Run(context.Background(), "fail.ire", cpFail, Options{Solver: unknownSolver})
	if repFail.Verdict != "FAIL" {
		t.Fatalf("expected FAIL verdict precedence over UNVERIFIED, got %q (findings=%+v)", repFail.Verdict, repFail.Findings)
	}
	if !hasFinding(repFail.Findings, "SMT_UNVERIFIED", "add") {
		t.Fatalf("expected SMT_UNVERIFIED finding alongside FAIL, got %+v", repFail.Findings)
	}
}

func TestP3CollectAssignedSymsCompoundExprs(t *testing.T) {
	mkAssignMatch := func(as *ast.AssignStmt) ast.Expr {
		return &ast.MatchExpr{
			Subject: &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitBool, Bool: true}},
			Arms: []ast.MatchArm{{
				Body: &ast.BlockStmt{Stmts: []ast.Stmt{as}},
			}},
		}
	}
	a1 := &ast.AssignStmt{Name: "x1"}
	a2 := &ast.AssignStmt{Name: "x2"}
	a3 := &ast.AssignStmt{Name: "x3"}
	a4 := &ast.AssignStmt{Name: "x4"}
	a5 := &ast.AssignStmt{Name: "x5"}
	a6 := &ast.AssignStmt{Name: "x6"}
	a7 := &ast.AssignStmt{Name: "x7"}
	cp := &checker.CheckedProgram{
		AssignSymID: map[*ast.AssignStmt]int{
			a1: 1, a2: 2, a3: 3, a4: 4, a5: 5, a6: 6, a7: 7,
		},
	}
	blk := &ast.BlockStmt{
		Stmts: []ast.Stmt{
			&ast.ExprStmt{Expr: &ast.InterpExpr{Parts: []ast.InterpPart{{IsExpr: true, Expr: mkAssignMatch(a1)}}}},
			&ast.ExprStmt{Expr: &ast.StructLitExpr{Name: "S", Fields: []ast.FieldInit{{Name: "f", Value: mkAssignMatch(a2)}}}},
			&ast.ExprStmt{Expr: &ast.WithExpr{Base: mkAssignMatch(a3), Updates: []ast.FieldInit{{Name: "f", Value: mkAssignMatch(a4)}}}},
			&ast.ExprStmt{Expr: &ast.ListLitExpr{Elems: []ast.Expr{mkAssignMatch(a5)}}},
			&ast.ExprStmt{Expr: &ast.MapLitExpr{Entries: []ast.MapEntry{{Key: mkAssignMatch(a6), Value: mkAssignMatch(a7)}}}},
		},
	}
	cp.Funcs = map[string]*checker.FuncInfo{
		"main": {
			Decl: &ast.FuncDecl{Name: "main", Body: blk},
		},
	}
	core := checker.BuildCoreProgram(cp)
	got := checker.CoreCollectMutatedSyms(core.Funcs["main"].Body)
	for id := 1; id <= 7; id++ {
		if !got[id] {
			t.Errorf("expected AssignSymID %d to be collected from compound expr, got %v", id, got)
		}
	}
}

func TestP3KillVarSymOnLetAndForIn(t *testing.T) {
	letStmt := &ast.LetStmt{Name: "item", Value: &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitInt, Int: 1}}}
	forStmt := &ast.ForInStmt{
		Var:  "el",
		Iter: &ast.ListLitExpr{},
		Body: &ast.BlockStmt{Stmts: []ast.Stmt{letStmt}},
	}
	fi := &checker.FuncInfo{
		Decl: &ast.FuncDecl{
			Name:   "main",
			IsFlow: true,
			Body:   &ast.BlockStmt{Stmts: []ast.Stmt{forStmt}},
		},
	}
	cp := &checker.CheckedProgram{
		Funcs: map[string]*checker.FuncInfo{"main": fi},
		DeclSymID: map[any]int{
			forStmt: 101,
			letStmt: 102,
		},
		IdentSymID:  map[*ast.IdentExpr]int{},
		AssignSymID: map[*ast.AssignStmt]int{},
	}
	core := checker.BuildCoreProgram(cp)
	g := buildFlowCFG(cp, fi, core.Funcs["main"], buildProtocolModel(cp))
	seen := map[int]bool{}
	for _, n := range g.nodes {
		if n.killVarSym > 0 {
			seen[n.killVarSym] = true
		}
	}
	if !seen[101] {
		t.Fatal("expected ForInStmt loop header CFG node to carry killVarSym 101")
	}
	if !seen[102] {
		t.Fatal("expected LetStmt CFG node to emit killVarSym 102")
	}
}

func TestP3SynthMainSkippedForbidAndBounded(t *testing.T) {
	// 1. main must not pollute producerReads for tag A.
	cpMain := &checker.CheckedProgram{
		TagOrder:      []string{"A"},
		TagParams:     map[string]string{},
		TagParamNames: map[string][]string{},
		FuncOrder:     []string{"main", "prod"},
		Funcs: map[string]*checker.FuncInfo{
			"main": {
				Decl:     &ast.FuncDecl{Name: "main", IsFlow: true},
				Reads:    []string{"S.secret"},
				Produces: []string{"A"},
			},
			"prod": {
				Decl:     &ast.FuncDecl{Name: "prod", IsFlow: true},
				Reads:    []string{"S.pub"},
				Produces: []string{"A"},
			},
		},
	}
	pm := buildProtocolModel(cpMain)
	for _, r := range pm.producerReads["A"] {
		if r == "S.secret" {
			t.Fatalf("main polluted producerReads for A: %v", pm.producerReads["A"])
		}
	}

	// 2. opts.Forbid rejects undeclared tags and blocks forbidden states during BFS.
	cpForbid := &checker.CheckedProgram{
		TagOrder:      []string{"A", "B", "Goal"},
		TagParams:     map[string]string{},
		TagParamNames: map[string][]string{},
		FuncOrder:     []string{"makeA", "makeB", "finish"},
		Funcs: map[string]*checker.FuncInfo{
			"makeA":  {Decl: &ast.FuncDecl{Name: "makeA", IsFlow: true}, Produces: []string{"A"}},
			"makeB":  {Decl: &ast.FuncDecl{Name: "makeB", IsFlow: true}, Requires: []string{"A"}, Produces: []string{"B"}},
			"finish": {Decl: &ast.FuncDecl{Name: "finish", IsFlow: true}, Requires: []string{"A", "B"}, Produces: []string{"Goal"}},
		},
	}
	badRes := Synthesize(cpForbid, "Goal", nil, Options{Forbid: [][]string{{"NoSuchTag"}}})
	if badRes.Error == "" {
		t.Fatal("expected error for undeclared tag in opts.Forbid")
	}
	blocked := Synthesize(cpForbid, "Goal", nil, Options{Forbid: [][]string{{"A", "B"}}})
	if blocked.Reachable {
		t.Fatalf("expected Goal unreachable when {A, B} is forbidden, got %+v", blocked)
	}

	// 3. Dead-end state reached exactly at MaxSteps must NOT set Bounded = true.
	cpDeadEnd := &checker.CheckedProgram{
		TagOrder:      []string{"A", "Goal"},
		TagParams:     map[string]string{},
		TagParamNames: map[string][]string{},
		FuncOrder:     []string{"onlyA"},
		Funcs: map[string]*checker.FuncInfo{
			"onlyA": {Decl: &ast.FuncDecl{Name: "onlyA", IsFlow: true}, Produces: []string{"A"}},
		},
	}
	deadRes := Synthesize(cpDeadEnd, "Goal", nil, Options{MaxSteps: 1, MaxStates: 10})
	if deadRes.Reachable || deadRes.Bounded {
		t.Fatalf("expected dead-end at MaxSteps=1 to have Reachable=false, Bounded=false, got %+v", deadRes)
	}
}

func TestP3AuditGapsHardening(t *testing.T) {
	// 1. allTransitiveWritesGated rejects main calling both gated and ungated writing flows.
	emitBody := &ast.BlockStmt{Stmts: []ast.Stmt{&ast.EmitStmt{Kind: ast.EmitSet, Schema: "S", Key: "k"}}}
	emptyBody := &ast.BlockStmt{}
	cpMixed := &checker.CheckedProgram{
		FuncOrder: []string{"main", "gated", "ungated"},
		Funcs: map[string]*checker.FuncInfo{
			"main":    {Decl: &ast.FuncDecl{Name: "main", IsFlow: true, Body: emptyBody}, Writes: []string{"S.k"}},
			"gated":   {Decl: &ast.FuncDecl{Name: "gated", IsFlow: true, Body: emitBody}, Requires: []string{"Auth"}, Writes: []string{"S.k"}},
			"ungated": {Decl: &ast.FuncDecl{Name: "ungated", IsFlow: true, Body: emitBody}, Writes: []string{"S.k"}},
		},
		CallGraph: map[string][]string{
			"main": {"gated", "ungated"},
		},
	}
	if allTransitiveWritesGated(cpMixed, "main") {
		t.Fatal("expected allTransitiveWritesGated == false when one write path is ungated")
	}

	cpAllGated := &checker.CheckedProgram{
		FuncOrder: []string{"main", "wrapper", "gated"},
		Funcs: map[string]*checker.FuncInfo{
			"main":    {Decl: &ast.FuncDecl{Name: "main", IsFlow: true, Body: emptyBody}, Writes: []string{"S.k"}},
			"wrapper": {Decl: &ast.FuncDecl{Name: "wrapper", IsFlow: true, Body: emptyBody}, Writes: []string{"S.k"}},
			"gated":   {Decl: &ast.FuncDecl{Name: "gated", IsFlow: true, Body: emitBody}, Requires: []string{"Auth"}, Writes: []string{"S.k"}},
		},
		CallGraph: map[string][]string{
			"main":    {"wrapper"},
			"wrapper": {"gated"},
		},
	}
	if !allTransitiveWritesGated(cpAllGated, "main") {
		t.Fatal("expected allTransitiveWritesGated == true when every write path passes through a gated flow")
	}

	// 2. blockHasDirectEmit recurses into compound expressions.
	nestedEmit := &ast.MatchExpr{
		Subject: &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitBool, Bool: true}},
		Arms:    []ast.MatchArm{{Body: emitBody}},
	}
	compoundExprs := []ast.Expr{
		&ast.UnaryExpr{Op: "!", X: nestedEmit},
		&ast.BinaryExpr{Op: "&&", X: nestedEmit, Y: &ast.LitExpr{}},
		&ast.TryExpr{X: nestedEmit},
		&ast.CallExpr{Fun: &ast.IdentExpr{Name: "f"}, Args: []ast.Expr{nestedEmit}},
		&ast.FieldExpr{X: nestedEmit, Field: "f"},
		&ast.InterpExpr{Parts: []ast.InterpPart{{IsExpr: true, Expr: nestedEmit}}},
		&ast.StructLitExpr{Name: "S", Fields: []ast.FieldInit{{Name: "f", Value: nestedEmit}}},
		&ast.WithExpr{Base: nestedEmit},
		&ast.ListLitExpr{Elems: []ast.Expr{nestedEmit}},
		&ast.MapLitExpr{Entries: []ast.MapEntry{{Key: nestedEmit, Value: &ast.LitExpr{}}}},
	}
	for i, expr := range compoundExprs {
		blk := &ast.BlockStmt{Stmts: []ast.Stmt{&ast.ExprStmt{Expr: expr}}}
		if !blockHasDirectEmit(blk) {
			t.Errorf("case %d (%T): expected blockHasDirectEmit == true", i, expr)
		}
	}

	// 3. Scalar types with unsupported constraints return UNKNOWN.
	boolConstrained := &types.Type{Kind: types.KNamed, Name: "B", Base: types.KBool, Constraints: []ast.Constraint{{Kind: "custom"}}}
	intFloatRange := &types.Type{Kind: types.KNamed, Name: "IF", Base: types.KInt, Constraints: []ast.Constraint{{Kind: "range", IsFloat: true, MinFlt: 0, MaxFlt: 1}}}
	intCustom := &types.Type{Kind: types.KNamed, Name: "IC", Base: types.KInt, Constraints: []ast.Constraint{{Kind: "custom"}}}
	floatCustom := &types.Type{Kind: types.KNamed, Name: "FC", Base: types.KFloat, Constraints: []ast.Constraint{{Kind: "custom"}}}
	for _, tc := range []*types.Type{boolConstrained, intFloatRange, intCustom, floatCustom} {
		prev, _ := auditNamedType(context.Background(), tc.Name, tc, "", 3)
		if prev.Inhabited != "UNKNOWN" {
			t.Errorf("type %s: expected Inhabited=UNKNOWN, got %+v", tc.Name, prev)
		}
	}

	// 4. KString returns YES only when at least one sample validates.
	badSampleSolver := writeFakeSolverScript(t, `
input=$(cat)
echo sat
case "$input" in
  *"(get-value"*) echo '((v "INVALID"))' ;;
esac
`)
	strType := &types.Type{
		Kind:        types.KNamed,
		Name:        "OnlyDigits",
		Base:        types.KString,
		Constraints: []ast.Constraint{{Kind: "pattern", Arg: `^[0-9]{5}$`}, {Kind: "pattern", Arg: `^[a-z]{5}$`}},
	}
	prev, _ := auditNamedType(context.Background(), "OnlyDigits", strType, badSampleSolver, 2)
	if prev.Inhabited == "YES" {
		t.Fatalf("expected KString with no validated samples not to report YES, got %+v", prev)
	}
}
