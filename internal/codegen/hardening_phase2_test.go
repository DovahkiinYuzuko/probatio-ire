package codegen

import (
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func TestExprHasBreakInMatchMapKey(t *testing.T) {
	stmts := []checker.CoreStmt{
		{
			Op: checker.CoreOpMatch,
			Arms: []checker.CoreArm{
				{
					Pattern: ast.Pattern{Kind: ast.PatWildcard},
					Body: []checker.CoreStmt{
						{Op: checker.CoreOpBranch, Text: "break"},
					},
				},
			},
		},
		{
			Op: checker.CoreOpMapLit,
		},
	}
	if !coreStmtsHaveBreakInMatch(stmts, false) {
		t.Fatalf("expected coreStmtsHaveBreakInMatch to detect break inside CoreOpMatch arm")
	}
}

func TestWhileStmtEmitsLabelForBreakInCond(t *testing.T) {
	file, pdiags := parser.ParseSource("while_cond_break.ire", `
fn run(flag: bool) -> int {
  while match flag {
    true => true
    false => { break }
  } {
    break
  }
  return 0
}
`)
	if len(pdiags) > 0 {
		t.Fatalf("unexpected parse diags: %+v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{file}})
	if len(cdiags) > 0 {
		t.Fatalf("unexpected check diags: %+v", cdiags)
	}
	files, err := EmitModule(cp, "example.com/test")
	if err != nil {
		t.Fatalf("EmitModule failed: %v", err)
	}
	mainGo := string(files["main.go"])
	if !strings.Contains(mainGo, "_wloop_1:") || !strings.Contains(mainGo, "break _wloop_1") {
		t.Fatalf("expected labeled loop for break inside while condition, got:\n%s", mainGo)
	}
}

func TestCastIntToGoInlineBoundsCheck(t *testing.T) {
	em := &emitter{curFn: &checker.FuncInfo{}}
	em.indent = 1
	res32 := em.castIntToGo("wv_x_1", "int32")
	res8 := em.castIntToGo("wv_y_2", "uint8")
	body := em.buf.String()
	if strings.Contains(body, "func(") || strings.Contains(res32, "func(") || strings.Contains(res8, "func(") {
		t.Fatalf("expected inline guard without FuncLit, got:\n%s", body)
	}
	if !strings.Contains(body, "-2147483648") || !strings.Contains(body, "2147483647") {
		t.Fatalf("expected int32 range guard, got:\n%s", body)
	}
	if !strings.Contains(body, "< 0 ||") || !strings.Contains(body, "> 255") {
		t.Fatalf("expected uint8 range guard, got:\n%s", body)
	}
	if !strings.HasPrefix(res32, "int32(") || !strings.HasPrefix(res8, "uint8(") {
		t.Fatalf("unexpected converted expressions: %q, %q", res32, res8)
	}
}

func TestANFEvaluationOrderPreservesLeftOperandBeforeMutation(t *testing.T) {
	file, pdiags := parser.ParseSource("anf_order.ire", `
fn first(x: int) -> int {
  return x
}

fn second(x: int) -> int {
  return x + 1
}

fn run() -> int {
  let x = 10
  return first(x) + second(20)
}
`)
	if len(pdiags) > 0 {
		t.Fatalf("unexpected parse diags: %+v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{file}})
	if len(cdiags) > 0 {
		t.Fatalf("unexpected check diags: %+v", cdiags)
	}
	files, err := EmitModule(cp, "example.com/test")
	if err != nil {
		t.Fatalf("EmitModule failed: %v", err)
	}
	mainGo := string(files["main.go"])
	call1 := strings.Index(mainGo, "wf_first(wv_x_")
	call2 := strings.Index(mainGo, "wf_second(int64(20))")
	if call1 < 0 || call2 < 0 || call1 >= call2 {
		t.Fatalf("expected left operand wf_first(wv_x_*) before wf_second(int64(20)), got:\n%s", mainGo)
	}
}
