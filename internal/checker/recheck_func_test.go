package checker

import (
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/parser"
)

func TestRecheckFuncMatchesFullCheckAndPreservesProvesTypes(t *testing.T) {
	src := `
schema Cfg @ "cfg.json" {
  cur: int
  cap: int
}

tag BudgetOK(delta: int) proves (Cfg.cur + delta <= Cfg.cap)

flow helper() -> Result<Unit, Error> {
  return Ok(unit())
}

flow checkBudget(delta: int) -> Result<Unit, Error>
  read Cfg.cur, Cfg.cap
  produces BudgetOK(delta)
{
  let c = Cfg.cur.get()?
  let m = Cfg.cap.get()?
  if delta < 0 || c > m - delta {
    return Err(error("over budget"))
  }
  return Ok(unit())
}
`
	f, pdiags := parser.ParseSource("recheck_test.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %+v", pdiags)
	}
	prog := &ast.Program{Files: []*ast.File{f}}
	base, diags := Check(prog)
	if len(diags) > 0 {
		t.Fatalf("base check failed: %+v", diags)
	}

	rechecked, rdiags := RecheckFunc(base, "checkBudget")
	if len(rdiags) > 0 {
		t.Fatalf("recheck failed: %+v", rdiags)
	}
	if rechecked == nil || rechecked.Core == nil || rechecked.Core.Funcs["checkBudget"] == nil {
		t.Fatalf("expected lowered CoreFunc for checkBudget")
	}
	// Verify tag proves AST expression types were preserved from base.
	td := base.TagDecls["BudgetOK"]
	if td == nil || td.Proves == nil {
		t.Fatalf("expected BudgetOK proves decl")
	}
	if rechecked.ExprTypes[td.Proves] == nil {
		t.Fatalf("RecheckFunc dropped ExprTypes for tag proves predicate")
	}

	// Mutate branch condition to introduce an unconditional div-by-zero inside a
	// fresh block and verify RecheckFunc catches E_DIV_ZERO just like full Check.
	fi := base.Funcs["checkBudget"]
	origBody := fi.Decl.Body
	badSrc := `
flow checkBudget(delta: int) -> Result<Unit, Error>
  read Cfg.cur, Cfg.cap
  produces BudgetOK(delta)
{
  let x = 10 / 0
  if x == 0 {
    return Err(error("bad"))
  }
  return Ok(unit())
}
`
	bf, bdiags := parser.ParseSource("bad.ire", badSrc)
	if len(bdiags) > 0 {
		t.Fatalf("parse bad failed: %+v", bdiags)
	}
	badFn := bf.Decls[0].(*ast.FuncDecl)
	fi.Decl.Body = badFn.Body
	_, fullDiags := Check(prog)
	_, localDiags := RecheckFunc(base, "checkBudget")
	fi.Decl.Body = origBody

	hasDivZero := func(ds []string) bool {
		for _, c := range ds {
			if c == "E_DIV_ZERO" {
				return true
			}
		}
		return false
	}
	var fullCodes, localCodes []string
	for _, d := range fullDiags {
		fullCodes = append(fullCodes, d.Code)
	}
	for _, d := range localDiags {
		localCodes = append(localCodes, d.Code)
	}
	if !hasDivZero(fullCodes) || !hasDivZero(localCodes) {
		t.Fatalf("expected E_DIV_ZERO in both full (%v) and local (%v) diagnostics", fullCodes, localCodes)
	}
	if base.Core.Funcs["checkBudget"] == nil {
		t.Fatalf("base was unexpectedly mutated")
	}
}
