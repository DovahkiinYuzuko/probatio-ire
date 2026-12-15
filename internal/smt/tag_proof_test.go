package smt_test

import (
	"context"
	"os/exec"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/smt"
)

func mustCheck(t *testing.T, src string) *checker.CheckedProgram {
	t.Helper()
	f, pds := parser.ParseSource("test.ire", src)
	if len(pds) > 0 {
		t.Fatalf("parse errors: %v", pds)
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cds) > 0 {
		t.Fatalf("check errors: %v", cds)
	}
	return cp
}

func TestTagProvesBuiltinAndSolver(t *testing.T) {
	z3Path, _ := exec.LookPath("z3")

	t.Run("builtin_discharges_guarded_gate", func(t *testing.T) {
		cp := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
  kill: bool
}
tag GateChecked proves (Flags.freeze == false && Flags.kill == false)

flow checkGate() -> Result<Unit, Error>
  read Flags.freeze, Flags.kill
  produces GateChecked
{
  let f = Flags.freeze.get()?
  if f { return Err(error("frozen")) }
  let k = Flags.kill.get()?
  if k { return Err(error("killed")) }
  return Ok(unit())
}
`)
		res := smt.CheckTagProofs(context.Background(), cp, "")
		if len(res) != 1 || res[0].Status != "PROVED" || res[0].Method != "builtin" {
			t.Fatalf("expected builtin PROVED, got %+v", res)
		}
	})

	t.Run("empty_gate_counterexample_without_solver_and_with_z3", func(t *testing.T) {
		cp := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
}
tag GateChecked proves (Flags.freeze == false)

flow fakeGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateChecked
{
  return Ok(unit())
}
`)
		noSolver := smt.CheckTagProofs(context.Background(), cp, "")
		if len(noSolver) != 1 || noSolver[0].Status != "COUNTEREXAMPLE" || noSolver[0].Method != "builtin" {
			t.Fatalf("expected builtin COUNTEREXAMPLE without solver, got %+v", noSolver)
		}
		if noSolver[0].Counterexample["Flags.freeze"] != "true" {
			t.Fatalf("expected builtin counterexample Flags.freeze=true, got %+v", noSolver)
		}
		if z3Path != "" {
			withZ3 := smt.CheckTagProofs(context.Background(), cp, z3Path)
			if len(withZ3) != 1 || withZ3[0].Status != "COUNTEREXAMPLE" {
				t.Fatalf("expected COUNTEREXAMPLE with z3, got %+v", withZ3)
			}
			if withZ3[0].Counterexample["Flags.freeze"] != "true" {
				t.Fatalf("expected counterexample Flags.freeze=true, got %+v", withZ3[0].Counterexample)
			}
		}
	})

	t.Run("ryow_emit_establishes_and_contradicts_proves", func(t *testing.T) {
		cpOK := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
}
tag Unfrozen proves (Flags.freeze == false)

flow unfreeze() -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces Unfrozen
{
  emit Flags.freeze.set(false)
  return Ok(unit())
}
`)
		resOK := smt.CheckTagProofs(context.Background(), cpOK, "")
		if len(resOK) != 1 || resOK[0].Status != "PROVED" {
			t.Fatalf("expected RYOW emit PROVED, got %+v", resOK)
		}

		cpBad := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
}
tag Unfrozen proves (Flags.freeze == false)

flow freezeByMistake() -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces Unfrozen
{
  emit Flags.freeze.set(true)
  return Ok(unit())
}
`)
		resBad := smt.CheckTagProofs(context.Background(), cpBad, "")
		if len(resBad) != 1 || resBad[0].Status != "COUNTEREXAMPLE" {
			t.Fatalf("expected unconditional contradicting emit COUNTEREXAMPLE, got %+v", resBad)
		}
	})

	t.Run("parameterized_arithmetic_proves_with_z3", func(t *testing.T) {
		if z3Path == "" {
			t.Skip("z3 not found in PATH")
		}
		cp := mustCheck(t, `
schema Cfg @ "cfg.json" {
  cap: int
  cur: int
}
tag BudgetOK(delta: int) proves (Cfg.cur + delta <= Cfg.cap)

flow approve(d: int) -> Result<Unit, Error>
  read Cfg.cap, Cfg.cur
  produces BudgetOK(d)
{
  let cur = Cfg.cur.get()?
  let cap = Cfg.cap.get()?
  if cur + d > cap {
    return Err(error("over budget"))
  }
  return Ok(unit())
}
`)
		res := smt.CheckTagProofs(context.Background(), cp, z3Path)
		if len(res) != 1 || res[0].Status != "PROVED" {
			t.Fatalf("expected PROVED with z3, got %+v", res)
		}
	})

	t.Run("missing_read_capability_rejected", func(t *testing.T) {
		f, pds := parser.ParseSource("test.ire", `
schema Flags @ "flags.json" {
  freeze: bool
}
tag GateChecked proves (Flags.freeze == false)

flow sneak() -> Result<Unit, Error>
  produces GateChecked
{
  return Ok(unit())
}
`)
		if len(pds) > 0 {
			t.Fatalf("parse errors: %v", pds)
		}
		_, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
		found := false
		for _, d := range cds {
			if d.Code == "E_TAG_PROOF_UNREAD" {
				found = true
			}
		}
		if !found {
			t.Fatalf("expected E_TAG_PROOF_UNREAD, got %v", cds)
		}
	})

	t.Run("manifest_diff_flags_proves_change_and_removal_as_HIGH", func(t *testing.T) {
		cp1 := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
  kill: bool
}
tag GateChecked proves (Flags.freeze == false && Flags.kill == false)
`)
		cp2 := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
  kill: bool
}
tag GateChecked proves (Flags.freeze == false)
`)
		cp3 := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
  kill: bool
}
tag GateChecked
`)
		dChange := manifest.Diff(manifest.Build(cp1), manifest.Build(cp2))
		foundChg := false
		for _, e := range dChange {
			if e.Kind == "tag_proves_changed" && e.Risk == "HIGH" {
				foundChg = true
			}
		}
		if !foundChg {
			t.Fatalf("expected HIGH tag_proves_changed, got %+v", dChange)
		}
		dRem := manifest.Diff(manifest.Build(cp1), manifest.Build(cp3))
		foundRem := false
		for _, e := range dRem {
			if e.Kind == "tag_proves_removed" && e.Risk == "HIGH" {
				foundRem = true
			}
		}
		if !foundRem {
			t.Fatalf("expected HIGH tag_proves_removed, got %+v", dRem)
		}
	})
}

func TestTagProvesBuiltinBranchContradictionAndSoundUnverified(t *testing.T) {
	t.Run("emit_after_branch_guard_is_counterexample_without_solver", func(t *testing.T) {
		cp := mustCheck(t, `
schema Flags @ "flags.json" {
  freeze: bool
}
tag GateOpen proves (Flags.freeze == false)

flow badGate() -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces GateOpen
{
  let f = Flags.freeze.get()?
  if f {
    return Err(error("frozen"))
  }
  emit Flags.freeze.set(true)
  return Ok(unit())
}
`)
		res := smt.CheckTagProofs(context.Background(), cp, "")
		if len(res) != 1 || res[0].Status != "COUNTEREXAMPLE" || res[0].Method != "builtin" {
			t.Fatalf("expected builtin COUNTEREXAMPLE, got %+v", res)
		}
	})

	t.Run("nonlinear_predicate_stays_unverified_without_solver", func(t *testing.T) {
		cp := mustCheck(t, `
tag PosProd(x: int, y: int) proves (x * y > 0)

flow mk(x: int, y: int) -> Result<Unit, Error>
  produces PosProd(x, y)
{
  if x <= 0 || y <= 0 || x > 100 || y > 100 {
    return Err(error("range"))
  }
  return Ok(unit())
}
`)
		res := smt.CheckTagProofs(context.Background(), cp, "")
		if len(res) != 1 || res[0].Status != "UNVERIFIED" {
			t.Fatalf("expected UNVERIFIED without solver for nonlinear predicate, got %+v", res)
		}
	})

	t.Run("single_literal_union_has_no_false_counterexample", func(t *testing.T) {
		cp := mustCheck(t, `
type OnlyOk = "ok"
schema S @ "s.json" {
  state: OnlyOk
}
tag IsOk proves (S.state == "ok")

flow check() -> Result<Unit, Error>
  read S.state
  produces IsOk
{
  return Ok(unit())
}
`)
		res := smt.CheckTagProofs(context.Background(), cp, "")
		if len(res) != 1 || res[0].Status == "COUNTEREXAMPLE" {
			t.Fatalf("unexpected false COUNTEREXAMPLE on singleton union: %+v", res)
		}
	})
}
