package smt_test

import (
	"context"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/testutil"
)

func mustCheckIssue27(t *testing.T, src string) *checker.CheckedProgram {
	t.Helper()
	f, pdiags := parser.ParseSource("issue27.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %v", cdiags)
	}
	return cp
}

func TestIssue27LiteralUnionSMTEncodingAndZ3(t *testing.T) {
	src := `
type State = "idle" | "running" | "done"

fn nextState(cur: State, forceDone: bool) -> State {
  if forceDone {
    return "done"
  }
  let next: State = match cur {
    "idle" => "running",
    "running" => "done",
    "done" => "done",
  }
  return next
}

fn stateScore(cur: State) -> int {
  var score: int = 0
  match cur {
    "idle" => { score = 1 }
    "running" => { score = 5 }
    _ => { score = 10 }
  }
  if cur == "running" {
    return score + 2
  }
  return score
}

fn badOverflowOnRunning(cur: State, x: int) -> int {
  if cur == "running" {
    return x + 1
  }
  return 1
}
`
	cp := mustCheckIssue27(t, src)

	for _, name := range []string{"nextState", "stateScore", "badOverflowOnRunning"} {
		u, err := smt.EmitFunction(cp, name)
		if err != nil {
			t.Fatalf("EmitFunction(%s): %v", name, err)
		}
		if !u.Supported {
			t.Fatalf("expected %s to be Supported, got reasons=%v", name, u.Reasons)
		}
		if u.Logic != "" && u.Logic != "QF_BV" {
			t.Fatalf("expected %s to use QF_BV, got logic=%q", name, u.Logic)
		}
	}

	z3 := testutil.RequireZ3(t)
	units := smt.EmitProgram(cp)
	results := smt.CheckUnits(context.Background(), z3, units)
	byName := make(map[string]smt.FuncResult, len(results))
	for _, r := range results {
		byName[r.Name] = r
	}
	if byName["nextState"].Status != "PROVED" {
		t.Fatalf("expected nextState PROVED, got %+v", byName["nextState"])
	}
	if byName["stateScore"].Status != "PROVED" {
		t.Fatalf("expected stateScore PROVED, got %+v", byName["stateScore"])
	}
	bad := byName["badOverflowOnRunning"]
	if bad.Status != "COUNTEREXAMPLE" {
		t.Fatalf("expected badOverflowOnRunning COUNTEREXAMPLE, got %+v", bad)
	}
	var gotCur string
	for _, vr := range bad.Results {
		if vr.Status == "COUNTEREXAMPLE" {
			gotCur = vr.Counterexample["cur"]
		}
	}
	if gotCur != `"running"` {
		t.Fatalf("expected counterexample cur=\"running\", got %q (results=%+v)", gotCur, bad.Results)
	}
}

func TestIssue27BigRatLinearQFLRAAndZeroSum(t *testing.T) {
	src := `
opaque type BigRat = *"math/big".Rat
extern pure fn math/big.NewRat(a: int64, b: int64) -> BigRat as bigNewRat

fn zeroSum(a: BigRat, b: BigRat, d: BigRat) -> bool {
  let totalBefore = a.add(b)
  let totalAfter = a.sub(d).add(b.add(d))
  if totalAfter.cmp(totalBefore) != 0 {
    let _boom = bigNewRat(1, 0)
    return false
  }
  return true
}

fn badZeroSum(a: BigRat, b: BigRat, d: BigRat) -> bool {
  let totalBefore = a.add(b)
  let totalAfter = a.sub(d).add(b)
  if totalAfter.cmp(totalBefore) != 0 {
    let _boom = bigNewRat(1, 0)
    return false
  }
  return true
}

fn scaleAndDivide(a: BigRat) -> Result<BigRat, Error> {
  let two = bigNewRat(2, 1)
  let doubled = a.mul(two)
  let restored = doubled.quo(two)?
  return Ok(restored)
}

fn scaleAndDividePreserves(a: BigRat) -> bool {
  let two = bigNewRat(2, 1)
  let doubled = a.mul(two)
  let restored = match doubled.quo(two) {
    Ok(v) => v,
    Err(_) => a,
  }
  if restored.cmp(a) != 0 {
    let _boom = bigNewRat(1, 0)
    return false
  }
  return true
}

fn fractionalScaleAndDividePreserves(a: BigRat) -> bool {
  let factor = bigNewRat(3, 2)
  let scaled = a.mul(factor)
  let restored = match scaled.quo(factor) {
    Ok(v) => v,
    Err(_) => a,
  }
  if restored.cmp(a) != 0 {
    let _boom = bigNewRat(1, 0)
    return false
  }
  return true
}

fn divideByZeroTakesErrBranch(a: BigRat) -> bool {
  let zero = bigNewRat(0, 1)
  let ok = match a.quo(zero) {
    Ok(_) => true,
    Err(_) => false,
  }
  if ok {
    let _boom = bigNewRat(1, 0)
    return false
  }
  return true
}

fn badNewRatZeroDenom() -> BigRat {
  return bigNewRat(1, 0)
}

fn mixedIntAndBigRat(a: BigRat, x: int) -> bool {
  let half = bigNewRat(1, 2)
  let sum = a.add(half)
  return sum.cmp(a) > 0 && x == x
}
`
	cp := mustCheckIssue27(t, src)

	for _, name := range []string{"zeroSum", "badZeroSum", "scaleAndDivide", "scaleAndDividePreserves", "fractionalScaleAndDividePreserves", "divideByZeroTakesErrBranch", "badNewRatZeroDenom"} {
		u, err := smt.EmitFunction(cp, name)
		if err != nil {
			t.Fatalf("EmitFunction(%s): %v", name, err)
		}
		if !u.Supported {
			t.Fatalf("expected %s Supported, got reasons=%v", name, u.Reasons)
		}
		if u.Logic != "QF_LRA" {
			t.Fatalf("expected %s to use QF_LRA, got logic=%q\n%s", name, u.Logic, smt.StandaloneScript(u))
		}
		script := smt.StandaloneScript(u)
		if strings.Contains(script, "BitVec") {
			t.Fatalf("QF_LRA script for %s must not contain BitVec:\n%s", name, script)
		}
		if strings.Contains(script, "(* param_a let_") || strings.Contains(script, "(/ let_scaled_") && strings.Contains(script, "(/ 3.0 2.0)") {
			t.Fatalf("QF_LRA script for %s must use literal numeric coefficients without symbol*symbol or nested `/`:\n%s", name, script)
		}
	}

	uMixed, err := smt.EmitFunction(cp, "mixedIntAndBigRat")
	if err != nil {
		t.Fatalf("EmitFunction(mixedIntAndBigRat): %v", err)
	}
	if !uMixed.Supported || uMixed.Logic != "ALL" {
		t.Fatalf("expected mixedIntAndBigRat Supported with Logic=ALL, got supported=%v logic=%q reasons=%v", uMixed.Supported, uMixed.Logic, uMixed.Reasons)
	}

	z3 := testutil.RequireZ3(t)
	units := smt.EmitProgram(cp)
	results := smt.CheckUnits(context.Background(), z3, units)
	byName := make(map[string]smt.FuncResult, len(results))
	for _, r := range results {
		byName[r.Name] = r
	}

	for _, okName := range []string{"zeroSum", "scaleAndDivide", "scaleAndDividePreserves", "fractionalScaleAndDividePreserves", "divideByZeroTakesErrBranch", "mixedIntAndBigRat"} {
		if byName[okName].Status != "PROVED" {
			t.Fatalf("expected %s PROVED, got %+v", okName, byName[okName])
		}
	}
	if byName["badZeroSum"].Status != "COUNTEREXAMPLE" {
		t.Fatalf("expected badZeroSum COUNTEREXAMPLE, got %+v", byName["badZeroSum"])
	}
	var sawRealCE bool
	for _, vr := range byName["badZeroSum"].Results {
		if vr.Status == "COUNTEREXAMPLE" && vr.Counterexample["d"] != "" {
			sawRealCE = true
		}
	}
	if !sawRealCE {
		t.Fatalf("expected Real counterexample value for d in badZeroSum, got %+v", byName["badZeroSum"].Results)
	}
	if byName["badNewRatZeroDenom"].Status != "COUNTEREXAMPLE" {
		t.Fatalf("expected badNewRatZeroDenom COUNTEREXAMPLE (div_zero), got %+v", byName["badNewRatZeroDenom"])
	}
}

func TestIssue27BigRatNonLinearBoundaryGuard(t *testing.T) {
	src := `
opaque type BigRat = *"math/big".Rat
extern pure fn math/big.NewRat(a: int64, b: int64) -> BigRat as bigNewRat

fn nonLinearMul(a: BigRat, b: BigRat) -> BigRat {
  return a.mul(b)
}

fn nonLinearQuo(a: BigRat, b: BigRat) -> Result<BigRat, Error> {
  return a.quo(b)
}

fn dynamicNewRat(n: int, d: int) -> BigRat {
  return bigNewRat(n, d)
}
`
	cp := mustCheckIssue27(t, src)
	for _, tc := range []struct {
		name string
		want string
	}{
		{"nonLinearMul", "non-linear"},
		{"nonLinearQuo", "non-linear"},
		{"dynamicNewRat", "constant"},
	} {
		u, err := smt.EmitFunction(cp, tc.name)
		if err != nil {
			t.Fatalf("EmitFunction(%s): %v", tc.name, err)
		}
		if u.Supported {
			t.Fatalf("expected %s to be unsupported (outside QF_LRA), but got Supported=true (logic=%q)", tc.name, u.Logic)
		}
		joined := strings.ToLower(strings.Join(u.Reasons, "; "))
		if !strings.Contains(joined, tc.want) {
			t.Fatalf("expected reason for %s to mention %q, got %v", tc.name, tc.want, u.Reasons)
		}
	}
}
