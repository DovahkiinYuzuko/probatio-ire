package checker

import (
	"math"
	"math/big"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/interval"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/types"
)

func parseAndCheckPhase2(t *testing.T, src string) (*CheckedProgram, []diag.Diagnostic) {
	t.Helper()
	file, pdiags := parser.ParseSource("phase2_test.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("unexpected parse diagnostics: %+v", pdiags)
	}
	return Check(&ast.Program{Files: []*ast.File{file}})
}

func hasDiagCodePhase2(ds []diag.Diagnostic, code string) bool {
	for _, d := range ds {
		if d.Code == code {
			return true
		}
	}
	return false
}

func TestMatchStmtInExprRejected(t *testing.T) {
	t.Run("silent_wrap_ok_match_unit", func(t *testing.T) {
		_, ds := parseAndCheckPhase2(t, `
tag Ready

flow prod() -> Result<Unit, Error> produces Ready {
  return Ok(Unit)
}

flow spend() consumes Ready {}

flow bad() -> Result<Unit, Error> {
  let r = prod()
  return Ok(match r {
    Ok(_) => { spend() }
    Err(_) => {}
  })
}
`)
		if !hasDiagCodePhase2(ds, "E_MATCH_STMT_IN_EXPR") {
			t.Fatalf("expected E_MATCH_STMT_IN_EXPR, got %+v", ds)
		}
	})

	t.Run("call_arg_unit_match_stmt", func(t *testing.T) {
		_, ds := parseAndCheckPhase2(t, `
fn sink(x: string, u: Unit) {}

fn bad(flag: bool) {
  var x = "a"
  sink(x, match flag {
    true => { x = "b" }
    false => {}
  })
}
`)
		if !hasDiagCodePhase2(ds, "E_MATCH_STMT_IN_EXPR") {
			t.Fatalf("expected E_MATCH_STMT_IN_EXPR, got %+v", ds)
		}
	})

	t.Run("standalone_match_stmt_and_value_match_allowed", func(t *testing.T) {
		cp, ds := parseAndCheckPhase2(t, `
fn good(flag: bool) -> int {
  var x = 1
  match flag {
    true => { x = 2 }
    false => { x = 3 }
  }
  let y: int = match flag {
    true => x
    false => 0
  }
  let u: Unit = match flag {
    true => unit()
    false => unit()
  }
  let _ = u
  return y
}
`)
		if len(ds) != 0 {
			t.Fatalf("expected clean check, got %+v", ds)
		}
		if cp.Core == nil || cp.Core.Funcs["good"] == nil {
			t.Fatalf("expected Core IR to be built on error-free program")
		}
	})
}

func TestDeferredResultOkTagsInLoop(t *testing.T) {
	t.Run("match_r_in_for_loop", func(t *testing.T) {
		_, ds := parseAndCheckPhase2(t, `
tag Token

flow prod() -> Result<Unit, Error> produces Token {
  return Ok(Unit)
}

flow spend() consumes Token {}

flow bad(items: List<string>) -> Result<Unit, Error> {
  let r = prod()
  for _ in items {
    match r {
      Ok(_) => { spend() }
      Err(_) => {}
    }
  }
  return Ok(Unit)
}
`)
		if !hasDiagCodePhase2(ds, "E_TAG_CONSUMED_IN_LOOP") {
			t.Fatalf("expected E_TAG_CONSUMED_IN_LOOP, got %+v", ds)
		}
	})

	t.Run("try_r_in_for_loop", func(t *testing.T) {
		_, ds := parseAndCheckPhase2(t, `
tag Token

flow prod() -> Result<Unit, Error> produces Token {
  return Ok(Unit)
}

flow spend() consumes Token {}

flow bad(items: List<string>) -> Result<Unit, Error> {
  let r = prod()
  for _ in items {
    r?
    spend()
  }
  return Ok(Unit)
}
`)
		if !hasDiagCodePhase2(ds, "E_TAG_CONSUMED_IN_LOOP") {
			t.Fatalf("expected E_TAG_CONSUMED_IN_LOOP, got %+v", ds)
		}
	})
}

func TestMultipleDeferredResultBindingOverwrite(t *testing.T) {
	_, ds := parseAndCheckPhase2(t, `
tag Ticket

flow prod() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() consumes Ticket {}

flow bad() -> Result<Unit, Error> {
  let r1 = prod()
  let r2 = prod()
  let _ = r2
  match r1 {
    Ok(_) => { spend() }
    Err(_) => {}
  }
  return Ok(Unit)
}
`)
	if !hasDiagCodePhase2(ds, "E_FLOW_ORDER") {
		t.Fatalf("expected E_FLOW_ORDER when using overwritten deferred binding r1, got %+v", ds)
	}

	// Using the latest binding r2 remains valid.
	_, dsOK := parseAndCheckPhase2(t, `
tag Ticket

flow prod() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() consumes Ticket {}

flow good() -> Result<Unit, Error> {
  let r1 = prod()
  let r2 = prod()
  let _ = r1
  match r2 {
    Ok(_) => { spend() }
    Err(_) => {}
  }
  return Ok(Unit)
}
`)
	if len(dsOK) != 0 {
		t.Fatalf("expected latest binding r2 to succeed, got %+v", dsOK)
	}
}

func TestTagProvesWithTopLevelConstNoPanic(t *testing.T) {
	cp, ds := parseAndCheckPhase2(t, `
const MAX_PCT = 50

schema Flags @ "flags.json" {
  pct: int
}

tag SafePct proves (Flags.pct <= MAX_PCT)

flow checkPct() -> Result<Unit, Error> read Flags.pct produces SafePct {
  let p = Flags.pct.get()?
  if p > MAX_PCT {
    return Err(error("too high"))
  }
  return Ok(Unit)
}
`)
	if len(ds) != 0 {
		t.Fatalf("expected clean check for tag proves referencing const, got %+v", ds)
	}
	if cp.Core == nil {
		t.Fatalf("expected Core IR to be populated")
	}
}


func TestConstValKeyFloatPrecision(t *testing.T) {
	k1 := constValKey(&ConstVal{Kind: ast.LitFloat, Float: 1.0000001})
	k2 := constValKey(&ConstVal{Kind: ast.LitFloat, Float: 1.0000002})
	if k1 == k2 {
		t.Fatalf("expected distinct float constValKeys, both were %q", k1)
	}
}

func TestMinInt64ModNegOneRejected(t *testing.T) {
	_, ds := parseAndCheckPhase2(t, `
const MIN = -9223372036854775807 - 1
const BAD = MIN % -1
`)
	if !hasDiagCodePhase2(ds, "E_OVERFLOW") {
		t.Fatalf("expected E_OVERFLOW for MinInt64 %% -1, got %+v", ds)
	}
}

func TestIntervalFixesAndShadowing(t *testing.T) {
	// 1. Local shadowing a global integer const must not leak the constant's interval.
	cp, ds := parseAndCheckPhase2(t, `
const X = 42

fn shadow(X: string) -> string {
  return X
}
`)
	if len(ds) != 0 {
		t.Fatalf("expected clean check, got %+v", ds)
	}
	cf := cp.Core.Funcs["shadow"]
	retCore := cf.Body[len(cf.Body)-1]
	a := &ivAnalyzer{cp: cp}
	if _, isInt := a.evalCoreAtom(retCore.Args[0], newIVEnv()); isInt {
		t.Fatalf("expected shadowed string local X not to resolve to global int const interval")
	}

	// 2. ivEnv.subsetOf accepts post-fixpoint containment after widening.
	narrow := newIVEnv()
	narrow.vals[1] = interval.Range(0, 10)
	narrow.diffs[diffKey{x: 1, y: 2}] = big.NewInt(5)
	wide := newIVEnv()
	wide.vals[1] = interval.Range(0, 100)
	wide.diffs[diffKey{x: 1, y: 2}] = big.NewInt(10)
	if !narrow.subsetOf(wide) {
		t.Fatalf("expected narrow env to be subsetOf wide env")
	}
	if wide.subsetOf(narrow) {
		t.Fatalf("expected wide env not to be subsetOf narrow env")
	}

	// 3. SatisfiesType inclusive span check.
	unionT := &types.Type{
		Kind:    types.KNamed,
		Name:    "Small",
		Base:    types.KInt,
		IsUnion: true,
		Literals: []ast.Literal{
			{Kind: ast.LitInt, Int: 1},
			{Kind: ast.LitInt, Int: 2},
		},
	}
	if interval.SatisfiesType(interval.Range(1, 3), unionT) {
		t.Fatalf("expected [1, 3] (3 elements) not to satisfy 2-element union {1, 2}")
	}
	if !interval.SatisfiesType(interval.Range(1, 2), unionT) {
		t.Fatalf("expected [1, 2] to satisfy union {1, 2}")
	}
}

func TestCoreIRAndCollectFlowCallsInExpr(t *testing.T) {
	cp, ds := parseAndCheckPhase2(t, `
flow stepA() -> Result<int, Error> {
  return Ok(1)
}

flow stepB(v: int) -> Result<int, Error> {
  return Ok(v + 1)
}

flow entry() -> Result<int, Error> {
  let x = stepB(stepA()?)?
  return Ok(x)
}
`)
	if len(ds) != 0 {
		t.Fatalf("expected clean check, got %+v", ds)
	}
	if cp.Core == nil || len(cp.Core.Funcs) != 3 {
		t.Fatalf("expected 3 functions in Core IR, got %+v", cp.Core)
	}
	letSt := cp.Funcs["entry"].Decl.Body.Stmts[0].(*ast.LetStmt)
	calls := CollectFlowCallsInExpr(cp, letSt.Value)
	if len(calls) != 2 {
		t.Fatalf("expected 2 flow calls in expr, got %d", len(calls))
	}
	if calls[0].Fun.(*ast.IdentExpr).Name != "stepA" || calls[1].Fun.(*ast.IdentExpr).Name != "stepB" {
		t.Fatalf("expected evaluation order [stepA, stepB], got [%s, %s]",
			calls[0].Fun.(*ast.IdentExpr).Name, calls[1].Fun.(*ast.IdentExpr).Name)
	}
}

func TestImportPathAndOpaqueHardening(t *testing.T) {
	for _, bad := range []string{".", "..", "./foo", "foo/../bar", "foo/./bar", "foo/.."} {
		if isValidGoImportPath(bad) {
			t.Errorf("expected isValidGoImportPath(%q) == false", bad)
		}
	}
	if !isValidGoImportPath("net/http") {
		t.Errorf("expected net/http to be valid import path")
	}
	for _, pair := range [][2]string{
		{"net/http", "Header"},
		{"net/url", "URL"},
		{"net/url", "Values"},
		{"sync", "Mutex"},
		{"crypto/tls", "Config"},
		{"encoding/json", "Decoder"},
		{"os", "FileInfo"},
	} {
		if isAllowedImmutableOpaqueValue(pair[0], pair[1]) {
			t.Errorf("expected %s.%s to be forbidden mutable opaque value", pair[0], pair[1])
		}
	}
	// Guard unused math import if edited later.
	_ = math.Float64bits(1.0)
}

func TestLeftToRightArgValKeySampling(t *testing.T) {
	// Even when the second argument mutates x (rejected by E_MATCH_STMT_IN_EXPR),
	// left-to-right sampling captures arg 0's valKey before checking arg 1.
	_, ds := parseAndCheckPhase2(t, `
tag Checked(v: string)

flow checkVal(v: string) -> Result<Unit, Error> produces Checked(v) {
  return Ok(Unit)
}

flow useVal(v: string, u: Unit) requires Checked(v) {}

flow run(flag: bool) -> Result<Unit, Error> {
  var x = "safe"
  checkVal(x)?
  useVal(x, match flag {
    true => { x = "evil" }
    false => {}
  })
  return Ok(Unit)
}
`)
	if !hasDiagCodePhase2(ds, "E_MATCH_STMT_IN_EXPR") {
		t.Fatalf("expected E_MATCH_STMT_IN_EXPR, got %+v", ds)
	}
	if hasDiagCodePhase2(ds, "E_FLOW_ORDER") {
		t.Fatalf("arg 0 valKey should be captured before arg 1 mutation, got %+v", ds)
	}
}
