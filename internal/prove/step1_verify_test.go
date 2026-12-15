package prove_test

import (
	"context"
	"math"
	"math/big"
	"os/exec"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/codegen"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/prove"
	"probatio-ire/internal/smt"
)

func parseAndCheck(t *testing.T, src string) (*checker.CheckedProgram, []diag.Diagnostic) {
	t.Helper()
	f, perrs := parser.ParseSource("step1.ire", src)
	if len(perrs) > 0 {
		t.Fatalf("unexpected parse errors: %v", perrs)
	}
	return checker.Check(&ast.Program{Files: []*ast.File{f}})
}

func hasDiagCode(ds []diag.Diagnostic, code string) bool {
	for _, d := range ds {
		if d.Code == code {
			return true
		}
	}
	return false
}

func TestIntervalElisionAndGuaranteedOverflow(t *testing.T) {
	t.Run("refined_and_loop_ops_elide_safe_helpers", func(t *testing.T) {
		src := `
type Pct = int where 0..100

fn combine(a: Pct, b: Pct) -> int {
  let s = a + b
  let p = a * b
  return s + p
}

fn loopSum() -> int {
  var i = 0
  while i < 10 {
    i = i + 1
  }
  return i
}

fn unbounded(x: int, y: int) -> int {
  return x + y
}
`
		cp, ds := parseAndCheck(t, src)
		if len(ds) > 0 {
			t.Fatalf("unexpected diags: %v", ds)
		}
		files, err := codegen.EmitModule(cp, "probatio-ire-app")
		if err != nil {
			t.Fatalf("codegen: %v", err)
		}
		mainGo := string(files["main.go"])
		if strings.Count(mainGo, "rt.SafeAdd") != 1 {
			t.Fatalf("expected exactly 1 rt.SafeAdd (for unbounded x+y), got %d in:\n%s", strings.Count(mainGo, "rt.SafeAdd"), mainGo)
		}
		if strings.Contains(mainGo, "rt.SafeMul") {
			t.Fatalf("expected a*b for Pct to elide rt.SafeMul:\n%s", mainGo)
		}
	})

	t.Run("guaranteed_range_overflow_rejected_at_compile_time", func(t *testing.T) {
		src := `
type Huge = int where 9000000000000000000..9223372036854775807

fn boom(a: Huge, b: Huge) -> int {
  return a + b
}
`
		_, ds := parseAndCheck(t, src)
		if !hasDiagCode(ds, "E_OVERFLOW") {
			t.Fatalf("expected E_OVERFLOW for Huge + Huge, got %v", ds)
		}
	})
}

func TestAffineConsumesSemanticsAndDiff(t *testing.T) {
	header := `
tag Approval
tag Ticket(id)

flow grant()
  produces Approval
{
  print("grant")
}

flow spend()
  consumes Approval
{
  print("spend")
}

flow issue(id: string)
  produces Ticket(id)
{
  print(id)
}

flow redeem(id: string)
  consumes Ticket(id)
{
  print(id)
}
`
	t.Run("single_consume_and_reproduce_and_drop_ok", func(t *testing.T) {
		src := header + `
entry flow main() -> Result<Unit, Error> {
  grant()
  spend()
  grant()
  spend()
  grant()
  let a = "t-1"
  let b = "t-2"
  issue(a)
  issue(b)
  redeem(a)
  redeem(b)
  return Ok(unit())
}
`
		_, ds := parseAndCheck(t, src)
		if len(ds) > 0 {
			t.Fatalf("expected clean check, got %v", ds)
		}
	})

	t.Run("double_consume_rejected", func(t *testing.T) {
		src := header + `
entry flow main() -> Result<Unit, Error> {
  grant()
  spend()
  spend()
  return Ok(unit())
}
`
		cp, ds := parseAndCheck(t, src)
		if !hasDiagCode(ds, "E_TAG_CONSUMED") {
			t.Fatalf("expected E_TAG_CONSUMED, got %v", ds)
		}
		rep := prove.Run(context.Background(), "double.ire", cp, prove.Options{})
		if rep.Verdict != "FAIL" {
			t.Fatalf("expected prove FAIL, got %s", rep.Verdict)
		}
		found := false
		for _, f := range rep.Findings {
			if f.Code == "DOUBLE_CONSUME" && len(f.Trace) >= 3 {
				found = true
			}
		}
		if !found {
			t.Fatalf("expected DOUBLE_CONSUME with trace >= 3, got %+v", rep.Findings)
		}
	})

	t.Run("bound_tag_alias_killed_on_consume", func(t *testing.T) {
		src := header + `
entry flow main() -> Result<Unit, Error> {
  let id = "t-99"
  let alias = id
  issue(id)
  redeem(alias)
  redeem(id)
  return Ok(unit())
}
`
		_, ds := parseAndCheck(t, src)
		if !hasDiagCode(ds, "E_TAG_CONSUMED") {
			t.Fatalf("expected E_TAG_CONSUMED across let alias, got %v", ds)
		}
	})

	t.Run("consumed_in_one_branch_kills_after_join", func(t *testing.T) {
		src := header + `
flow maybe(flag: bool) -> Result<Unit, Error> {
  grant()
  if flag {
    spend()
  }
  spend()
  return Ok(unit())
}
`
		_, ds := parseAndCheck(t, src)
		if !hasDiagCode(ds, "E_TAG_CONSUMED") {
			t.Fatalf("expected E_TAG_CONSUMED after partial-branch consume, got %v", ds)
		}
	})

	t.Run("outer_tag_consumed_in_loop_rejected_unless_reproduced", func(t *testing.T) {
		bad := header + `
flow loopBad() {
  grant()
  var i = 0
  while i < 2 {
    spend()
    i = i + 1
  }
}
`
		_, ds := parseAndCheck(t, bad)
		if !hasDiagCode(ds, "E_TAG_CONSUMED_IN_LOOP") {
			t.Fatalf("expected E_TAG_CONSUMED_IN_LOOP, got %v", ds)
		}

		good := header + `
flow loopGood() {
  var i = 0
  while i < 2 {
    grant()
    spend()
    i = i + 1
  }
}
`
		_, ds2 := parseAndCheck(t, good)
		if len(ds2) > 0 {
			t.Fatalf("expected re-produce inside loop to succeed, got %v", ds2)
		}
	})

	t.Run("duplicate_requires_and_consumes_and_main_consumes_rejected", func(t *testing.T) {
		src := `
tag T
flow both()
  requires T
  consumes T
{
  print("x")
}
entry flow main() -> Result<Unit, Error>
  consumes T
{
  return Ok(unit())
}
`
		_, ds := parseAndCheck(t, src)
		if !hasDiagCode(ds, "E_DUPLICATE_TAG") || !hasDiagCode(ds, "E_MAIN_SIG") {
			t.Fatalf("expected E_DUPLICATE_TAG and E_MAIN_SIG, got %v", ds)
		}
	})

	t.Run("manifest_diff_rates_consumes_removed_high", func(t *testing.T) {
		cp1, ds1 := parseAndCheck(t, `
tag T
flow act()
  consumes T
{ print("x") }
`)
		cp2, ds2 := parseAndCheck(t, `
tag T
flow act()
{ print("x") }
`)
		if len(ds1) > 0 || len(ds2) > 0 {
			t.Fatalf("unexpected diags: %v / %v", ds1, ds2)
		}
		diffs := manifest.Diff(manifest.Build(cp1), manifest.Build(cp2))
		found := false
		for _, d := range diffs {
			if d.Kind == "consumes_removed" && d.Risk == "HIGH" {
				found = true
			}
		}
		if !found {
			t.Fatalf("expected HIGH consumes_removed diff, got %+v", diffs)
		}
	})
}

func TestProveUnreachableAndBoundedAndZ3(t *testing.T) {
	t.Run("unreachable_cyclic_tags_and_flows_flagged", func(t *testing.T) {
		src := `
tag A
tag B
flow stepA()
  requires B
  produces A
{ print("a") }
flow stepB()
  requires A
  produces B
{ print("b") }
`
		cp, ds := parseAndCheck(t, src)
		if len(ds) > 0 {
			t.Fatalf("unexpected diags: %v", ds)
		}
		rep := prove.Run(context.Background(), "cycle.ire", cp, prove.Options{})
		if rep.Verdict != "FAIL" || len(rep.ModelCheck.UnreachableTags) != 2 || len(rep.ModelCheck.UnreachableFlows) != 2 {
			t.Fatalf("expected cyclic tags/flows unreachable, got %+v", rep)
		}
	})

	t.Run("search_bound_reports_unverified", func(t *testing.T) {
		src := `
tag T1
tag T2
tag T3
flow f1() produces T1 { print("1") }
flow f2() requires T1 produces T2 { print("2") }
flow f3() requires T2 produces T3 { print("3") }
`
		cp, ds := parseAndCheck(t, src)
		if len(ds) > 0 {
			t.Fatalf("unexpected diags: %v", ds)
		}
		rep := prove.Run(context.Background(), "chain.ire", cp, prove.Options{MaxSteps: 1})
		if !rep.ModelCheck.Bounded {
			t.Fatalf("expected bounded=true for max_steps=1, got %+v", rep)
		}
	})

	t.Run("real_z3_proofs_and_counterexamples", func(t *testing.T) {
		z3Path, err := exec.LookPath("z3")
		if err != nil {
			t.Skip("z3 binary not installed on PATH")
		}
		src := `
type Pct = int where 0..100

fn addPct(a: Pct, b: Pct) -> int {
  return a + b
}

fn guardedAvg(a: int, b: int) -> int {
  if a >= 0 && a <= 1000 && b >= 0 && b <= 1000 {
    return (a + b) / 2
  }
  return 0
}

fn rawAdd(a: int, b: int) -> int {
  return a + b
}

fn divNonZero(a: int, b: int) -> int {
  if b != 0 {
    return a / b
  }
  return 0
}

fn withLoop(n: int) -> int {
  var i = 0
  while i < n {
    i = i + 1
  }
  return i
}
`
		cp, ds := parseAndCheck(t, src)
		if len(ds) > 0 {
			t.Fatalf("unexpected diags: %v", ds)
		}
		check := func(name string) smt.FuncResult {
			u, err := smt.EmitFunction(cp, name)
			if err != nil {
				t.Fatalf("EmitFunction(%s): %v", name, err)
			}
			return smt.CheckUnit(context.Background(), z3Path, u)
		}
		if r := check("addPct"); r.Status != "PROVED" {
			t.Fatalf("addPct expected PROVED, got %+v", r)
		}
		if r := check("guardedAvg"); r.Status != "PROVED" {
			t.Fatalf("guardedAvg expected PROVED, got %+v", r)
		}
		ra := check("rawAdd")
		if ra.Status != "COUNTEREXAMPLE" || len(ra.Results) == 0 || len(ra.Results[0].Counterexample) != 2 {
			t.Fatalf("rawAdd expected COUNTEREXAMPLE with (a, b), got %+v", ra)
		}
		aBig, ok1 := new(big.Int).SetString(ra.Results[0].Counterexample["a"], 10)
		bBig, ok2 := new(big.Int).SetString(ra.Results[0].Counterexample["b"], 10)
		if !ok1 || !ok2 {
			t.Fatalf("invalid decimal counterexample: %+v", ra.Results[0].Counterexample)
		}
		sum := new(big.Int).Add(aBig, bBig)
		if sum.Cmp(big.NewInt(math.MinInt64)) >= 0 && sum.Cmp(big.NewInt(math.MaxInt64)) <= 0 {
			t.Fatalf("Z3 counterexample (%s + %s = %s) did NOT actually overflow int64", aBig, bBig, sum)
		}
		rd := check("divNonZero")
		if rd.Status != "COUNTEREXAMPLE" {
			t.Fatalf("divNonZero expected COUNTEREXAMPLE for MinInt64/-1, got %+v", rd)
		}
		ce := rd.Results[0].Counterexample
		if ce["a"] != "-9223372036854775808" || ce["b"] != "-1" {
			t.Fatalf("divNonZero expected a=MinInt64, b=-1, got %+v", ce)
		}
		wl := check("withLoop")
		if wl.Supported || wl.Status != "UNVERIFIED" {
			t.Fatalf("withLoop expected unsupported/UNVERIFIED, got %+v", wl)
		}
	})
}
