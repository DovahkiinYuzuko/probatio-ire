package checker_test

import (
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/parser"
)

func checkSrc(t *testing.T, src string) []diag.Diagnostic {
	t.Helper()
	f, pds := parser.ParseSource("test.ire", src)
	if len(pds) > 0 {
		t.Fatalf("unexpected parse errors: %v", pds)
	}
	prog := &ast.Program{Files: []*ast.File{f}}
	_, cds := checker.Check(prog)
	return cds
}

func assertHasCode(t *testing.T, ds []diag.Diagnostic, code string, cat diag.Category) {
	t.Helper()
	for _, d := range ds {
		if d.Code == code && (cat == "" || d.Category == cat) {
			return
		}
	}
	t.Fatalf("expected diagnostic code=%s category=%s, got %v", code, cat, ds)
}

func assertClean(t *testing.T, src string) {
	t.Helper()
	if ds := checkSrc(t, src); len(ds) > 0 {
		t.Fatalf("expected no diagnostics, got:\n%v", ds)
	}
}

func TestAcceptRejectSelfTests(t *testing.T) {
	assertClean(t, `
type Port = int where 1..65535 accept(1, 8080, 65535) reject(0, -5, 65536)
type Code = string where nonempty, len(3..5), prefix("WK") accept("WK1", "WK999") reject("", "WK", "AB1")
`)
	ds := checkSrc(t, `
type Theme = "light" | "dark" accept("green") reject("light")
`)
	assertHasCode(t, ds, "E_ACCEPT_FAIL", diag.CatCodeFix)
	assertHasCode(t, ds, "E_REJECT_FAIL", diag.CatCodeFix)
}

func TestConstOverflowAndDivZero(t *testing.T) {
	ds := checkSrc(t, `
fn boom() -> int {
  let a: int = 9223372036854775807 + 1
  let b: int = -9223372036854775808 / -1
  let c: int = 42 % 0
  return a + b + c
}
`)
	assertHasCode(t, ds, "E_OVERFLOW", diag.CatCodeFix)
	assertHasCode(t, ds, "E_DIV_ZERO", diag.CatCodeFix)
}

func TestOptionNarrowingInvalidation(t *testing.T) {
	assertClean(t, `
fn ok(x: string?) -> string {
  if x != None {
    return x
  }
  return "fallback"
}
`)
	// Reassignment inside branch invalidates narrowing
	ds := checkSrc(t, `
fn reassigned(init: string?) -> string {
  var x: string? = init
  if x != None {
    x = None
    return x
  }
  return "fallback"
}
`)
	assertHasCode(t, ds, "E_NULL_SAFETY", diag.CatCodeFix)

	// Mutation inside while loop invalidates narrowing
	ds = checkSrc(t, `
fn loopMutated(init: string?, items: List<string>) -> string {
  var x: string? = init
  if x != None {
    for _ in items {
      let s: string = x
      x = None
      _ = s
    }
  }
  return "done"
}
`)
	assertHasCode(t, ds, "E_NULL_SAFETY", diag.CatCodeFix)
}

func TestMatchExhaustivenessAndPriorExclusion(t *testing.T) {
	// Prior `if t == "a" { return ... }` allows matching only remaining variants
	assertClean(t, `
type Tri = "a" | "b" | "c"
fn pick(t: Tri) -> int {
  if t == "a" {
    return 1
  }
  return match t {
    "b" => 2,
    "c" => 3,
  }
}
`)
	ds := checkSrc(t, `
type Tri = "a" | "b" | "c"
fn incomplete(t: Tri) -> int {
  return match t {
    "a" => 1,
    "b" => 2,
  }
}
`)
	assertHasCode(t, ds, "E_NON_EXHAUSTIVE", diag.CatCodeFix)

	ds = checkSrc(t, `
type Tri = "a" | "b" | "c"
fn deadArm(t: Tri) -> int {
  return match t {
    "a" => 1,
    "b" => 2,
    "c" => 3,
    _ => 4,
  }
}
`)
	assertHasCode(t, ds, "E_DEAD_CASE", diag.CatCodeFix)
}

func TestProofTagsDeferredAndBranchIntersection(t *testing.T) {
	// Calling Result-returning flow without unwrapping does NOT grant tag
	ds := checkSrc(t, `
tag Ready
flow prepare() -> Result<Unit, Error> produces Ready { return Ok(unit()) }
flow act() requires Ready {}
flow main() {
  let _ = prepare()
  act()
}
`)
	assertHasCode(t, ds, "E_FLOW_ORDER", diag.CatCodeFix)

	// Unwrapping with ? grants the tag
	assertClean(t, `
tag Ready
flow prepare() -> Result<Unit, Error> produces Ready { return Ok(unit()) }
flow act() requires Ready {}
flow main() -> Result<Unit, Error> {
  prepare()?
  act()
  return Ok(unit())
}
`)

	// Only one branch establishing tag does NOT satisfy requires after if
	ds = checkSrc(t, `
tag Ready
flow prepare() produces Ready {}
flow act() requires Ready {}
flow main() {
  let flag = true
  if flag {
    prepare()
  }
  act()
}
`)
	assertHasCode(t, ds, "E_FLOW_ORDER", diag.CatCodeFix)

	// Both branches establishing tag satisfies requires after if
	assertClean(t, `
tag Ready
flow prepare() produces Ready {}
flow act() requires Ready {}
flow main() {
  let flag = true
  if flag {
    prepare()
  } else {
    prepare()
  }
  act()
}
`)
}

func TestPureIsolationAndCapabilities(t *testing.T) {
	ds := checkSrc(t, `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}
fn pureBad() {
  print("nope")
}
flow capBad() -> Result<Unit, Error>
  read Cfg.a
  write Cfg.a
{
  let x = Cfg.b.get()?
  emit Cfg.b.set(x)
  emit Cfg.setDynamic("b", jsonStr("v"))
  return Ok(unit())
}
`)
	assertHasCode(t, ds, "E_PURE_IO", diag.CatContractChange)
	assertHasCode(t, ds, "E_CAP_READ", diag.CatContractChange)
	assertHasCode(t, ds, "E_CAP_WRITE", diag.CatContractChange)
}

func TestExternForbidsDirectRefinedReturn(t *testing.T) {
	ds := checkSrc(t, `
type NonEmpty = string where nonempty
extern pure fn os.Getenv(k: string) -> NonEmpty as badGet
`)
	assertHasCode(t, ds, "E_FFI_REFINED_RET", diag.CatContractChange)

	assertClean(t, `
type NonEmpty = string where nonempty
extern fn os.Getenv(k: string) -> Result<NonEmpty, Error> as goodGet
`)
}

func TestOrNoneGuardNarrowingAndSoundness(t *testing.T) {
	// Early return on compound `||` narrows all guarded optionals afterward
	assertClean(t, `
fn sumThree(a: int?, b: int?, c: int?) -> int {
  if a == None || b == None || c == None {
    return 0
  }
  return a + b + c
}
`)
	// Negated `&&` (De Morgan) also narrows in the exit branch
	assertClean(t, `
fn sumTwoNegAnd(a: int?, b: int?) -> int {
  if !(a != None && b != None) {
    return 0
  }
  return a + b
}
`)
	// Chained short-circuit inside `||`
	assertClean(t, `
fn isBlankBoth(a: string?, b: string?) -> bool {
  return a == None || b == None || len(a) == 0 || len(b) == 0
}
`)
	// Negative: `then` branch of `a != None || b != None` must NOT narrow either variable
	ds := checkSrc(t, `
fn unsafeSum(a: int?, b: int?) -> int {
  if a != None || b != None {
    return a + b
  }
  return 0
}
`)
	assertHasCode(t, ds, "E_OP_TYPE", diag.CatCodeFix)
	ds2 := checkSrc(t, `
fn unsafeReturn(a: int?, b: int?) -> int {
  if a != None || b != None {
    return a
  }
  return 0
}
`)
	assertHasCode(t, ds2, "E_NULL_SAFETY", diag.CatCodeFix)
}
