package checker_test

import (
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/parser"
)

func TestIssue2WhileCondMatchContinueIntervalSoundness(t *testing.T) {
	src := `
fn f(flag: bool, flag2: bool) -> int {
  var x = 0
  while flag2 && (match flag {
    true => { x = 9223372036854775807; continue }
    false => true
  }) {
    let y = x + 1
    return y
  }
  return x
}
`
	f, pds := parser.ParseSource("test.ire", src)
	if len(pds) > 0 {
		t.Fatalf("unexpected parse errors: %v", pds)
	}
	prog := &ast.Program{Files: []*ast.File{f}}
	cp, cds := checker.Check(prog)
	if len(cds) > 0 {
		t.Fatalf("unexpected checker errors: %v", cds)
	}
	for expr, proved := range cp.ProvedSafeOps {
		if bin, ok := expr.(*ast.BinaryExpr); ok && bin.Op == "+" && proved {
			t.Fatalf("expected x + 1 inside while body to NOT be marked ProvedSafeOps when while condition mutates x and continues")
		}
	}
}

func TestIssue2WhileCondTagLeakageBlocked(t *testing.T) {
	// 1. Affine double-consumption via while condition + break must fail
	ds1 := checkSrc(t, `
tag Token

flow check() -> bool produces Token {
  return true
}

flow spend() consumes Token {}

entry flow main() {
  while check() {
    spend()
    break
  }
  spend()
}
`)
	assertHasCode(t, ds1, "E_FLOW_ORDER", diag.CatCodeFix)

	// 2. Write-invalidated tag produced in while condition must not leak past loop
	ds2 := checkSrc(t, `
schema S @ "s.json" {
  x: int
}
tag Valid

flow checkValid() -> bool read S.x produces Valid {
  return true
}

flow mutate() write S.x {
  emit S.x.set(1)
}

flow useValid() requires Valid {}

entry flow main() read S.x write S.x {
  while checkValid() {
    mutate()
    break
  }
  useValid()
}
`)
	assertHasCode(t, ds2, "E_FLOW_ORDER", diag.CatCodeFix)

	// 3. Consuming inside the body only (without leaking post-loop) remains valid
	assertClean(t, `
tag Token

flow check() -> bool produces Token {
  return true
}

flow spend() consumes Token {}

entry flow main() {
  while check() {
    spend()
    break
  }
}
`)
}

func TestIssue2IntersectFromValKeyPreserved(t *testing.T) {
	// Branch mutation before verify(x) must mint a fresh valKey so verify(x); use(x) succeeds
	assertClean(t, `
tag Verified(v: int)

flow verify(v: int) produces Verified(v) {}
flow use(v: int) requires Verified(v) {}

entry flow main() {
  var x = 10
  let cond = true
  if cond {
    x = 20
  }
  verify(x)
  use(x)
}
`)

	// Branch mutation after verify(x) must still invalidate Verified(x)
	ds := checkSrc(t, `
tag Verified(v: int)

flow verify(v: int) produces Verified(v) {}
flow use(v: int) requires Verified(v) {}

entry flow main() {
  var x = 10
  let cond = true
  verify(x)
  if cond {
    x = 20
  }
  use(x)
}
`)
	assertHasCode(t, ds, "E_FLOW_ORDER", diag.CatCodeFix)
}

func TestIssue2RejectResultInInterpToStringPrint(t *testing.T) {
	base := `
fn fallible() -> Result<int, Error> {
  return Ok(42)
}
`
	ds1 := checkSrc(t, base+`
fn badInterp() -> string {
  return "${fallible()}"
}
`)
	assertHasCode(t, ds1, "E_UNHANDLED_RESULT", diag.CatCodeFix)

	ds2 := checkSrc(t, base+`
fn badToString() -> string {
  return toString(fallible())
}
`)
	assertHasCode(t, ds2, "E_UNHANDLED_RESULT", diag.CatCodeFix)

	ds3 := checkSrc(t, base+`
entry flow main() {
  print(fallible())
}
`)
	assertHasCode(t, ds3, "E_UNHANDLED_RESULT", diag.CatCodeFix)
}

func TestIssue2TransitiveReadDepsAndSchemaViewValidation(t *testing.T) {
	ds1 := checkSrc(t, `
schema S @ "s.json" {
  a: int
}
tag T1
tag T2

flow step1() -> Result<Unit, Error>
  read S.a
  produces T1
{
  let _ = S.a.get()?
  return Ok(unit())
}

flow step2() -> Result<Unit, Error>
  requires T1
  produces T2
{
  return Ok(unit())
}

flow useT2() requires T2 {}

entry flow main() -> Result<Unit, Error>
  read S.a
  write S.a
{
  step1()?
  step2()?
  emit S.a.set(99)
  useT2()
  return Ok(unit())
}
`)
	assertHasCode(t, ds1, "E_FLOW_ORDER", diag.CatCodeFix)

	ds2 := checkSrc(t, `
schema S @ "s.json" {
  a: int
}

entry flow main() -> Result<Unit, Error>
  read S
{
  let _ = S.view("nonexistent.typo")?
  return Ok(unit())
}
`)
	assertHasCode(t, ds2, "E_UNKNOWN_KEY", diag.CatCodeFix)
}

func TestIssue2EqualityContextualTypingAndFFIPolicy(t *testing.T) {
	assertClean(t, `
type Theme = "light" | "dark"

fn eqOpt(x: Theme?) -> bool {
  return x == Some("light") && Some("dark") == x
}

fn eqRes(r: Result<int, Error>) -> Result<string, Error> {
  if r == Err(error("e")) || Err(error("e")) == r {
    return Ok("err")
  }
  return Ok("ok")
}
`)

	for _, bad := range []string{
		`extern fn "example.com/pkg".Foo() -> Unit as foo`,
		`extern fn "golang.org/x/sys/unix".Getpid() -> int as pid`,
		`extern fn "crypto/internal/alias".AnyOverlap() -> bool as ov`,
		`extern fn "net/http".Get(u: string) -> string as httpGet`,
		`extern fn net.LookupHost(h: string) -> string as lookup`,
	} {
		ds := checkSrc(t, bad)
		assertHasCode(t, ds, "E_FFI_PKG", diag.CatContractChange)
	}

	assertClean(t, `
extern fn os.Getenv(k: string) -> string as getEnv
opaque type Addr = "net/netip".Addr
`)
}
