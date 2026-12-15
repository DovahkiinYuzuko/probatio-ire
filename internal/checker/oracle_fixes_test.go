package checker_test

import (
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func oracleHasCode(codes []string, want string) bool {
	for _, c := range codes {
		if c == want {
			return true
		}
	}
	return false
}

func TestOracleB1RequiresCannotCallConsumes(t *testing.T) {
	src := `
tag Ticket

flow issue()
  produces Ticket
{
  print("issued")
}

flow spend()
  consumes Ticket
{
  print("spent")
}

flow sneak()
  requires Ticket
{
  spend()
}

entry flow main() -> Result<Unit, Error> {
  issue()
  sneak()
  sneak()
  return Ok(unit())
}
`
	_, codes, msg := checkProgramSrc(t, src)
	if !oracleHasCode(codes, "E_TAG_BORROWED") {
		t.Fatalf("expected E_TAG_BORROWED when `requires` flow calls `consumes` flow, got codes=%v msg=%s", codes, msg)
	}
}

func TestOracleB1RequiresCanConsumeAfterLocalProduce(t *testing.T) {
	src := `
tag Ticket

flow issue()
  produces Ticket
{
  print("issued")
}

flow spend()
  consumes Ticket
{
  print("spent")
}

flow refreshAndSpend()
  requires Ticket
{
  issue()
  spend()
}

entry flow main() -> Result<Unit, Error> {
  issue()
  refreshAndSpend()
  return Ok(unit())
}
`
	_, codes, msg := checkProgramSrc(t, src)
	if len(codes) != 0 {
		t.Fatalf("expected clean check when re-produced locally, got codes=%v msg=%s", codes, msg)
	}
}

func TestOracleB2RepeatedResultUnwrapRejected(t *testing.T) {
	srcTry := `
tag Gate

flow mk() -> Result<Unit, Error>
  produces Gate
{
  return Ok(unit())
}

flow spend()
  consumes Gate
{
  print("spent")
}

entry flow main() -> Result<Unit, Error> {
  let r = mk()
  let _ = r?
  spend()
  let _ = r?
  spend()
  return Ok(unit())
}
`
	_, codes, msg := checkProgramSrc(t, srcTry)
	if !oracleHasCode(codes, "E_TAG_CONSUMED") {
		t.Fatalf("expected E_TAG_CONSUMED on repeated `?` unwrap, got codes=%v msg=%s", codes, msg)
	}

	srcMatch := `
tag Gate

flow mk() -> Result<Unit, Error>
  produces Gate
{
  return Ok(unit())
}

flow spend()
  consumes Gate
{
  print("spent")
}

entry flow main() -> Result<Unit, Error> {
  let r = mk()
  match r {
    Ok(_) => {
      spend()
      match r {
        Ok(_) => { spend() }
        Err(e) => { return Err(e) }
      }
    }
    Err(e) => { return Err(e) }
  }
  return Ok(unit())
}
`
	_, codesM, msgM := checkProgramSrc(t, srcMatch)
	if !oracleHasCode(codesM, "E_TAG_CONSUMED") {
		t.Fatalf("expected E_TAG_CONSUMED on repeated match Ok unwrap, got codes=%v msg=%s", codesM, msgM)
	}
}

func TestOracleB2ShortCircuitConsumeAndB3WriteInvalidation(t *testing.T) {
	srcAnd := `
tag Gate

flow mk()
  produces Gate
{
  print("mk")
}

flow spendBool() -> bool
  consumes Gate
{
  return true
}

entry flow main(flag: bool) -> Result<Unit, Error> {
  mk()
  let _ = flag && spendBool()
  let _ = spendBool()
  return Ok(unit())
}
`
	_, codes, msg := checkProgramSrc(t, srcAnd)
	if !oracleHasCode(codes, "E_TAG_CONSUMED") {
		t.Fatalf("expected E_TAG_CONSUMED after `&&` RHS consume, got codes=%v msg=%s", codes, msg)
	}

	srcOr := strings.Replace(srcAnd, "&&", "||", 1)
	_, codesOr, msgOr := checkProgramSrc(t, srcOr)
	if !oracleHasCode(codesOr, "E_TAG_CONSUMED") {
		t.Fatalf("expected E_TAG_CONSUMED after `||` RHS consume, got codes=%v msg=%s", codesOr, msgOr)
	}

	srcInv := `
schema Cfg @ "cfg.json" {
  mode: string
}
tag Checked

flow verify() -> Result<Unit, Error>
  read Cfg.mode
  produces Checked
{
  let _ = Cfg.mode.get()?
  return Ok(unit())
}

flow mutate() -> bool
  write Cfg.mode
{
  emit Cfg.mode.set("dirty")
  return true
}

flow deploy()
  requires Checked
{
  print("deploy")
}

entry flow main(flag: bool) -> Result<Unit, Error> {
  verify()?
  let _ = flag && mutate()
  deploy()
  return Ok(unit())
}
`
	_, codesInv, msgInv := checkProgramSrc(t, srcInv)
	if !oracleHasCode(codesInv, "E_FLOW_ORDER") {
		t.Fatalf("expected E_FLOW_ORDER after `&&` RHS write invalidation, got codes=%v msg=%s", codesInv, msgInv)
	}
}

func TestOracleB2WhileCondConsumeRejected(t *testing.T) {
	src := `
tag Gate

flow mk()
  produces Gate
{
  print("mk")
}

flow spendBool() -> bool
  consumes Gate
{
  return true
}

entry flow main() -> Result<Unit, Error> {
  mk()
  while spendBool() {
    print("loop")
  }
  return Ok(unit())
}
`
	_, codes, msg := checkProgramSrc(t, src)
	if !oracleHasCode(codes, "E_TAG_CONSUMED_IN_LOOP") {
		t.Fatalf("expected E_TAG_CONSUMED_IN_LOOP for consume inside while condition, got codes=%v msg=%s", codes, msg)
	}
}

func TestOracleG2ForbiddenAndMutableOpaqueRejected(t *testing.T) {
	for _, pkg := range []string{"runtime", "os", "sync"} {
		src := `opaque type Bad = "` + pkg + `".File`
		_, codes, msg := checkProgramSrc(t, src)
		if !oracleHasCode(codes, "E_FFI_PKG") {
			t.Fatalf("pkg %q: expected E_FFI_PKG, got codes=%v msg=%s", pkg, codes, msg)
		}
	}
	for _, decl := range []string{
		`opaque type Buf = "bytes".Buffer`,
		`opaque type Bld = "strings".Builder`,
		`opaque type BI = "math/big".Int`,
	} {
		_, codes, msg := checkProgramSrc(t, decl)
		if !oracleHasCode(codes, "E_FFI_OPAQUE_MUTABLE") {
			t.Fatalf("decl %q: expected E_FFI_OPAQUE_MUTABLE, got codes=%v msg=%s", decl, codes, msg)
		}
	}
}

func TestOracleG6DivZeroHintFormatted(t *testing.T) {
	src := `
type Ten = int where 1..10
type Zero = int where 0..0
fn bad(x: Ten, y: Zero) -> int {
  return x / y
}
`
	f, perrs := parser.ParseSource("g6.ire", src)
	if len(perrs) > 0 {
		t.Fatalf("unexpected parse errors: %+v", perrs)
	}
	_, diags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	found := false
	for _, d := range diags {
		if d.Code == "E_DIV_ZERO" {
			found = true
			if strings.Contains(d.Hint, "%q") {
				t.Fatalf("E_DIV_ZERO hint contains raw format verb: %q", d.Hint)
			}
		}
	}
	if !found {
		t.Fatalf("expected E_DIV_ZERO diagnostic, got %+v", diags)
	}
}

func TestOracleG7TrailingDotDynamicEmitInvalidates(t *testing.T) {
	src := `
schema Cfg @ "cfg.json" {
  app: string
}
tag AppChecked

flow verify() -> Result<Unit, Error>
  read Cfg.app
  produces AppChecked
{
  let _ = Cfg.app.get()?
  return Ok(unit())
}

flow deploy()
  requires AppChecked
{
  print("ok")
}

entry flow main() -> Result<Unit, Error>
  write Cfg
{
  verify()?
  emit Cfg.setDynamic("app.", jsonStr("x"))
  deploy()
  return Ok(unit())
}
`
	_, codes, msg := checkProgramSrc(t, src)
	if !oracleHasCode(codes, "E_FLOW_ORDER") {
		t.Fatalf("expected E_FLOW_ORDER on trailing-dot dynamic emit, got codes=%v msg=%s", codes, msg)
	}
}
