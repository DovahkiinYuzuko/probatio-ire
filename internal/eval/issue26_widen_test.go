package eval_test

import (
	"bytes"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/eval"
	"probatio-ire/internal/parser"
)

func TestIssue26EvalExplicitWidenZeroCost(t *testing.T) {
	src := `
type Meter = int where 0..100
type StatVal = int where 0..999
type RoleSmall = "viewer" | "editor"
type RoleAll = "viewer" | "editor" | "admin"

fn sumStats(a: StatVal, b: StatVal) -> int {
  return a + b
}

entry flow main() -> Result<Unit, Error> {
  let m = Meter.parse(42)?
  let s = StatVal.widen(m)
  let r = RoleSmall.parse("editor")?
  let all = RoleAll.widen(r)
  let total = sumStats(s, StatVal.widen(s))
  print("${total}:${all}")
  return Ok(unit())
}
`
	f, pdiags := parser.ParseSource("eval_widen.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %v", cdiags)
	}
	var outBuf, errBuf bytes.Buffer
	exitCode, err := eval.Run(cp, eval.Options{
		DryRun: true,
		Stdout: &outBuf,
		Stderr: &errBuf,
	})
	if err != nil || exitCode != 0 {
		t.Fatalf("expected eval exit 0, got code=%d err=%v stderr=%q", exitCode, err, errBuf.String())
	}
	if !strings.HasPrefix(outBuf.String(), "84:editor\n") {
		t.Fatalf("expected stdout to start with %q, got %q", "84:editor\\n", outBuf.String())
	}
}
