package parser_test

import (
	"testing"

	"probatio-ire/internal/parser"
)

func TestIssue2InlineWhereCommaDoesNotSwallowNextParamOrField(t *testing.T) {
	src := `
type Multi = string where nonempty, len(2..8), prefix("a")

struct S {
  a: int where 1..10,
  b: int
}

fn f(x: int where 1..10, y: string) -> Result<int where 1..10, Error> {
  return Ok(x)
}

fn g(x: int where 1..10, prefix: string, len: int) -> int {
  return x + len
}
`
	f, ds := parser.ParseSource("inline_where.ire", src)
	if len(ds) > 0 {
		t.Fatalf("expected inline where types followed by comma to parse cleanly, got diagnostics: %+v", ds)
	}
	if f == nil || len(f.Decls) != 4 {
		t.Fatalf("expected 4 declarations, got %+v", f)
	}
}
