package lexer_test

import (
	"strings"
	"testing"

	"probatio-ire/internal/lexer"
)

func TestLexBasicAndOperators(t *testing.T) {
	src := `// line comment
/* block
   comment αβ */
fn add(a: int, b: int) -> int {
    let x = a + b - 1 * 2 / 3 % 4;
    if x >= 0 && x <= 10 || x != 5 && x == 3 {
        let r = 1..10;
        let f = 3.14;
        return f;
    }
    match x { _ => !false | true }
}
`
	toks, err := lexer.Lex("test.ire", src)
	if err != nil {
		t.Fatalf("Lex failed: %v", err)
	}
	if len(toks) == 0 || toks[len(toks)-1].Kind != lexer.EOF {
		t.Fatalf("expected trailing EOF token")
	}
	// Verify line/col after multi-byte block comment
	if toks[0].Kind != lexer.IDENT || toks[0].Val != "fn" || toks[0].Pos.Line != 4 || toks[0].Pos.Col != 1 {
		t.Fatalf("unexpected first token: %+v", toks[0])
	}
}

func TestLexUTF8IdentifiersStringsAndInvalidUTF8(t *testing.T) {
	// ASCII + UTF-8 continuation identifier, pure UTF-8 identifier, escapes, interpolation, and invalid UTF-8 in string
	src := "let fooα = αβ1;\nlet s1 = \"plain ascii\";\nlet s2 = \"日本語 ${fooα} \\n\\t\\$end\";\nlet s3 = \"bad\xffbyte\";\n"
	toks, err := lexer.Lex("utf8.ire", src)
	if err != nil {
		t.Fatalf("Lex failed: %v", err)
	}
	var foundFooAlpha, foundAlphaNum, foundPlain, foundInterpStart, foundInterpEnd, foundBad bool
	for _, tok := range toks {
		switch {
		case tok.Kind == lexer.IDENT && tok.Val == "fooα":
			foundFooAlpha = true
		case tok.Kind == lexer.IDENT && tok.Val == "αβ1":
			foundAlphaNum = true
		case tok.Kind == lexer.STRING && tok.Val == "plain ascii":
			foundPlain = true
		case tok.Kind == lexer.INTERP_START && tok.Val == "日本語 ":
			foundInterpStart = true
		case tok.Kind == lexer.INTERP_END && tok.Val == " \n\t$end":
			foundInterpEnd = true
		case tok.Kind == lexer.STRING && tok.Val == "bad\ufffdbyte":
			foundBad = true
		}
	}
	if !foundFooAlpha || !foundAlphaNum || !foundPlain || !foundInterpStart || !foundInterpEnd || !foundBad {
		t.Fatalf("missing expected tokens: fooAlpha=%v alphaNum=%v plain=%v interpStart=%v interpEnd=%v bad=%v",
			foundFooAlpha, foundAlphaNum, foundPlain, foundInterpStart, foundInterpEnd, foundBad)
	}
}

func TestLexErrorsAndRuneColumns(t *testing.T) {
	// Multi-byte rune in block comment counts as 1 col (rune count)
	toks, err := lexer.Lex("col.ire", "/* あい */ x")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if toks[0].Kind != lexer.IDENT || toks[0].Val != "x" || toks[0].Pos.Line != 1 || toks[0].Pos.Col != 10 {
		t.Fatalf("expected col 10 after 2-rune block comment, got %+v", toks[0])
	}
	// Number suffix rejection (ASCII and UTF-8)
	if _, err := lexer.Lex("num.ire", "123abc"); err == nil || !strings.Contains(err.Error(), "unexpected suffix") {
		t.Fatalf("expected number suffix error for 123abc, got %v", err)
	}
	if _, err := lexer.Lex("num.ire", "123α"); err == nil || !strings.Contains(err.Error(), "unexpected suffix") {
		t.Fatalf("expected number suffix error for 123α, got %v", err)
	}
	// Single '&' rejection
	if _, err := lexer.Lex("amp.ire", "a & b"); err == nil || !strings.Contains(err.Error(), "single '&'") {
		t.Fatalf("expected single '&' error, got %v", err)
	}
	// Unterminated block comment
	if _, err := lexer.Lex("bc.ire", "/* oops"); err == nil || !strings.Contains(err.Error(), "unterminated block comment") {
		t.Fatalf("expected unterminated block comment error, got %v", err)
	}
}

func BenchmarkLexLargeProgram(b *testing.B) {
	chunk := `
fn compute(x: int, y: int) -> int {
    // compute bounded result
    let z = x + y * 2 - 1;
    if z >= 0 && z <= 1000 {
        return z;
    }
    let msg = "result is ${z}";
    return 0;
}
`
	src := strings.Repeat(chunk, 100)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		toks, err := lexer.Lex("bench.ire", src)
		if err != nil || len(toks) == 0 {
			b.Fatal(err)
		}
	}
}
