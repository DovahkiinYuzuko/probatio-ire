package prove

import (
	"context"
	"strings"
	"testing"

	"probatio-ire/internal/testutil"
)

func TestIssue27ProveResolvesUnionAndBigRatSMTUnverified(t *testing.T) {
	z3 := testutil.RequireZ3(t)

	t.Run("literal_union_and_linear_bigrat_pure_fns_prove_pass", func(t *testing.T) {
		src := `
opaque type BigRat = *"math/big".Rat
extern pure fn math/big.NewRat(a: int64, b: int64) -> BigRat as bigNewRat

type Phase = "draft" | "review" | "published"

fn advance(p: Phase) -> Phase {
  return match p {
    "draft" => "review",
    "review" => "published",
    "published" => "published",
  }
}

fn checkZeroSum(a: BigRat, b: BigRat, d: BigRat) -> bool {
  let before = a.add(b)
  let after = a.sub(d).add(b.add(d))
  if after.cmp(before) != 0 {
    let _boom = bigNewRat(1, 0)
    return false
  }
  return true
}

fn halfRoundTrip(a: BigRat) -> Result<BigRat, Error> {
  let two = bigNewRat(2, 1)
  let half = a.quo(two)?
  return Ok(half.mul(two))
}

entry flow main() -> Result<Unit, Error> {
  return Ok(unit())
}
`
		_, cp := mustParseAndCheck(t, src)
		rep := Run(context.Background(), "issue27_pass.ire", cp, Options{Solver: z3})
		if rep.Verdict != "PASS" {
			t.Fatalf("expected PASS verdict, got %s (findings=%+v, smt=%+v)", rep.Verdict, rep.Findings, rep.SMT)
		}
		if _, hasUnv := findCode(rep.Findings, "SMT_UNVERIFIED"); hasUnv {
			t.Fatalf("expected no SMT_UNVERIFIED findings, got %+v", rep.Findings)
		}
		if len(rep.SMT) != 3 {
			t.Fatalf("expected 3 SMT pure-function results, got %d (%+v)", len(rep.SMT), rep.SMT)
		}
		for _, fr := range rep.SMT {
			if fr.Status != "PROVED" {
				t.Fatalf("expected %s to be PROVED, got %+v", fr.Name, fr)
			}
		}
	})

	t.Run("nonlinear_bigrat_remains_soundly_unverified", func(t *testing.T) {
		src := `
opaque type BigRat = *"math/big".Rat
extern pure fn math/big.NewRat(a: int64, b: int64) -> BigRat as bigNewRat

fn nonLinearMul(a: BigRat, b: BigRat) -> BigRat {
  return a.mul(b)
}

entry flow main() -> Result<Unit, Error> {
  return Ok(unit())
}
`
		_, cp := mustParseAndCheck(t, src)
		rep := Run(context.Background(), "issue27_nonlin.ire", cp, Options{Solver: z3})
		if rep.Verdict != "UNVERIFIED" {
			t.Fatalf("expected UNVERIFIED verdict for non-linear BigRat, got %s (findings=%+v)", rep.Verdict, rep.Findings)
		}
		f, ok := findCode(rep.Findings, "SMT_UNVERIFIED")
		if !ok || !strings.Contains(strings.ToLower(f.Message), "non-linear") {
			t.Fatalf("expected SMT_UNVERIFIED mentioning non-linear, got %+v", rep.Findings)
		}
	})
}
