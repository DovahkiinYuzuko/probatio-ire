package checker_test

import (
	"testing"
)

func TestBigRatQuoTypeChecking(t *testing.T) {
	t.Parallel()

	header := `
opaque type BigInt = *"math/big".Int
opaque type BigRat = *"math/big".Rat
extern pure fn math/big.NewInt(x: int64) -> BigInt as bigNewInt
extern pure fn math/big.NewRat(a: int64, b: int64) -> BigRat as bigNewRat
`

	// Valid BigRat.quo returns Result<BigRat, Error>.
	validSrc := header + `
fn divRat(a: BigRat, b: BigRat) -> Result<BigRat, Error> {
  return a.quo(b)
}

fn divRatMatch(a: BigRat, b: BigRat) -> string {
  return match a.quo(b) {
    Ok(v) => v.ratString(),
    Err(e) => "err:" + toString(e),
  }
}
`
	if _, codes, msg := checkProgramSrc(t, validSrc); len(codes) > 0 {
		t.Fatalf("expected valid BigRat.quo to pass type checking, got codes=%v msg=%s", codes, msg)
	}

	// BigInt.quo must remain rejected with E_UNKNOWN_METHOD.
	bigIntSrc := header + `
fn badInt(a: BigInt, b: BigInt) -> Result<BigInt, Error> {
  return a.quo(b)
}
`
	if _, codes, msg := checkProgramSrc(t, bigIntSrc); !oracleHasCode(codes, "E_UNKNOWN_METHOD") {
		t.Fatalf("expected E_UNKNOWN_METHOD for BigInt.quo, got codes=%v msg=%s", codes, msg)
	}

	// Wrong arity (0 args and 2 args) must be rejected with E_ARITY.
	for _, tc := range []struct {
		name string
		expr string
	}{
		{name: "zero_args", expr: "a.quo()"},
		{name: "two_args", expr: "a.quo(b, b)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := header + `
fn badArity(a: BigRat, b: BigRat) -> Result<BigRat, Error> {
  return ` + tc.expr + `
}
`
			if _, codes, msg := checkProgramSrc(t, src); !oracleHasCode(codes, "E_ARITY") {
				t.Fatalf("expected E_ARITY for %s, got codes=%v msg=%s", tc.expr, codes, msg)
			}
		})
	}

	// Wrong argument type must be rejected with E_TYPE_MISMATCH.
	wrongArgSrc := header + `
fn badArg(a: BigRat) -> Result<BigRat, Error> {
  return a.quo(2)
}
`
	if _, codes, msg := checkProgramSrc(t, wrongArgSrc); !oracleHasCode(codes, "E_TYPE_MISMATCH") {
		t.Fatalf("expected E_TYPE_MISMATCH for BigRat.quo(2), got codes=%v msg=%s", codes, msg)
	}

	// Unhandled Result passed to print must be rejected with E_UNHANDLED_RESULT.
	unhandledSrc := header + `
flow badUnhandled(a: BigRat, b: BigRat) -> Result<Unit, Error> {
  print(a.quo(b))
  return Ok(unit())
}
`
	if _, codes, msg := checkProgramSrc(t, unhandledSrc); !oracleHasCode(codes, "E_UNHANDLED_RESULT") {
		t.Fatalf("expected E_UNHANDLED_RESULT for print(a.quo(b)), got codes=%v msg=%s", codes, msg)
	}
}
