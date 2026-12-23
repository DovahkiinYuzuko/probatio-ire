package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue25BigRatQuoEndToEndAndVerify(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	src := `
import "std/math/big"

fn fmtRes(r: Result<BigRat, Error>) -> string {
	return match r {
		Ok(v) => "ok:" + v.ratString(),
		Err(e) => "err:" + toString(e),
	}
}

fn runCases() -> string {
	let a = bigNewRat(2, 3)
	let b = bigNewRat(4, 9)
	let pos = fmtRes(a.quo(b))
	let neg = fmtRes(bigNewRat(-3, 4).quo(bigNewRat(1, 2)))
	let zeroNum = fmtRes(bigNewRat(0, 1).quo(bigNewRat(5, 7)))
	let divZero = fmtRes(bigNewRat(5, 2).quo(bigNewRat(0, 1)))
	let divSubZero = fmtRes(bigNewRat(5, 2).quo(a.sub(a)))
	let kept = a.ratString() + "," + b.ratString()
	return pos + "|" + neg + "|" + zeroNum + "|" + divZero + "|" + divSubZero + "|kept=" + kept
}

entry flow main() -> Result<Unit, Error> {
	print(runCases())
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	modDir, manifestPath := emitExample(t, compiler, srcDir)

	// Independent verifier must PASS on generated sealed.go containing Probatio_BigRat.Quo.
	code, rep := runVerifyJSON(t, modDir, manifestPath)
	if code != exitPass || rep.Verdict != "PASS" {
		t.Fatalf("expected PASS from probatio-verify, got exit=%d verdict=%s findings=%+v", code, rep.Verdict, rep.Findings)
	}

	// Build and execute generated binary.
	binPath := filepath.Join(t.TempDir(), exeName("bigrat_quo_app"))
	bcmd := exec.Command("go", "build", "-o", binPath, ".")
	bcmd.Dir = modDir
	if out, err := bcmd.CombinedOutput(); err != nil {
		t.Fatalf("go build generated module failed: %v\n%s", err, out)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("run generated binary failed: %v\n%s", err, out)
	}
	got := strings.TrimSpace(string(out))
	want := "ok:3/2|ok:-3/2|ok:0|err:division by zero|err:division by zero|kept=2/3,4/9"
	if got != want {
		t.Fatalf("runtime output mismatch:\ngot:  %s\nwant: %s", got, want)
	}

	// Verify nil-backed zero-value Probatio_BigRat{} divisor/dividend directly in generated sealed package
	// (Go's math/big.NewRat(1, 0) panics inside stdlib before Quo is reached).
	sealedTest := `package sealed

import (
	"math/big"
	"testing"
)

func TestBigRatQuoNilZeroValue(t *testing.T) {
	fiveHalves := Wrap_BigRat(big.NewRat(5, 2))
	resErr := fiveHalves.Quo(Probatio_BigRat{})
	if resErr.IsOk || resErr.Err != "division by zero" {
		t.Fatalf("expected Err(\"division by zero\") for nil divisor, got %+v", resErr)
	}
	resZero := (Probatio_BigRat{}).Quo(Wrap_BigRat(big.NewRat(2, 1)))
	if !resZero.IsOk || resZero.Val.RatString() != "0" {
		t.Fatalf("expected Ok(0) for nil dividend / non-zero divisor, got %+v", resZero)
	}
}
`
	if err := os.WriteFile(filepath.Join(modDir, "internal", "sealed", "quo_nil_test.go"), []byte(sealedTest), 0o644); err != nil {
		t.Fatal(err)
	}
	tcmd := exec.Command("go", "test", "-count=1", "./internal/sealed")
	tcmd.Dir = modDir
	if tout, err := tcmd.CombinedOutput(); err != nil {
		t.Fatalf("go test ./internal/sealed failed: %v\n%s", err, tout)
	}
}
