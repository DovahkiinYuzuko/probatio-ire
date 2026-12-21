package puritycore

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue10LoopFixpointNonConvergenceDegradesToInconclusive(t *testing.T) {
	root := t.TempDir()
	// Each iteration shifts parameter origin by one variable (a0 -> a1 -> ... -> a9).
	// Within an 8-iteration cap, origin does not converge before exit; analyzer must degrade
	// to Inconclusive rather than falsely reporting PureTotal.
	writeRegFile(t, filepath.Join(root, "loopdeep", "loopdeep.go"), `package loopdeep

func DeepForChain(p []int, n int) int {
	var a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 []int
	a0 = p
	for i := 0; i < n; i++ {
		if len(a9) > 0 {
			a9[0] = 1
		}
		a9 = a8
		a8 = a7
		a7 = a6
		a6 = a5
		a5 = a4
		a4 = a3
		a3 = a2
		a2 = a1
		a1 = a0
	}
	return n
}

func DeepRangeChain(p []int, xs []int) int {
	var a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 []int
	a0 = p
	for range xs {
		if len(a9) > 0 {
			a9[0] = 1
		}
		a9 = a8
		a8 = a7
		a7 = a6
		a6 = a5
		a5 = a4
		a4 = a3
		a3 = a2
		a2 = a1
		a1 = a0
	}
	return len(xs)
}

func ShortPureFor(xs []int) int {
	sum := 0
	for i := 0; i < len(xs); i++ {
		sum += xs[i]
	}
	return sum
}
`)

	lf, err := Scan([]string{"loopdeep"}, Options{
		SrcDir:    root,
		GoVersion: "go1.27.5",
		GOOS:      "linux",
		GOARCH:    "amd64",
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	rep := lf.Packages["loopdeep"]
	if rep == nil {
		t.Fatalf("missing package report for loopdeep")
	}

	for _, fn := range []string{"DeepForChain", "DeepRangeChain"} {
		sym, ok := rep.Symbols[fn]
		if !ok {
			t.Fatalf("missing symbol %s", fn)
		}
		if sym.Status == PureTotal || sym.Status == PurePartial || sym.Status == PureIsolatedMut {
			t.Fatalf("%s must not be classified as pure when loop fixpoint did not converge; got status=%s reason=%q", fn, sym.Status, sym.Reason)
		}
		if sym.Status != Inconclusive {
			t.Fatalf("%s: expected Inconclusive, got %s (reason=%q)", fn, sym.Status, sym.Reason)
		}
		if !strings.Contains(sym.Reason, "did not converge") {
			t.Errorf("%s: expected non-convergence reason, got %q", fn, sym.Reason)
		}
	}

	shortSym := rep.Symbols["ShortPureFor"]
	if shortSym.Status != PureTotal && shortSym.Status != PurePartial {
		t.Fatalf("ShortPureFor should remain pure, got status=%s reason=%q", shortSym.Status, shortSym.Reason)
	}
}
