package checker

import (
	"math/big"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/parser"
)

func TestAddDiffWithClosureTwoSidedBridge(t *testing.T) {
	env := newIVEnv()
	env.addDiffWithClosure(1, 2, big.NewInt(1)) // a - b <= 1
	env.addDiffWithClosure(3, 4, big.NewInt(1)) // c - d <= 1
	env.addDiffWithClosure(2, 3, big.NewInt(1)) // b - c <= 1 (bridge)

	if env.unreachable {
		t.Fatal("expected environment to remain reachable")
	}
	checks := []struct {
		x, y int
		want int64
	}{
		{1, 2, 1},
		{2, 3, 1},
		{3, 4, 1},
		{1, 3, 2}, // left-extended
		{2, 4, 2}, // right-extended
		{1, 4, 3}, // 2-sided bridge
	}
	for _, tc := range checks {
		got, ok := env.diffs[diffKey{x: tc.x, y: tc.y}]
		if !ok {
			t.Fatalf("missing derived diff (%d, %d); diffs=%v", tc.x, tc.y, env.diffs)
		}
		if got.Cmp(big.NewInt(tc.want)) != 0 {
			t.Fatalf("diff (%d, %d): got %s, want %d", tc.x, tc.y, got.String(), tc.want)
		}
	}

	// End-to-end check: bridging a <= b and c <= d with b <= c proves d - a safe when a >= 0.
	src := `fn f(a: int, b: int, c: int, d: int) -> int {
  if a <= b && c <= d && b <= c && a >= 0 {
    return d - a
  }
  return 0
}`
	f, pdiags := parser.ParseSource("bridge.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse error: %v", pdiags)
	}
	cp, cdiags := Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check error: %v", cdiags)
	}
	found := false
	for _, rec := range cp.CheckedOps {
		if rec.Op == "-" {
			found = true
			if rec.Status != "PROVED" {
				t.Fatalf("expected d - a to be PROVED via 2-sided bridge, got %s", rec.Status)
			}
		}
	}
	if !found {
		t.Fatal("expected subtraction record in CheckedOps")
	}
}

func TestAddDiffWithClosureTightnessAndNegativeCycles(t *testing.T) {
	t.Run("non_negative_self_loop_and_looser_edge_ignored", func(t *testing.T) {
		env := newIVEnv()
		env.addDiffWithClosure(1, 2, big.NewInt(2))
		env.addDiffWithClosure(1, 2, big.NewInt(5))
		env.addDiffWithClosure(1, 2, big.NewInt(2))
		env.addDiffWithClosure(1, 1, big.NewInt(0))
		env.addDiffWithClosure(1, 1, big.NewInt(7))
		if env.unreachable {
			t.Fatal("unexpected unreachable flag")
		}
		if got := env.diffs[diffKey{x: 1, y: 2}]; got == nil || got.Int64() != 2 {
			t.Fatalf("expected (1,2) <= 2, got %v", got)
		}
		if _, hasSelf := env.diffs[diffKey{x: 1, y: 1}]; hasSelf {
			t.Fatal("did not expect self-loop edge (1,1) to be stored")
		}
	})

	t.Run("negative_self_loop_marks_unreachable", func(t *testing.T) {
		env := newIVEnv()
		env.addDiffWithClosure(1, 1, big.NewInt(-1))
		if !env.unreachable {
			t.Fatal("expected negative self-loop to mark unreachable")
		}
	})

	t.Run("three_node_negative_cycle", func(t *testing.T) {
		env := newIVEnv()
		env.addDiffWithClosure(1, 2, big.NewInt(1))
		env.addDiffWithClosure(2, 3, big.NewInt(1))
		env.addDiffWithClosure(3, 1, big.NewInt(-3))
		if !env.unreachable {
			t.Fatal("expected 3-node negative cycle to mark unreachable")
		}
	})

	t.Run("four_node_bridged_negative_cycle", func(t *testing.T) {
		env := newIVEnv()
		env.addDiffWithClosure(1, 2, big.NewInt(1))
		env.addDiffWithClosure(3, 4, big.NewInt(1))
		env.addDiffWithClosure(4, 1, big.NewInt(-4))
		env.addDiffWithClosure(2, 3, big.NewInt(1))
		if !env.unreachable {
			t.Fatal("expected 4-node bridged negative cycle to mark unreachable")
		}
	})
}

func TestAddDiffWithClosureUpdatesExistingAtCapacity(t *testing.T) {
	env := newIVEnv()
	// 12-variable chain has 12*11/2 = 66 ordered pairs, saturating maxDiffClosureEntries (64).
	for i := 0; i < 11; i++ {
		env.addDiffWithClosure(i, i+1, big.NewInt(10))
	}
	if env.unreachable {
		t.Fatal("expected consistent chain to be reachable")
	}
	if len(env.diffs) < maxDiffClosureEntries {
		t.Fatalf("expected at least %d diff entries to exercise cap, got %d", maxDiffClosureEntries, len(env.diffs))
	}
	if got := env.diffs[diffKey{x: 0, y: 3}]; got == nil || got.Int64() != 30 {
		t.Fatalf("expected initial (0,3) <= 30, got %v", got)
	}
	beforeLen := len(env.diffs)

	// Tightening an existing edge at capacity must propagate via 2-sided bridge into existing keys
	// without growing the map.
	env.addDiffWithClosure(1, 2, big.NewInt(1))
	if len(env.diffs) != beforeLen {
		t.Fatalf("expected map size to stay %d when tightening existing keys, got %d", beforeLen, len(env.diffs))
	}
	if got := env.diffs[diffKey{x: 0, y: 3}]; got == nil || got.Int64() != 21 {
		t.Fatalf("expected tightened (0,3) <= 21 at capacity, got %v", got)
	}
}

func TestAddDiffWithClosureDeterminismUnderCap(t *testing.T) {
	build := func() *ivEnv {
		env := newIVEnv()
		// Interleave disconnected fragments across 15 variables, then bridge and tighten them.
		for i := 0; i < 14; i += 2 {
			env.addDiffWithClosure(i, i+1, big.NewInt(int64(i+2)))
		}
		for i := 1; i < 14; i += 2 {
			env.addDiffWithClosure(i, i+1, big.NewInt(int64(20-i)))
		}
		for i := 0; i < 12; i++ {
			env.addDiffWithClosure(i, i+3, big.NewInt(int64(5+i)))
		}
		return env
	}

	baseline := build()
	if baseline.unreachable {
		t.Fatal("expected baseline environment to be reachable")
	}
	if len(baseline.diffs) < maxDiffClosureEntries {
		t.Fatalf("expected cap saturation (>= %d entries), got %d", maxDiffClosureEntries, len(baseline.diffs))
	}
	for run := 1; run < 30; run++ {
		got := build()
		if !baseline.equal(got) {
			t.Fatalf("run %d diverged from baseline:\nwant len=%d %v\ngot  len=%d %v", run, len(baseline.diffs), baseline.diffs, len(got.diffs), got.diffs)
		}
	}
}
