package smt

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSolverPoolReusesSessionsWithResetWithoutEcho(t *testing.T) {
	logPath := filepath.Join(t.TempDir(), "events.log")
	fakeZ3 := installLinkedMockSolver(t, "", "reset-counting-z3", "z3", map[string]string{"log": logPath})

	const numUnits = 12
	units := make([]*FuncUnit, numUnits)
	for i := 0; i < numUnits; i++ {
		units[i] = &FuncUnit{
			Name:      fmt.Sprintf("f_%d", i),
			Supported: true,
			Decls:     []string{"(declare-const x (_ BitVec 64))"},
			VCs: []VC{{
				ID:      fmt.Sprintf("vc_%d", i),
				Kind:    "overflow",
				Op:      "+",
				Formula: "(= x x)",
			}},
		}
	}

	pool := NewSolverPool(fakeZ3, 2)
	ctx := WithSolverPool(context.Background(), pool)
	results := CheckUnits(ctx, fakeZ3, units)
	pool.Close()

	if len(results) != numUnits {
		t.Fatalf("got %d results, want %d", len(results), numUnits)
	}
	for i, fr := range results {
		if fr.Name != units[i].Name || fr.Status != "PROVED" {
			t.Fatalf("unit %d: got %+v, want PROVED", i, fr)
		}
	}

	raw, err := os.ReadFile(logPath)
	if err != nil {
		t.Fatalf("read log: %v", err)
	}
	lines := strings.Fields(string(raw))
	spawns, resets, echoes := 0, 0, 0
	for _, ln := range lines {
		switch ln {
		case "SPAWN":
			spawns++
		case "RESET":
			resets++
		case "FORBIDDEN_ECHO":
			echoes++
		}
	}
	if echoes != 0 {
		t.Fatalf("SolverPool emitted forbidden (echo ...) command (%d times)", echoes)
	}
	if resets == 0 {
		t.Fatalf("expected (reset) reuse across %d units, got 0 resets (spawns=%d)", numUnits, spawns)
	}
	if spawns >= numUnits {
		t.Fatalf("expected fewer spawns than %d units via pooling, got spawns=%d resets=%d", numUnits, spawns, resets)
	}
}
