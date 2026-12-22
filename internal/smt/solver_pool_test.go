package smt

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// buildResetCountingZ3 builds a tiny fake z3 binary that records every spawn
// and every `(reset)` command, fails loudly if it ever sees `(echo ...)`, and
// answers `unsat` to every `(check-sat)`.
func buildResetCountingZ3(t *testing.T, logPath string) string {
	t.Helper()
	dir := t.TempDir()
	src := fmt.Sprintf(`package main

import (
	"bufio"
	"os"
	"strings"
)

func appendLog(line string) {
	f, err := os.OpenFile(%q, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o600)
	if err != nil {
		return
	}
	_, _ = f.WriteString(line + "\n")
	_ = f.Close()
}

func main() {
	for _, a := range os.Args[1:] {
		if a == "--version" || a == "-version" {
			_, _ = os.Stdout.WriteString("Z3 version 4.13.0 - fake\n")
			return
		}
	}
	appendLog("SPAWN")
	sc := bufio.NewScanner(os.Stdin)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		switch {
		case line == "(reset)":
			appendLog("RESET")
		case strings.HasPrefix(line, "(echo"):
			appendLog("FORBIDDEN_ECHO")
			_, _ = os.Stdout.WriteString("(error \"echo forbidden\")\n")
		case line == "(check-sat)":
			_, _ = os.Stdout.WriteString("unsat\n")
		case line == "(exit)":
			return
		}
	}
}
`, logPath)
	srcPath := filepath.Join(dir, "main.go")
	if err := os.WriteFile(srcPath, []byte(src), 0o600); err != nil {
		t.Fatalf("write fake z3: %v", err)
	}
	binName := "z3"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(dir, binName)
	cmd := exec.Command("go", "build", "-o", binPath, srcPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build fake z3: %v\n%s", err, out)
	}
	return binPath
}

func TestSolverPoolReusesSessionsWithResetWithoutEcho(t *testing.T) {
	logPath := filepath.Join(t.TempDir(), "events.log")
	fakeZ3 := buildResetCountingZ3(t, logPath)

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
