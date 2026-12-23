package driver_test

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/driver"
)

func normalizeNewlines(s string) string {
	return strings.ReplaceAll(s, "\r\n", "\n")
}

func assertEvalMatchesGo(t *testing.T, label, workDir, target string, userArgs []string, expectCode int) {
	t.Helper()
	t.Chdir(workDir)

	tmp := t.TempDir()
	goPlan := filepath.Join(tmp, "go_plan.json")
	evalPlan := filepath.Join(tmp, "eval_plan.json")
	goTrace := filepath.Join(tmp, "go_trace.json")
	evalTrace := filepath.Join(tmp, "eval_trace.json")

	var goOut, goErr bytes.Buffer
	goCode, goDiags := driver.RunWithOptions(target, driver.RunOptions{
		DryRun:    true,
		PlanOut:   goPlan,
		TraceLock: goTrace,
		UserArgs:  userArgs,
		Backend:   driver.BackendGo,
	}, &goOut, &goErr)
	if len(goDiags) > 0 {
		t.Fatalf("%s [go]: unexpected diagnostics: %v", label, goDiags)
	}

	var evalOut, evalErr bytes.Buffer
	evalCode, evalDiags := driver.RunWithOptions(target, driver.RunOptions{
		DryRun:    true,
		PlanOut:   evalPlan,
		TraceLock: evalTrace,
		UserArgs:  userArgs,
		Backend:   driver.BackendEval,
	}, &evalOut, &evalErr)
	if len(evalDiags) > 0 {
		t.Fatalf("%s [eval]: unexpected diagnostics: %v", label, evalDiags)
	}

	if goCode != expectCode || evalCode != expectCode {
		t.Fatalf("%s: exit code mismatch: go=%d eval=%d want=%d\ngo stderr:   %q\neval stderr: %q",
			label, goCode, evalCode, expectCode, goErr.String(), evalErr.String())
	}
	if normalizeNewlines(goOut.String()) != normalizeNewlines(evalOut.String()) {
		t.Fatalf("%s: stdout mismatch:\n--- go ---\n%s\n--- eval ---\n%s",
			label, goOut.String(), evalOut.String())
	}
	if normalizeNewlines(goErr.String()) != normalizeNewlines(evalErr.String()) {
		t.Fatalf("%s: stderr mismatch:\n--- go ---\n%s\n--- eval ---\n%s",
			label, goErr.String(), evalErr.String())
	}

	if expectCode == 0 {
		goPlanBytes, err := os.ReadFile(goPlan)
		if err != nil {
			t.Fatalf("%s: read go plan: %v", label, err)
		}
		evalPlanBytes, err := os.ReadFile(evalPlan)
		if err != nil {
			t.Fatalf("%s: read eval plan: %v", label, err)
		}
		if normalizeNewlines(string(goPlanBytes)) != normalizeNewlines(string(evalPlanBytes)) {
			t.Fatalf("%s: plan JSON mismatch:\n--- go ---\n%s\n--- eval ---\n%s",
				label, string(goPlanBytes), string(evalPlanBytes))
		}

		goTraceBytes, err := os.ReadFile(goTrace)
		if err != nil {
			t.Fatalf("%s: read go trace: %v", label, err)
		}
		evalTraceBytes, err := os.ReadFile(evalTrace)
		if err != nil {
			t.Fatalf("%s: read eval trace: %v", label, err)
		}
		if normalizeNewlines(string(goTraceBytes)) != normalizeNewlines(string(evalTraceBytes)) {
			t.Fatalf("%s: trace JSON mismatch:\n--- go ---\n%s\n--- eval ---\n%s",
				label, string(goTraceBytes), string(evalTraceBytes))
		}
	}
}

func TestEvalParityAllExamples(t *testing.T) {
	root := repoRoot(t)

	cases := []struct {
		name       string
		dir        string
		target     string
		args       []string
		expectCode int
	}{
		{
			name:       "theme_app_default",
			dir:        filepath.Join(root, "examples", "theme_app"),
			target:     ".",
			args:       nil,
			expectCode: 0,
		},
		{
			name:       "theme_app_with_args",
			dir:        filepath.Join(root, "examples", "theme_app"),
			target:     ".",
			args:       []string{"system", "#112233", "ui.accent"},
			expectCode: 0,
		},
		{
			name:       "theme_app_invalid_theme",
			dir:        filepath.Join(root, "examples", "theme_app"),
			target:     ".",
			args:       []string{"neon-pink"},
			expectCode: 1,
		},
		{
			name:       "formal_stdlib",
			dir:        filepath.Join(root, "examples", "formal_stdlib"),
			target:     "main.ire",
			args:       nil,
			expectCode: 0,
		},
		{
			name:       "release_gate_status",
			dir:        filepath.Join(root, "examples", "release_gate"),
			target:     ".",
			args:       []string{"status"},
			expectCode: 0,
		},
		{
			name:       "release_gate_release",
			dir:        filepath.Join(root, "examples", "release_gate"),
			target:     ".",
			args:       []string{"release", "1.5.0", "alice", "REL-9999"},
			expectCode: 0,
		},
		{
			name:       "release_gate_missing_arg",
			dir:        filepath.Join(root, "examples", "release_gate"),
			target:     ".",
			args:       []string{"release"},
			expectCode: 1,
		},
		{
			name:       "dogfood_baseline_with_ticket",
			dir:        filepath.Join(root, "examples", "dogfood_baseline"),
			target:     ".",
			args:       []string{"1.1.0", "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef", "yuzuko", "APR-101"},
			expectCode: 0,
		},
		{
			name:       "dogfood_baseline_no_ticket",
			dir:        filepath.Join(root, "examples", "dogfood_baseline"),
			target:     ".",
			args:       []string{"1.1.0", "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef", "yuzuko"},
			expectCode: 0,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			assertEvalMatchesGo(t, tc.name, tc.dir, tc.target, tc.args, tc.expectCode)
		})
	}
}

func TestEvalParityComplexCoreIRAndErrors(t *testing.T) {
	t.Run("deferred_tag_match_try_emit_invalidation", func(t *testing.T) {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "cfg.json"), []byte(`{"a":"one","b":"two"}`), 0o644); err != nil {
			t.Fatal(err)
		}
		src := `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Bare
tag Tok(id: string)

flow prodBare() -> Result<Unit, Error>
  read Cfg.b
  produces Bare
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useBare() requires Bare {
  print("bare")
}

flow prodA(id: string) -> Result<Unit, Error>
  read Cfg.a
  produces Tok(id)
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow prodB(id: string) -> Result<Unit, Error>
  read Cfg.b
  produces Tok(id)
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useTok(id: string) requires Tok(id) {
  print("tok:" + id)
}

entry flow main() -> Result<Unit, Error>
  read Cfg.a, Cfg.b
  write Cfg.a
{
  let rBare = prodBare()
  let rKeep = prodB("keep")
  prodA("drop")?
  emit Cfg.a.set("next")
  match rBare {
    Ok(_) => { useBare() }
    Err(e) => { return Err(e) }
  }
  rKeep?
  useTok("keep")
  return Ok(Unit)
}
`
		irePath := filepath.Join(dir, "main.ire")
		if err := os.WriteFile(irePath, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		assertEvalMatchesGo(t, "deferred_tag", dir, irePath, nil, 0)
	})

	t.Run("trapping_overflow_parity", func(t *testing.T) {
		dir := t.TempDir()
		src := `
fn addUnsafe(a: int, b: int) -> int {
  return a + b
}
entry flow main() -> Unit {
  let _ = addUnsafe(9223372036854775807, 1)
}
`
		irePath := filepath.Join(dir, "overflow.ire")
		if err := os.WriteFile(irePath, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		assertEvalMatchesGo(t, "trapping_overflow", dir, irePath, nil, 1)
	})
}

func TestBackendModeFallbackAndGuards(t *testing.T) {
	dir := t.TempDir()
	src := `
extern pure fn encoding/hex.EncodeToString(b: bytes) -> string as hexEnc

entry flow main() -> Unit {
  print(hexEnc(bytesFromString("ab")))
}
`
	irePath := filepath.Join(dir, "custom_ext.ire")
	if err := os.WriteFile(irePath, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	t.Run("auto_falls_back_to_go_on_unsupported_extern", func(t *testing.T) {
		var out, errBuf bytes.Buffer
		code, ds := driver.RunWithOptions(irePath, driver.RunOptions{
			DryRun:  true,
			Backend: driver.BackendAuto,
		}, &out, &errBuf)
		if len(ds) > 0 || code != 0 {
			t.Fatalf("auto fallback failed: code=%d ds=%v stderr=%s", code, ds, errBuf.String())
		}
		if !strings.HasPrefix(strings.TrimSpace(out.String()), "6162\n") {
			t.Fatalf("unexpected stdout: %q", out.String())
		}
	})

	t.Run("eval_strict_rejects_unsupported_extern", func(t *testing.T) {
		var out, errBuf bytes.Buffer
		code, ds := driver.RunWithOptions(irePath, driver.RunOptions{
			DryRun:  true,
			Backend: driver.BackendEval,
		}, &out, &errBuf)
		if code == 0 || len(ds) == 0 || ds[0].Code != "E_EVAL_UNSUPPORTED_EXTERN" {
			t.Fatalf("expected E_EVAL_UNSUPPORTED_EXTERN, got code=%d ds=%v", code, ds)
		}
	})

	t.Run("eval_rejects_non_dry_run_mutation", func(t *testing.T) {
		var out, errBuf bytes.Buffer
		code, ds := driver.RunWithOptions(irePath, driver.RunOptions{
			DryRun:  false,
			Backend: driver.BackendEval,
		}, &out, &errBuf)
		if code == 0 || len(ds) == 0 || ds[0].Code != "E_EVAL_DRY_RUN_ONLY" {
			t.Fatalf("expected E_EVAL_DRY_RUN_ONLY, got code=%d ds=%v", code, ds)
		}
	})
}
