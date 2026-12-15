package main_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func buildCLI(t *testing.T) string {
	t.Helper()
	name := "probatio-ire"
	if runtime.GOOS == "windows" {
		name += ".exe"
	}
	bin := filepath.Join(t.TempDir(), name)
	cmd := exec.Command("go", "build", "-o", bin, ".")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("failed to build probatio-ire CLI: %v\n%s", err, out)
	}
	return bin
}

func TestCLISubcommands(t *testing.T) {
	bin := buildCLI(t)
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	root := filepath.Clean(filepath.Join(wd, "..", ".."))
	themeDir := filepath.Join(root, "examples", "theme_app")
	badDir := filepath.Join(root, "examples", "bad_cases")

	t.Run("help_and_unknown", func(t *testing.T) {
		out, err := exec.Command(bin, "help").CombinedOutput()
		if err != nil || !strings.Contains(string(out), "Usage:") {
			t.Fatalf("help failed: err=%v out=%s", err, out)
		}
		cmd := exec.Command(bin, "no-such-cmd")
		out, err = cmd.CombinedOutput()
		if err == nil || cmd.ProcessState.ExitCode() != 2 {
			t.Fatalf("expected exit 2 for unknown command, got err=%v out=%s", err, out)
		}
	})

	t.Run("check_ok_and_bad_json", func(t *testing.T) {
		out, err := exec.Command(bin, "check", themeDir).CombinedOutput()
		if err != nil || strings.TrimSpace(string(out)) != "ok" {
			t.Fatalf("check theme_app failed: err=%v out=%s", err, out)
		}
		cmd := exec.Command(bin, "check", "--json", badDir)
		out, err = cmd.CombinedOutput()
		if err == nil || cmd.ProcessState.ExitCode() != 1 || !strings.Contains(string(out), `"E_FLOW_ORDER"`) {
			t.Fatalf("expected bad_cases exit 1 JSON diagnostics, err=%v out=%s", err, out)
		}
	})

	t.Run("emit_manifest_validate_diff_run_plan_trace", func(t *testing.T) {
		work := t.TempDir()
		rawCfg, err := os.ReadFile(filepath.Join(themeDir, "config.json"))
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(work, "config.json"), rawCfg, 0644); err != nil {
			t.Fatal(err)
		}

		// emit-go
		emitted := filepath.Join(work, "out.go")
		if out, err := exec.Command(bin, "emit-go", "-o", emitted, themeDir).CombinedOutput(); err != nil {
			t.Fatalf("emit-go failed: %v\n%s", err, out)
		}

		// manifest text / json / mermaid
		outText, err := exec.Command(bin, "manifest", "--format", "text", themeDir).CombinedOutput()
		if err != nil || !strings.Contains(string(outText), "Schemas:") {
			t.Fatalf("manifest text failed: %v\n%s", err, outText)
		}
		outJSON, err := exec.Command(bin, "manifest", "--format", "json", themeDir).CombinedOutput()
		if err != nil {
			t.Fatalf("manifest json failed: %v\n%s", err, outJSON)
		}
		oldManifest := filepath.Join(work, "old.json")
		if err := os.WriteFile(oldManifest, outJSON, 0644); err != nil {
			t.Fatal(err)
		}
		outMmd, err := exec.Command(bin, "manifest", "--format", "mermaid", themeDir).CombinedOutput()
		if err != nil || !strings.Contains(string(outMmd), "flowchart LR") {
			t.Fatalf("manifest mermaid failed: %v\n%s", err, outMmd)
		}

		// diff against self
		outDiff, err := exec.Command(bin, "diff", "--fail-on-expand", oldManifest, themeDir).CombinedOutput()
		if err != nil || !strings.Contains(string(outDiff), "no contract changes") {
			t.Fatalf("diff self failed: %v\n%s", err, outDiff)
		}

		// validate
		cmdVal := exec.Command(bin, "validate", themeDir)
		cmdVal.Dir = work
		if out, err := cmdVal.CombinedOutput(); err != nil || strings.TrimSpace(string(out)) != "ok" {
			t.Fatalf("validate failed: %v\n%s", err, out)
		}

		// plan
		cmdPlan := exec.Command(bin, "plan", themeDir, "--", "dark", "#ff66a3")
		cmdPlan.Dir = work
		if out, err := cmdPlan.CombinedOutput(); err != nil || !strings.Contains(string(out), `"dry_run": true`) {
			t.Fatalf("plan failed: %v\n%s", err, out)
		}

		// run + trace-check
		traceFile := filepath.Join(work, "trace.json")
		cmdRun := exec.Command(bin, "run", "--trace-lock", traceFile, themeDir, "--", "dark", "#ff66a3")
		cmdRun.Dir = work
		if out, err := cmdRun.CombinedOutput(); err != nil {
			t.Fatalf("run failed: %v\n%s", err, out)
		}
		if out, err := exec.Command(bin, "trace-check", traceFile, themeDir).CombinedOutput(); err != nil || !strings.Contains(string(out), "trace matches") {
			t.Fatalf("trace-check failed: %v\n%s", err, out)
		}
	})
}
