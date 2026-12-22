package driver_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
)

func TestDogfoodBaselineEndToEnd(t *testing.T) {
	t.Parallel()
	root := filepath.Clean(filepath.Join("..", ".."))
	exampleDir := filepath.Join(root, "examples", "dogfood_baseline")
	tmp := t.TempDir()

	// Build gate binary, probatio-apply, and probatio-verify.
	gateBin := filepath.Join(tmp, exeName("dogfood_baseline"))
	if ds := driver.Build(exampleDir, gateBin); len(ds) > 0 {
		t.Fatalf("build dogfood_baseline: %v", ds)
	}
	applyBin := filepath.Join(tmp, exeName("probatio-apply"))
	verifyBin := filepath.Join(tmp, exeName("probatio-verify"))
	for _, pair := range [][2]string{{applyBin, "./cmd/probatio-apply"}, {verifyBin, "./cmd/probatio-verify"}} {
		cmd := exec.Command("go", "build", "-o", pair[0], pair[1])
		cmd.Dir = root
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("build %s: %v\n%s", pair[1], err, out)
		}
	}

	// Verify emitted isolated module passes probatio-verify with exit 0.
	modDir := filepath.Join(tmp, "emitted")
	cp, ds := driver.Check(exampleDir)
	if len(ds) > 0 {
		t.Fatalf("check dogfood_baseline: %v", ds)
	}
	if ds := driver.EmitGoDir(exampleDir, modDir); len(ds) > 0 {
		t.Fatalf("EmitGoDir: %v", ds)
	}
	m := manifest.Build(cp)
	mBytes, err := json.Marshal(m)
	if err != nil {
		t.Fatalf("FormatJSON: %v", err)
	}
	mPath := filepath.Join(tmp, "manifest.json")
	if err := os.WriteFile(mPath, mBytes, 0644); err != nil {
		t.Fatal(err)
	}
	vcmd := exec.Command(verifyBin, "--json", modDir, mPath)
	if out, err := vcmd.CombinedOutput(); err != nil {
		t.Fatalf("probatio-verify failed: %v\n%s", err, out)
	}

	newHash := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
	setupWork := func(t *testing.T) string {
		t.Helper()
		wd := t.TempDir()
		for _, fn := range []string{"baseline_policy.json", "test_report.json", "diff_report.json"} {
			copyFile(t, filepath.Join(exampleDir, fn), filepath.Join(wd, fn))
		}
		return wd
	}

	t.Run("plan_apply_and_trace_check_succeed", func(t *testing.T) {
		wd := setupWork(t)
		planPath := filepath.Join(wd, "plan.json")
		tracePath := filepath.Join(wd, "trace.json")
		cmd := exec.Command(gateBin, "--plan-out", planPath, "--trace-lock", tracePath, "1.1.0", newHash, "yuzuko")
		cmd.Dir = wd
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("gate dry-run failed: %v\n%s", err, out)
		}
		// Trace v2 verification against manifest.
		tRep, err := manifest.CheckTrace(cp, tracePath)
		if err != nil || !tRep.OK {
			t.Fatalf("CheckTrace failed: err=%v report=%+v", err, tRep)
		}
		// Apply plan with standalone probatio-apply under strict generated Policy v2.
		polBytes, err := manifest.FormatPolicyJSON(manifest.BuildPolicyWithProgram(manifest.Build(cp), cp))
		if err != nil {
			t.Fatalf("build policy: %v", err)
		}
		polPath := filepath.Join(wd, "policy.json")
		if err := os.WriteFile(polPath, polBytes, 0644); err != nil {
			t.Fatalf("write policy: %v", err)
		}
		acmd := exec.Command(applyBin, "--dir", wd, "--policy", polPath, "--json", planPath)
		if out, err := acmd.CombinedOutput(); err != nil {
			t.Fatalf("probatio-apply failed: %v\n%s", err, out)
		}
		updatedRaw, err := os.ReadFile(filepath.Join(wd, "baseline_policy.json"))
		if err != nil {
			t.Fatal(err)
		}
		var updated map[string]any
		if err := json.Unmarshal(updatedRaw, &updated); err != nil {
			t.Fatal(err)
		}
		if updated["version"] != "1.1.0" || updated["manifest_sha256"] != newHash || updated["unmanaged_note"] != "preserved verbatim outside schema" {
			t.Fatalf("unexpected updated baseline_policy.json: %s", updatedRaw)
		}
	})

	t.Run("rejects_false_green", func(t *testing.T) {
		wd := setupWork(t)
		before, _ := os.ReadFile(filepath.Join(wd, "baseline_policy.json"))
		_ = os.WriteFile(filepath.Join(wd, "test_report.json"), []byte(`{"status":"SUCCESS","false_green":1,"passed":42,"log_file":"x.log"}`), 0644)
		cmd := exec.Command(gateBin, "1.1.0", newHash, "yuzuko")
		cmd.Dir = wd
		out, err := cmd.CombinedOutput()
		if err == nil || !strings.Contains(string(out), "false_green") {
			t.Fatalf("expected false_green rejection, err=%v out=%s", err, out)
		}
		after, _ := os.ReadFile(filepath.Join(wd, "baseline_policy.json"))
		if string(before) != string(after) {
			t.Fatalf("baseline_policy.json mutated on rejected run")
		}
	})

	t.Run("rejects_high_diff_without_ticket_and_accepts_with_ticket", func(t *testing.T) {
		wd := setupWork(t)
		_ = os.WriteFile(filepath.Join(wd, "diff_report.json"), []byte(`{"has_expansion":true,"high_count":2,"changes":[]}`), 0644)
		cmd := exec.Command(gateBin, "1.1.0", newHash, "yuzuko")
		cmd.Dir = wd
		out, err := cmd.CombinedOutput()
		if err == nil || !strings.Contains(string(out), "approval ticket") {
			t.Fatalf("expected ticket rejection, err=%v out=%s", err, out)
		}
		cmdOK := exec.Command(gateBin, "1.1.0", newHash, "yuzuko", "APR-101")
		cmdOK.Dir = wd
		if outOK, errOK := cmdOK.CombinedOutput(); errOK != nil {
			t.Fatalf("expected ticketed run to succeed: %v\n%s", errOK, outOK)
		}
		raw, _ := os.ReadFile(filepath.Join(wd, "baseline_policy.json"))
		if !strings.Contains(string(raw), `"APR-101"`) {
			t.Fatalf("expected approval_ticket APR-101 in %s", raw)
		}
	})
}
