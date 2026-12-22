package driver_test

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/diag"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
)

func repoRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	return filepath.Clean(filepath.Join(wd, "..", ".."))
}

func copyFile(t *testing.T, src, dst string) {
	t.Helper()
	b, err := os.ReadFile(src)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(dst, b, 0644); err != nil {
		t.Fatal(err)
	}
}

func assertDiagCode(t *testing.T, ds []diag.Diagnostic, code string, cat diag.Category) {
	t.Helper()
	for _, d := range ds {
		if d.Code == code && (cat == "" || d.Category == cat) {
			return
		}
	}
	t.Fatalf("expected diagnostic %s (%s), got: %v", code, cat, ds)
}

func TestEndToEndThemeAppStandaloneBinary(t *testing.T) {
	t.Parallel()
	root := repoRoot(t)
	themeDir := filepath.Join(root, "examples", "theme_app")
	work := t.TempDir()
	binPath := filepath.Join(work, exeName("theme_app_bin"))

	if ds := driver.Build(themeDir, binPath); len(ds) > 0 {
		t.Fatalf("build failed: %v", ds)
	}

	// Copy config.json to isolated temp dir to confirm embedded runtime independence
	cfgPath := filepath.Join(work, "config.json")
	origPath := filepath.Join(themeDir, "config.json")
	copyFile(t, origPath, cfgPath)
	origBytes, _ := os.ReadFile(cfgPath)

	// 1. --dry-run does not modify file
	cmd := exec.Command(binPath, "--dry-run", "--", "  DARK ", "#ff66a3")
	cmd.Dir = work
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("dry-run failed: %v\n%s", err, out)
	}
	if !strings.Contains(string(out), `"dry_run": true`) {
		t.Fatalf("expected dry-run JSON plan, got:\n%s", out)
	}
	afterDry, _ := os.ReadFile(cfgPath)
	if string(afterDry) != string(origBytes) {
		t.Fatalf("dry-run modified config.json")
	}

	// 2. Real run updates managed fields, preserves >2^53 int & unmanaged block verbatim, writes trace lock
	tracePath := filepath.Join(work, "trace.json")
	cmd = exec.Command(binPath, "--trace-lock", tracePath, "--", "  SYSTEM  ", "#ff66a3")
	cmd.Dir = work
	out, err = cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("run failed: %v\n%s", err, out)
	}
	if !strings.Contains(string(out), "theme=system(システム連動)") {
		t.Fatalf("unexpected stdout:\n%s", out)
	}
	updated, _ := os.ReadFile(cfgPath)
	for _, want := range []string{
		`"theme": "system"`,
		`"accent": "#ff66a3"`,
		`"big_id": 9007199254740993`,
		`"ratio": 1.5000`,
		`"note": "untouched verbatim"`,
	} {
		if !strings.Contains(string(updated), want) {
			t.Fatalf("missing %s in updated config.json:\n%s", want, updated)
		}
	}

	// 3. trace-check agrees with declared capabilities
	cp, ds := driver.Check(themeDir)
	if len(ds) > 0 {
		t.Fatalf("check failed: %v", ds)
	}
	rep, err := manifest.CheckTrace(cp, tracePath)
	if err != nil {
		t.Fatalf("CheckTrace error: %v", err)
	}
	if !rep.OK {
		t.Fatalf("expected clean trace report, got %+v", rep)
	}

	// 4. Invalid argument returns Err(...) and leaves config.json untouched
	cmd = exec.Command(binPath, "--", "neon-purple")
	cmd.Dir = work
	out, err = cmd.CombinedOutput()
	if err == nil {
		t.Fatalf("expected error exit for invalid theme, got output:\n%s", out)
	}
	if !strings.Contains(string(out), "neon-purple") {
		t.Fatalf("expected error output to mention rejected value neon-purple, got:\n%s", out)
	}
	afterErr, _ := os.ReadFile(cfgPath)
	if string(afterErr) != string(updated) {
		t.Fatalf("config.json modified on Err return")
	}
}

func TestEndToEndReleaseGate(t *testing.T) {
	t.Parallel()
	root := repoRoot(t)
	rgDir := filepath.Join(root, "examples", "release_gate")
	work := t.TempDir()
	binPath := filepath.Join(work, exeName("release_gate_bin"))

	if ds := driver.Build(rgDir, binPath); len(ds) > 0 {
		t.Fatalf("release_gate build failed: %v", ds)
	}
	copyFile(t, filepath.Join(rgDir, "service.json"), filepath.Join(work, "service.json"))
	copyFile(t, filepath.Join(rgDir, "flags.json"), filepath.Join(work, "flags.json"))

	runRG := func(args ...string) (string, error) {
		cmd := exec.Command(binPath, args...)
		cmd.Dir = work
		b, err := cmd.CombinedOutput()
		return string(b), err
	}

	t.Run("status", func(t *testing.T) {
		tracePath := filepath.Join(work, "status_trace.json")
		out, err := runRG("--trace-lock", tracePath, "--", "status")
		if err != nil {
			t.Fatalf("status failed: %v\n%s", err, out)
		}
		if !strings.Contains(out, "release") || !strings.Contains(out, "meta") {
			t.Fatalf("unexpected status output:\n%s", out)
		}
		cp, ds := driver.Check(rgDir)
		if len(ds) > 0 {
			t.Fatalf("check failed: %v", ds)
		}
		rep, err := manifest.CheckTrace(cp, tracePath)
		if err != nil || !rep.OK {
			t.Fatalf("trace-check failed: err=%v rep=%+v", err, rep)
		}
	})

	t.Run("release_upgrade_and_downgrade_rejection", func(t *testing.T) {
		out, err := runRG("--", "release", "9.9.9", "alice", "REL-100")
		if err != nil {
			t.Fatalf("release upgrade failed: %v\n%s", err, out)
		}
		if !strings.Contains(out, "9.9.9") {
			t.Fatalf("expected 9.9.9 in output, got:\n%s", out)
		}
		// Attempting downgrade via release command must fail
		svcBefore, _ := os.ReadFile(filepath.Join(work, "service.json"))
		out, err = runRG("--", "release", "1.0.0", "alice", "REL-101")
		if err == nil {
			t.Fatalf("expected downgrade via release to fail, got:\n%s", out)
		}
		svcAfter, _ := os.ReadFile(filepath.Join(work, "service.json"))
		if string(svcAfter) != string(svcBefore) {
			t.Fatalf("service.json changed on rejected release downgrade")
		}
	})

	t.Run("freeze_blocks_release_but_allows_rollback", func(t *testing.T) {
		if out, err := runRG("--", "freeze", "on", "alice", "REL-102"); err != nil {
			t.Fatalf("freeze on failed: %v\n%s", err, out)
		}
		out, err := runRG("--", "release", "10.0.0", "alice", "REL-103")
		if err == nil {
			t.Fatalf("expected release to be blocked while frozen, got:\n%s", out)
		}
		if !strings.Contains(out, "freeze") && !strings.Contains(out, "凍結") {
			t.Fatalf("expected freeze explanation in output, got:\n%s", out)
		}
		if out, err := runRG("--", "rollback", "1.0.0", "alice", "REL-104"); err != nil {
			t.Fatalf("emergency rollback while frozen failed: %v\n%s", err, out)
		}
		if out, err := runRG("--", "freeze", "off", "alice", "REL-105"); err != nil {
			t.Fatalf("freeze off failed: %v\n%s", err, out)
		}
	})

	t.Run("meta_view_set_delete", func(t *testing.T) {
		if out, err := runRG("--", "meta", "set", "meta.note", "canary-ok", "alice", "REL-106"); err != nil {
			t.Fatalf("meta set failed: %v\n%s", err, out)
		}
		out, err := runRG("--", "meta", "get", "meta.note")
		if err != nil || !strings.Contains(out, "canary-ok") {
			t.Fatalf("meta get failed: err=%v out=%s", err, out)
		}
		if out, err := runRG("--", "meta", "del", "meta.note", "alice", "REL-107"); err != nil {
			t.Fatalf("meta del failed: %v\n%s", err, out)
		}
		flagsRaw, _ := os.ReadFile(filepath.Join(work, "flags.json"))
		if strings.Contains(string(flagsRaw), "canary-ok") {
			t.Fatalf("meta.note was not deleted from flags.json:\n%s", flagsRaw)
		}
	})
}

func TestExamplesBadCases(t *testing.T) {
	t.Parallel()
	badDir := filepath.Join(repoRoot(t), "examples", "bad_cases")
	_, ds := driver.Check(badDir)
	want := []struct {
		code string
		cat  diag.Category
	}{
		{"E_ACCEPT_FAIL", diag.CatCodeFix},
		{"E_REJECT_FAIL", diag.CatCodeFix},
		{"E_FFI_REFINED_RET", diag.CatContractChange},
		{"E_REFINEMENT", diag.CatCodeFix},
		{"E_OVERFLOW", diag.CatCodeFix},
		{"E_DIV_ZERO", diag.CatCodeFix},
		{"E_NULL_SAFETY", diag.CatCodeFix},
		{"E_NON_EXHAUSTIVE", diag.CatCodeFix},
		{"E_PURE_IO", diag.CatContractChange},
		{"E_CAP_READ", diag.CatContractChange},
		{"E_CAP_WRITE", diag.CatContractChange},
		{"E_FLOW_ORDER", diag.CatCodeFix},
	}
	if len(ds) != len(want) {
		t.Fatalf("expected %d diagnostics for bad_cases, got %d: %v", len(want), len(ds), ds)
	}
	for _, w := range want {
		assertDiagCode(t, ds, w.code, w.cat)
	}
}

func TestDriverEmitGoAndRun(t *testing.T) {
	t.Parallel()
	work := t.TempDir()
	srcPath := filepath.Join(work, "hello.ire")
	_ = os.WriteFile(srcPath, []byte(`
entry flow main() {
  print("hello-driver")
}
`), 0644)
	goSrc, ds := driver.EmitGo(srcPath)
	if len(ds) > 0 {
		t.Fatalf("EmitGo failed: %v", ds)
	}
	if !strings.Contains(string(goSrc), "package main") || !strings.Contains(string(goSrc), "hello-driver") {
		t.Fatalf("unexpected EmitGo output:\n%s", goSrc)
	}
	var stdout, stderr bytes.Buffer
	code, ds := driver.Run(srcPath, false, "", nil, &stdout, &stderr)
	if len(ds) > 0 || code != 0 {
		t.Fatalf("Run failed: code=%d ds=%v stderr=%s", code, ds, stderr.String())
	}
	if strings.TrimSpace(stdout.String()) != "hello-driver" {
		t.Fatalf("unexpected Run stdout: %q", stdout.String())
	}
}

func TestDynamicRollbackAndPanicRecovery(t *testing.T) {
	t.Parallel()
	work := t.TempDir()
	srcPath := filepath.Join(work, "app.ire")
	cfgPath := filepath.Join(work, "data.json")
	orig := "{\n  \"mode\": \"safe\",\n  \"locked\": \"untouched\"\n}\n"
	if err := os.WriteFile(cfgPath, []byte(orig), 0644); err != nil {
		t.Fatal(err)
	}
	src := `
type Mode = "safe" | "fast"
schema Data @ "data.json" {
  mode: Mode
  locked: string
}
entry flow main() -> Result<Unit, Error>
  read Data.mode
  write Data.mode
{
  let action = match envArg(0) {
    Some(a) => a,
    None => "disallowed",
  }
  emit Data.mode.set("fast")
  if action == "disallowed" {
    let k = match envArg(1) {
      Some(s) => s,
      None => "locked",
    }
    emit Data.setDynamic(k, jsonStr("hacked"))
    return Ok(unit())
  }
  if action == "invalid_val" {
    let k = match envArg(1) {
      Some(s) => s,
      None => "mode",
    }
    emit Data.setDynamic(k, jsonStr("broken"))
    return Ok(unit())
  }
  if action == "panic" {
    let z: int = match envArg(1) {
      Some(_) => 1,
      None => 0,
    }
    let _ = 10 / z
    return Ok(unit())
  }
  return Err(error("abort requested"))
}
`
	if err := os.WriteFile(srcPath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	binPath := filepath.Join(work, exeName("app"))
	if ds := driver.Build(srcPath, binPath); len(ds) > 0 {
		t.Fatalf("build failed: %v", ds)
	}

	cases := []struct {
		action     string
		wantReason string
	}{
		{"disallowed", "outside write boundary"},
		{"invalid_val", "schema validation failed"},
		{"panic", "panic (staged plan discarded)"},
		{"err", "abort requested"},
	}
	for _, tc := range cases {
		t.Run(tc.action, func(t *testing.T) {
			cmd := exec.Command(binPath, "--", tc.action)
			cmd.Dir = work
			out, err := cmd.CombinedOutput()
			if err == nil {
				t.Fatalf("action %s: expected failure, got success:\n%s", tc.action, out)
			}
			if !strings.Contains(string(out), tc.wantReason) {
				t.Fatalf("action %s: expected output containing %q, got:\n%s", tc.action, tc.wantReason, out)
			}
			got, _ := os.ReadFile(cfgPath)
			if string(got) != orig {
				t.Fatalf("action %s: staged plan leaked to disk:\n%s", tc.action, got)
			}
		})
	}
}

func TestValidateDataAndManifestDiff(t *testing.T) {
	t.Parallel()
	work := t.TempDir()
	v1 := filepath.Join(work, "v1.ire")
	v2 := filepath.Join(work, "v2.ire")
	badDup := filepath.Join(work, "dup.json")
	badRange := filepath.Join(work, "range.json")

	_ = os.WriteFile(v1, []byte(`
type Level = int where 1..5
schema S @ "s.json" {
  level: Level
}
tag Checked
flow apply() write S.level requires Checked {
  emit S.level.set(3)
}
`), 0644)
	_ = os.WriteFile(v2, []byte(`
type Level = int where 1..10
schema S @ "s.json" {
  level: Level
}
tag Checked
flow apply() write S requires Checked {
  emit S.level.set(9)
}
`), 0644)
	_ = os.WriteFile(badDup, []byte(`{"level": 1, "\u006cevel": 2}`), 0644)
	_ = os.WriteFile(badRange, []byte(`{"level": 99}`), 0644)

	dsDup := driver.ValidateData(v1, badDup)
	assertDiagCode(t, dsDup, "PIRE604", diag.CatCodeFix)

	dsRange := driver.ValidateData(v1, badRange)
	assertDiagCode(t, dsRange, "PIRE607", diag.CatCodeFix)

	cp1, ds := driver.Check(v1)
	if len(ds) > 0 {
		t.Fatal(ds)
	}
	cp2, ds := driver.Check(v2)
	if len(ds) > 0 {
		t.Fatal(ds)
	}
	m1 := manifest.Build(cp1)
	m2 := manifest.Build(cp2)
	if mmd := manifest.FormatMermaid(m1); !strings.Contains(mmd, "flowchart LR") {
		t.Fatalf("unexpected mermaid output:\n%s", mmd)
	}
	diff := manifest.Diff(m1, m2)
	if !manifest.HasExpansion(diff) {
		t.Fatalf("expected HIGH risk expansion in diff, got %+v", diff)
	}
	if len(diff) < 2 || diff[0].Risk != "HIGH" {
		t.Fatalf("expected HIGH risk items sorted first, got %+v", diff)
	}
}
