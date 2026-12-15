package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestAuditR1PathCollisionsRejected(t *testing.T) {
	dir := t.TempDir()
	cfgRaw := []byte("{\n  \"theme\": \"light\",\n  \"port\": 8080\n}\n")
	cfgPath := filepath.Join(dir, "config.json")
	if err := os.WriteFile(cfgPath, cfgRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	planDoc := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":   "f",
			"schema": "Config",
			"file":   "config.json",
			"op":     "set",
			"key":    "theme",
			"new":    `"dark"`,
		},
		nil,
	)
	planPath := writePlanJSON(t, dir, "plan.json", planDoc)
	planOrig, _ := os.ReadFile(planPath)
	polPath := writePlanJSON(t, dir, "policy.json", map[string]any{
		"policy_version": 2,
		"allowed_files":  []string{"config.json"},
		"schemas": map[string]any{
			"Config": map[string]any{
				"file": "config.json",
				"fields": []map[string]any{
					{"path": "theme", "base": "string"},
					{"path": "port", "base": "int"},
				},
			},
		},
	})
	polOrig, _ := os.ReadFile(polPath)
	sharedOut := filepath.Join(dir, "shared.out")

	cases := []struct {
		name string
		opts applyOptions
	}{
		{"rollback_vs_schema", applyOptions{BaseDir: dir, AllowNoPolicy: true, RollbackOut: cfgPath}},
		{"rollback_vs_plan", applyOptions{BaseDir: dir, AllowNoPolicy: true, RollbackOut: planPath}},
		{"rollback_vs_policy", applyOptions{BaseDir: dir, PolicyPath: polPath, RollbackOut: polPath}},
		{"rollback_vs_mermaid_new", applyOptions{BaseDir: dir, AllowNoPolicy: true, RollbackOut: sharedOut, WitnessMermaidOut: sharedOut}},
		{"mermaid_vs_schema_checkonly", applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true, WitnessMermaidOut: cfgPath}},
		{"mermaid_vs_plan_checkonly", applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true, WitnessMermaidOut: planPath}},
		{"mermaid_vs_policy_checkonly", applyOptions{BaseDir: dir, PolicyPath: polPath, CheckOnly: true, WitnessMermaidOut: polPath}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := applyPlanWithOptions(planPath, tc.opts); err == nil {
				t.Fatalf("%s: expected path collision error, got nil", tc.name)
			}
			gotCfg, _ := os.ReadFile(cfgPath)
			if string(gotCfg) != string(cfgRaw) {
				t.Fatalf("%s: config.json was mutated", tc.name)
			}
			gotPlan, _ := os.ReadFile(planPath)
			if string(gotPlan) != string(planOrig) {
				t.Fatalf("%s: plan.json was mutated", tc.name)
			}
			gotPol, _ := os.ReadFile(polPath)
			if string(gotPol) != string(polOrig) {
				t.Fatalf("%s: policy.json was mutated", tc.name)
			}
		})
	}

	// Hard-link collision caught via os.SameFile.
	hardOut := filepath.Join(dir, "hard_mermaid.mmd")
	if err := os.Link(cfgPath, hardOut); err == nil {
		if _, err := applyPlanWithOptions(planPath, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true, WitnessMermaidOut: hardOut}); err == nil {
			t.Fatal("expected hard-link collision between --witness-mermaid-out and schema target to fail")
		}
		gotCfg, _ := os.ReadFile(cfgPath)
		if string(gotCfg) != string(cfgRaw) {
			t.Fatal("config.json was overwritten through hard-linked mermaid path")
		}
	}
}

func TestAuditP4PerUserFallbackLockDirSymlinkRejected(t *testing.T) {
	if runtime.GOOS == "windows" || os.Geteuid() < 0 {
		t.Skip("POSIX UID fallback dir test")
	}
	dir := t.TempDir()
	tmpBase := t.TempDir()
	t.Setenv("TMPDIR", tmpBase)

	realDir := filepath.Join(dir, "real_locks")
	if err := os.Mkdir(realDir, 0o700); err != nil {
		t.Fatal(err)
	}
	uidStr := fallbackLockDirForTest()
	symLockDir := filepath.Join(tmpBase, uidStr)
	if err := os.Symlink(realDir, symLockDir); err != nil {
		t.Skipf("symlink unavailable: %v", err)
	}

	cfgRaw := []byte("{\"theme\":\"light\",\"port\":8080}\n")
	cfgPath := filepath.Join(dir, "config.json")
	if err := os.WriteFile(cfgPath, cfgRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	planPath := writePlanJSON(t, dir, "plan.json", makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "new": `"dark"`},
		nil,
	))
	if _, err := applyPlanWithOptions(planPath, applyOptions{BaseDir: dir, AllowNoPolicy: true}); err == nil {
		t.Fatal("expected symlink per-user fallback lock dir to be rejected")
	}
}

func fallbackLockDirForTest() string {
	return "probatio-ire-locks-" + itoaForTest(os.Geteuid())
}

func itoaForTest(n int) string {
	if n == 0 {
		return "0"
	}
	var buf [32]byte
	i := len(buf)
	for n > 0 {
		i--
		buf[i] = byte('0' + n%10)
		n /= 10
	}
	return string(buf[i:])
}

func TestAuditP5ReplayPrivateCopyAndWitnessComparison(t *testing.T) {
	dir := t.TempDir()
	srcDir := t.TempDir()
	cfgRaw := []byte("{\"theme\":\"light\",\"port\":8080}\n")
	if err := os.WriteFile(filepath.Join(dir, "config.json"), cfgRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	cfgSHA := witnessSHAHex(cfgRaw)
	planObj := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":         "f",
			"schema":       "Config",
			"file":         "config.json",
			"op":           "set",
			"key":          "theme",
			"new":          `"dark"`,
			"witness_refs": []string{"w1"},
		},
		[]map[string]any{
			{
				"id":          "w1",
				"tag":         "Gate",
				"flow":        "f",
				"file_sha256": map[string]string{"config.json": cfgSHA},
				"reads":       map[string]string{"Config.port": "8080"},
				"proves":      "Config.port == 8080",
			},
		},
	)
	emitted, err := json.Marshal(planObj)
	if err != nil {
		t.Fatal(err)
	}
	exeRecord := filepath.Join(srcDir, "ran_exe.txt")
	binName := "replay-helper"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(srcDir, binName)
	helperCode := `package main
import (
	"fmt"
	"os"
	"strings"
)
func main() {
	exe, _ := os.Executable()
	fi, _ := os.Stat(exe)
	mode := uint32(0)
	if fi != nil {
		mode = uint32(fi.Mode().Perm())
	}
	_ = os.WriteFile(` + "`" + exeRecord + "`" + `, []byte(fmt.Sprintf("%s|%04o", exe, mode)), 0o600)
	outPath := ""
	for i := 1; i < len(os.Args); i++ {
		if os.Args[i] == "--plan-out" && i+1 < len(os.Args) {
			outPath = os.Args[i+1]
		} else if v, ok := strings.CutPrefix(os.Args[i], "--plan-out="); ok {
			outPath = v
		}
	}
	if err := os.WriteFile(outPath, []byte(` + "`" + string(emitted) + "`" + `), 0o600); err != nil {
		os.Exit(2)
	}
}
`
	helperSrc := filepath.Join(srcDir, "main.go")
	if err := os.WriteFile(helperSrc, []byte(helperCode), 0o600); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command("go", "build", "-o", binPath, helperSrc).CombinedOutput(); err != nil {
		t.Fatalf("build helper: %v\n%s", err, out)
	}
	binSHA, err := fileSHA256Hex(binPath)
	if err != nil {
		t.Fatal(err)
	}

	planPath := writePlanJSON(t, dir, "plan.json", planObj)
	if _, err := applyPlanWithOptions(planPath, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		ReplayBin:     binPath,
		ReplaySHA256:  binSHA,
	}); err != nil {
		t.Fatalf("expected matching replay to pass: %v", err)
	}
	rec, err := os.ReadFile(exeRecord)
	if err != nil {
		t.Fatalf("read executed path marker: %v", err)
	}
	parts := strings.SplitN(string(rec), "|", 2)
	if len(parts) != 2 || filepath.Clean(parts[0]) == filepath.Clean(binPath) {
		t.Fatalf("expected replay binary to execute from private copy, got %q (orig %q)", string(rec), binPath)
	}
	if runtime.GOOS != "windows" && parts[1] != "0500" {
		t.Fatalf("expected private replay copy mode 0500, got %s", parts[1])
	}

	// Non-regular replay binary path (directory) rejected.
	if _, err := applyPlanWithOptions(planPath, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		ReplayBin:     srcDir,
		ReplaySHA256:  binSHA,
	}); err == nil {
		t.Fatal("expected directory replay binary to be rejected")
	}

	// Per-operation witness_refs divergence rejected.
	diffRefsObj := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":   "f",
			"schema": "Config",
			"file":   "config.json",
			"op":     "set",
			"key":    "theme",
			"new":    `"dark"`,
		},
		[]map[string]any{
			{
				"id":          "w1",
				"tag":         "Gate",
				"flow":        "f",
				"file_sha256": map[string]string{"config.json": cfgSHA},
				"reads":       map[string]string{"Config.port": "8080"},
				"proves":      "Config.port == 8080",
			},
		},
	)
	diffRefsPlan := writePlanJSON(t, dir, "diff_refs.json", diffRefsObj)
	if _, err := applyPlanWithOptions(diffRefsPlan, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		ReplayBin:     binPath,
		ReplaySHA256:  binSHA,
	}); err == nil {
		t.Fatal("expected diverged op witness_refs to fail replay verification")
	}

	// Top-level witnesses divergence rejected.
	diffWitnessObj := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":         "f",
			"schema":       "Config",
			"file":         "config.json",
			"op":           "set",
			"key":          "theme",
			"new":          `"dark"`,
			"witness_refs": []string{"w1"},
		},
		[]map[string]any{
			{
				"id":          "w1",
				"tag":         "ForgedTag",
				"flow":        "f",
				"file_sha256": map[string]string{"config.json": cfgSHA},
				"reads":       map[string]string{"Config.port": "8080"},
				"proves":      "Config.port == 8080",
			},
		},
	)
	diffWitnessPlan := writePlanJSON(t, dir, "diff_witness.json", diffWitnessObj)
	if _, err := applyPlanWithOptions(diffWitnessPlan, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		ReplayBin:     binPath,
		ReplaySHA256:  binSHA,
	}); err == nil {
		t.Fatal("expected diverged top-level witnesses to fail replay verification")
	}
}

func TestAuditR1WindowsCaseCollisionAndP4FallbackDirName(t *testing.T) {
	entries := []pathCollisionEntry{
		{label: "schema Config", isSchema: true, schemaName: "Config", canonPath: `C:\Work\Config.json`},
		{label: "rollback output", canonPath: `C:\Work\config.json`},
	}
	if err := checkOutputAndInputCollisionsForOS(entries, "windows"); err == nil {
		t.Fatal("expected case-insensitive collision error on windows")
	}
	if got := fallbackLockDirName(1000, "linux", "alice"); got != "probatio-ire-locks-1000" {
		t.Fatalf("posix fallbackLockDirName = %q, want probatio-ire-locks-1000", got)
	}
	if got := fallbackLockDirName(-1, "windows", `CORP\Alice.Smith!`); got != "probatio-ire-locks-CORP_Alice_Smith" {
		t.Fatalf("windows fallbackLockDirName = %q", got)
	}
	if got := fallbackLockDirName(-1, "windows", "///"); got != "probatio-ire-locks-user" {
		t.Fatalf("windows empty-sanitized fallbackLockDirName = %q, want probatio-ire-locks-user", got)
	}
}
