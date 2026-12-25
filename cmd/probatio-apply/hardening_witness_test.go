package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func witnessSHAHex(b []byte) string {
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

func writePlanJSON(t *testing.T, dir, name string, doc map[string]any) string {
	t.Helper()
	raw, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, raw, 0o600); err != nil {
		t.Fatal(err)
	}
	return p
}

func makeThemePlan(fileRel string, fileRaw []byte, op map[string]any, witnesses []map[string]any) map[string]any {
	if _, ok := op["allow"]; !ok {
		if k, ok := op["key"].(string); ok {
			op["allow"] = []string{k}
		}
	}
	doc := map[string]any{
		"dry_run": true,
		"count":   1,
		"files": []map[string]any{
			{"schema": "Config", "file": fileRel, "sha256": witnessSHAHex(fileRaw)},
		},
		"schemas": map[string]any{
			"Config": map[string]any{
				"file":   fileRel,
				"fields": []map[string]any{
					{"path": "theme", "base": "string"},
					{"path": "port", "base": "int"},
				},
			},
		},
		"plan": []map[string]any{op},
	}
	if witnesses != nil {
		doc["witnesses"] = witnesses
	}
	return doc
}

func TestWitnessVerificationAndMermaidOutput(t *testing.T) {
	dir := t.TempDir()
	cfgRaw := []byte("{\n  \"theme\": \"light\",\n  \"port\": 8080\n}\n")
	if err := os.WriteFile(filepath.Join(dir, "config.json"), cfgRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	cfgSHA := witnessSHAHex(cfgRaw)
	mermaidOut := filepath.Join(dir, "witness.mmd")
	rollbackOut := filepath.Join(dir, "rollback.json")

	// PASS with valid file_sha256, canonical reads, and proves predicate.
	passPlan := writePlanJSON(t, dir, "pass.json", makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":         "update_theme",
			"schema":       "Config",
			"file":         "config.json",
			"op":           "set",
			"key":          "theme",
			"old":          `"light"`,
			"new":          `"dark"`,
			"witness_refs": []string{"w1"},
		},
		[]map[string]any{
			{
				"id":          "w1",
				"tag":         "ValidPort",
				"flow":        "update_theme",
				"file_sha256": map[string]string{"config.json": cfgSHA},
				"reads":       map[string]string{"Config.port": "8080", "Config.theme": `"light"`},
				"proves":      `Config.port >= 1024 && Config.theme == "light"`,
				"consumed":    true,
			},
		},
	))

	res, err := applyPlanWithOptions(passPlan, applyOptions{
		BaseDir:           dir,
		AllowNoPolicy:     true,
		CheckOnly:         true,
		WitnessMermaidOut: mermaidOut,
	})
	if err != nil {
		t.Fatalf("expected valid witness check to pass: %v", err)
	}
	if res.WitnessesChecked != 1 || res.WitnessesUnsupported != 0 || res.WitnessMermaidFile != mermaidOut {
		t.Fatalf("unexpected applyResult: %+v", res)
	}
	mmd, err := os.ReadFile(mermaidOut)
	if err != nil {
		t.Fatalf("read mermaid output: %v", err)
	}
	mmdStr := string(mmd)
	if !strings.HasPrefix(mmdStr, "flowchart LR") || !strings.Contains(mmdStr, "w1") || !strings.Contains(mmdStr, "Config.port") {
		t.Fatalf("unexpected mermaid content:\n%s", mmdStr)
	}
	if runtime.GOOS != "windows" {
		fi, err := os.Stat(mermaidOut)
		if err != nil {
			t.Fatal(err)
		}
		if fi.Mode().Perm() != 0o600 {
			t.Fatalf("mermaid mode = %o, want 0600", fi.Mode().Perm())
		}
	}

	// Unsupported proves fails closed during verification.
	unsupPlan := writePlanJSON(t, dir, "unsup.json", makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":         "update_theme",
			"schema":       "Config",
			"file":         "config.json",
			"op":           "set",
			"key":          "theme",
			"new":          `"dark"`,
			"witness_refs": []string{"w_unsup"},
		},
		[]map[string]any{
			{
				"id":     "w_unsup",
				"tag":    "Complex",
				"flow":   "update_theme",
				"reads":  map[string]string{"Config.theme": `"light"`},
				"proves": `len(Config.theme) > 0`,
			},
		},
	))
	unsupRes, err := applyPlanWithOptions(unsupPlan, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true})
	if err == nil || !strings.Contains(err.Error(), "unsupported syntax") {
		t.Fatalf("expected unsupported syntax error, got res=%+v err=%v", unsupRes, err)
	}
	if unsupRes.WitnessesUnsupported != 1 || unsupRes.WitnessesChecked != 0 {
		t.Fatalf("unexpected unsupported counts: %+v", unsupRes)
	}

	// Failure cases.
	failCases := []struct {
		name    string
		wantErr string
		doc     map[string]any
	}{
		{
			name:    "tampered_reads",
			wantErr: "read mismatch",
			doc: makeThemePlan("config.json", cfgRaw,
				map[string]any{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "allow": []string{"theme"}, "new": `"dark"`, "witness_refs": []string{"w1"}},
				[]map[string]any{{"id": "w1", "tag": "T", "flow": "f", "reads": map[string]string{"Config.port": "9999"}}},
			),
		},
		{
			name: "tampered_file_sha256", wantErr: "file_sha256 mismatch",
			doc: makeThemePlan("config.json", cfgRaw,
				map[string]any{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "allow": []string{"theme"}, "new": `"dark"`, "witness_refs": []string{"w1"}},
				[]map[string]any{{"id": "w1", "tag": "T", "flow": "f", "file_sha256": map[string]string{"config.json": strings.Repeat("0", 64)}}},
			),
		},
		{
			name: "proves_false", wantErr: "evaluated to false",
			doc: makeThemePlan("config.json", cfgRaw,
				map[string]any{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "allow": []string{"theme"}, "new": `"dark"`, "witness_refs": []string{"w1"}},
				[]map[string]any{{"id": "w1", "tag": "T", "flow": "f", "reads": map[string]string{"Config.port": "8080"}, "proves": "Config.port < 100"}},
			),
		},
		{
			name: "unknown_witness_ref", wantErr: "unknown witness",
			doc: makeThemePlan("config.json", cfgRaw,
				map[string]any{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "new": `"dark"`, "witness_refs": []string{"missing"}},
				[]map[string]any{{"id": "w1", "tag": "T", "flow": "f"}},
			),
		},
		{
			name: "consumed_witness_reused", wantErr: "consumed witness",
			doc: map[string]any{
				"dry_run": true,
				"count":   2,
				"files":   []map[string]any{{"schema": "Config", "file": "config.json", "sha256": cfgSHA}},
				"schemas": map[string]any{
					"Config": map[string]any{
						"file": "config.json",
						"fields": []map[string]any{
							{"path": "theme", "base": "string"},
							{"path": "port", "base": "int"},
						},
					},
				},
				"witnesses": []map[string]any{{"id": "w1", "tag": "Once", "flow": "f", "consumed": true}},
				"plan": []map[string]any{
					{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "allow": []string{"theme"}, "new": `"dark"`, "witness_refs": []string{"w1"}},
					{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "port", "allow": []string{"port"}, "new": "8081", "witness_refs": []string{"w1"}},
				},
			},
		},
	}
	for _, tc := range failCases {
		t.Run(tc.name, func(t *testing.T) {
			p := writePlanJSON(t, dir, tc.name+".json", tc.doc)
			if _, err := applyPlanWithOptions(p, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("case %s: got err=%v, want substring %q", tc.name, err, tc.wantErr)
			}
		})
	}

	// Symlink --rollback-out rejected BEFORE mutating target file.
	victim := filepath.Join(dir, "victim.txt")
	if err := os.WriteFile(victim, []byte("untouched"), 0o600); err != nil {
		t.Fatal(err)
	}
	symRollback := filepath.Join(dir, "rollback-link.json")
	if err := os.Symlink(victim, symRollback); err == nil {
		if _, err := applyPlanWithOptions(passPlan, applyOptions{BaseDir: dir, AllowNoPolicy: true, RollbackOut: symRollback}); err == nil {
			t.Fatal("expected symlink --rollback-out to fail")
		}
		gotCfg, _ := os.ReadFile(filepath.Join(dir, "config.json"))
		if string(gotCfg) != string(cfgRaw) {
			t.Fatal("target config.json was mutated despite rejected symlink --rollback-out")
		}
	}

	// Valid live apply writes rollback file with mode 0600.
	if _, err := applyPlanWithOptions(passPlan, applyOptions{BaseDir: dir, AllowNoPolicy: true, RollbackOut: rollbackOut}); err != nil {
		t.Fatalf("apply with rollbackOut: %v", err)
	}
	if runtime.GOOS != "windows" {
		fi, err := os.Stat(rollbackOut)
		if err != nil {
			t.Fatal(err)
		}
		if fi.Mode().Perm() != 0o600 {
			t.Fatalf("rollback mode = %o, want 0600", fi.Mode().Perm())
		}
	}
}

func TestOldJSONPolicyDotPathNormRelPathAndHardLink(t *testing.T) {
	if got := normRelPath(`sub\nested\..\config.json`); got != "sub/config.json" {
		t.Fatalf("normRelPath backslash = %q, want sub/config.json", got)
	}

	dir := t.TempDir()
	cfgRaw := []byte(`{"theme":"light","port":8080}` + "\n")
	cfgPath := filepath.Join(dir, "config.json")
	if err := os.WriteFile(cfgPath, cfgRaw, 0o600); err != nil {
		t.Fatal(err)
	}

	// op.OldJSON mismatch rejected.
	mismatchPlan := writePlanJSON(t, dir, "old_mismatch.json", makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "old": `"wrong"`, "new": `"dark"`},
		nil,
	))
	if _, err := applyPlanWithOptions(mismatchPlan, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "old") {
		t.Fatalf("expected mismatching op.old error, got %v", err)
	}

	// op.OldJSON supplied when key does not exist rejected.
	missingOldDoc := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{"flow": "f", "schema": "Config", "file": "config.json", "op": "set", "key": "extra", "old": `"nope"`, "new": `"yes"`},
		nil,
	)
	missingOldDoc["schemas"] = map[string]any{
		"Config": map[string]any{
			"file": "config.json",
			"fields": []map[string]any{
				{"path": "theme", "base": "string"},
				{"path": "port", "base": "int"},
				{"path": "extra", "base": "string", "optional": true},
			},
		},
	}
	missingOldPlan := writePlanJSON(t, dir, "old_missing.json", missingOldDoc)
	if _, err := applyPlanWithOptions(missingOldPlan, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "old") {
		t.Fatalf("expected op.old missing-key error, got %v", err)
	}

	// Invalid dot paths in policy.flow_writes rejected.
	for i, badEntry := range []string{"Config.", ".theme", "Config..theme"} {
		polPath := writePlanJSON(t, dir, "pol_"+string(rune('a'+i))+".json", map[string]any{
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
			"flow_writes":   map[string][]string{"f": {badEntry}},
		})
		if _, err := loadPolicy(polPath); err == nil || !strings.Contains(err.Error(), "flow_writes") {
			t.Errorf("expected flow_writes error for %q, got %v", badEntry, err)
		}
	}

	// Hard-link alias between two schema files rejected via os.SameFile.
	hardPath := filepath.Join(dir, "alias.json")
	if err := os.Link(cfgPath, hardPath); err == nil {
		aliasPlan := writePlanJSON(t, dir, "alias_plan.json", map[string]any{
			"dry_run": true,
			"count":   0,
			"files": []map[string]any{
				{"schema": "A", "file": "config.json", "sha256": witnessSHAHex(cfgRaw)},
				{"schema": "B", "file": "alias.json", "sha256": witnessSHAHex(cfgRaw)},
			},
			"schemas": map[string]any{
				"A": map[string]any{"file": "config.json", "fields": []map[string]any{{"path": "theme", "base": "string"}}},
				"B": map[string]any{"file": "alias.json", "fields": []map[string]any{{"path": "theme", "base": "string"}}},
			},
			"plan": []map[string]any{},
		})
		if _, err := applyPlanWithOptions(aliasPlan, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true}); err == nil {
			t.Fatal("expected hard-link alias in plan files to be rejected")
		}
	}
}

func TestReplayBinHardeningIsolationSHAArgsOriginAndLimit(t *testing.T) {
	t.Parallel()
	// limitedBuffer truncates past maxReplayOutputBytes.
	lb := limitedBuffer{max: maxReplayOutputBytes}
	chunk := make([]byte, maxReplayOutputBytes+256)
	for i := range chunk {
		chunk[i] = 'a'
	}
	n, err := lb.Write(chunk)
	if err != nil || n != len(chunk) {
		t.Fatalf("limitedBuffer.Write = (%d, %v), want (%d, nil)", n, err, len(chunk))
	}
	if !strings.Contains(lb.String(), "truncated") || len(lb.buf.Bytes()) != maxReplayOutputBytes {
		t.Fatalf("limitedBuffer did not cap at %d bytes (got %d)", maxReplayOutputBytes, len(lb.buf.Bytes()))
	}

	// Windows drive-relative replay path rejected.
	if err := verifyReplayPlanWithOptions("C:app.exe", t.TempDir(), "", &planDocument{}, nil); err == nil {
		t.Fatal("expected drive-relative path C:app.exe to be rejected")
	}

	dir := t.TempDir()
	srcDir := t.TempDir()
	helperSrc := filepath.Join(srcDir, "main.go")
	cfgRaw := []byte("{\"theme\":\"light\",\"port\":8080}\n")
	if err := os.WriteFile(filepath.Join(dir, "config.json"), cfgRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	planObj := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":   "f",
			"schema": "Config",
			"file":   "config.json",
			"op":     "set",
			"key":    "theme",
			"new":    `"dark"`,
			"origin": "app.ire:10",
		},
		nil,
	)
	planObj["args"] = []string{"--mode=prod"}
	emitted, err := json.Marshal(planObj)
	if err != nil {
		t.Fatal(err)
	}
	helperCode := `package main
import (
	"fmt"
	"os"
	"strings"
)
func main() {
	_ = os.WriteFile("replay_side_effect.txt", []byte("dirty"), 0o600)
	if _, err := os.ReadFile("config.json"); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	outPath := ""
	for i := 1; i < len(os.Args); i++ {
		if os.Args[i] == "--plan-out" && i+1 < len(os.Args) {
			outPath = os.Args[i+1]
		} else if v, ok := strings.CutPrefix(os.Args[i], "--plan-out="); ok {
			outPath = v
		}
	}
	payload := ` + "`" + string(emitted) + "`" + `
	if outPath != "" {
		if err := os.WriteFile(outPath, []byte(payload), 0o600); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(3)
		}
		return
	}
	fmt.Print(payload)
}
`
	if err := os.WriteFile(helperSrc, []byte(helperCode), 0o600); err != nil {
		t.Fatal(err)
	}
	binName := "fake-replay"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(srcDir, binName)
	cmd := exec.Command("go", "build", "-o", binPath, helperSrc)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build helper: %v\n%s", err, string(out))
	}
	binSHA, err := fileSHA256Hex(binPath)
	if err != nil {
		t.Fatal(err)
	}
	planPath := writePlanJSON(t, dir, "plan.json", planObj)

	// Mismatched --replay-sha256 rejected.
	if _, err := applyPlanWithOptions(planPath, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		ReplayBin:     binPath,
		ReplaySHA256:  strings.Repeat("a", 64),
	}); err == nil {
		t.Fatal("expected --replay-sha256 mismatch to fail")
	}

	// Matching --replay-sha256 passes, AND side effect stays inside isolated work dir.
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
		"binary_sha256": binSHA,
	})
	res, err := applyPlanWithOptions(planPath, applyOptions{
		BaseDir:      dir,
		PolicyPath:   polPath,
		CheckOnly:    true,
		ReplayBin:    binPath,
		ReplaySHA256: binSHA,
	})
	if err != nil || !res.Replayed {
		t.Fatalf("expected isolated replay with matching sha to pass: res=%+v err=%v", res, err)
	}
	if _, err := os.Stat(filepath.Join(dir, "replay_side_effect.txt")); !os.IsNotExist(err) {
		t.Fatalf("replay side effect leaked into live baseDir (err=%v)", err)
	}

	// Args divergence rejected.
	badArgsObj := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":   "f",
			"schema": "Config",
			"file":   "config.json",
			"op":     "set",
			"key":    "theme",
			"new":    `"dark"`,
			"origin": "app.ire:10",
		},
		nil,
	)
	badArgsObj["args"] = []string{"--mode=dev"}
	badArgsPlan := writePlanJSON(t, dir, "bad_args.json", badArgsObj)
	if _, err := applyPlanWithOptions(badArgsPlan, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		ReplayBin:     binPath,
		ReplaySHA256:  binSHA,
	}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "args") {
		t.Fatalf("expected replay args divergence error, got %v", err)
	}

	// Origin divergence rejected.
	badOriginObj := makeThemePlan(
		"config.json",
		cfgRaw,
		map[string]any{
			"flow":   "f",
			"schema": "Config",
			"file":   "config.json",
			"op":     "set",
			"key":    "theme",
			"new":    `"dark"`,
			"origin": "other.ire:99",
		},
		nil,
	)
	badOriginObj["args"] = []string{"--mode=prod"}
	badOriginPlan := writePlanJSON(t, dir, "bad_origin.json", badOriginObj)
	if _, err := applyPlanWithOptions(badOriginPlan, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		ReplayBin:     binPath,
		ReplaySHA256:  binSHA,
	}); err == nil || !strings.Contains(err.Error(), "plan[0] diverged from deterministic replay") {
		t.Fatalf("expected replay origin divergence error, got %v", err)
	}
}

func TestApplyNonJSONVerbatimFilesAndRollback(t *testing.T) {
	cases := []struct {
		name     string
		file     string
		orig     string
		key      string
		oldJSON  string
		newJSON  string
		wantPart string
		schema   map[string]any
	}{
		{
			name:     "env_crlf",
			file:     ".env",
			orig:     "# env banner\r\nTHEME=\"light\" # inline\r\n",
			key:      "THEME",
			oldJSON:  `"light"`,
			newJSON:  `"dark"`,
			wantPart: "# env banner\r\nTHEME=\"dark\" # inline\r\n",
			schema: map[string]any{
				"file":   ".env",
				"fields": []map[string]any{{"path": "THEME", "base": "string"}},
			},
		},
		{
			name:     "toml_crlf",
			file:     "app.toml",
			orig:     "# toml banner\r\n[ui]\r\ntheme = \"light\" # inline\r\n",
			key:      "ui.theme",
			oldJSON:  `"light"`,
			newJSON:  `"dark"`,
			wantPart: "# toml banner\r\n[ui]\r\ntheme = \"dark\" # inline\r\n",
			schema: map[string]any{
				"file":   "app.toml",
				"fields": []map[string]any{{"path": "ui.theme", "base": "string"}},
			},
		},
		{
			name:     "yaml_crlf",
			file:     "app.yaml",
			orig:     "# yaml banner\r\nui:\r\n  theme: light # inline\r\n",
			key:      "ui.theme",
			oldJSON:  `"light"`,
			newJSON:  `"dark"`,
			wantPart: "# yaml banner\r\nui:\r\n  theme: dark # inline\r\n",
			schema: map[string]any{
				"file":   "app.yaml",
				"fields": []map[string]any{{"path": "ui.theme", "base": "string"}},
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			target := filepath.Join(dir, tc.file)
			if err := os.WriteFile(target, []byte(tc.orig), 0o600); err != nil {
				t.Fatal(err)
			}
			planPath := writePlanJSON(t, dir, "plan.json", map[string]any{
				"dry_run": true,
				"count":   1,
				"files":   []map[string]any{{"schema": "Config", "file": tc.file, "sha256": witnessSHAHex([]byte(tc.orig))}},
				"schemas": map[string]any{"Config": tc.schema},
				"plan": []map[string]any{
					{"flow": "f", "schema": "Config", "file": tc.file, "op": "set", "key": tc.key, "allow": []string{tc.key}, "old": tc.oldJSON, "new": tc.newJSON},
				},
			})
			rbPath := filepath.Join(dir, "rollback.json")
			if _, err := applyPlanWithOptions(planPath, applyOptions{BaseDir: dir, AllowNoPolicy: true, RollbackOut: rbPath}); err != nil {
				t.Fatalf("apply %s: %v", tc.name, err)
			}
			after, err := os.ReadFile(target)
			if err != nil {
				t.Fatal(err)
			}
			if string(after) != tc.wantPart {
				t.Fatalf("after apply = %q, want %q", string(after), tc.wantPart)
			}
			if _, err := applyPlanWithOptions(rbPath, applyOptions{BaseDir: dir, AllowNoPolicy: true}); err != nil {
				t.Fatalf("rollback %s: %v", tc.name, err)
			}
			restored, err := os.ReadFile(target)
			if err != nil {
				t.Fatal(err)
			}
			if string(restored) != tc.orig {
				t.Fatalf("after rollback = %q, want %q", string(restored), tc.orig)
			}
		})
	}
}
