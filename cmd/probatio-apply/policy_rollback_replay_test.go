package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"probatio-ire/runtime/rt"
)

func TestPolicyPinsSchemasAndFlowWrites(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "config.json")
	orig := "{\n  \"theme\": \"light\",\n  \"note\": \"hi\"\n}\n"
	if err := os.WriteFile(cfgPath, []byte(orig), 0644); err != nil {
		t.Fatal(err)
	}
	sha := shaHex([]byte(orig))
	manifestSHA := strings.Repeat("a", 64)

	pinnedPolicy := map[string]any{
		"version":                 1,
		"manifest_sha256":         manifestSHA,
		"deterministic":           true,
		"allowed_files":           []string{"config.json"},
		"allowed_extern_packages": []string{},
		"allowed_writes":          map[string][]string{"Config": {"theme", "note"}},
		"flow_writes": map[string][]string{
			"setTheme": {"Config.theme"},
			"readOnly": {},
		},
		"schemas": map[string]any{
			"Config": map[string]any{
				"file": "config.json",
				"fields": []map[string]any{
					{"path": "theme", "base": "string", "is_union": true, "string_literals": []string{"light", "dark"}},
					{"path": "note", "base": "string", "optional": true},
				},
			},
		},
	}
	writeJSONFile := func(name string, v any) string {
		b, err := json.MarshalIndent(v, "", "  ")
		if err != nil {
			t.Fatal(err)
		}
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, b, 0644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	polPath := writeJSONFile("policy.json", pinnedPolicy)

	basePlan := func() map[string]any {
		return map[string]any{
			"version":         2,
			"dry_run":         true,
			"count":           1,
			"manifest_sha256": manifestSHA,
			"files":           []map[string]string{{"schema": "Config", "file": "config.json", "sha256": sha}},
			"schemas":         pinnedPolicy["schemas"],
			"plan": []map[string]any{
				{"flow": "setTheme", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "allow": []string{"theme"}, "new": `"dark"`, "origin": "app.ire:1"},
			},
		}
	}

	t.Run("rejects_stripped_inline_schema", func(t *testing.T) {
		p := basePlan()
		p["schemas"] = map[string]any{"Config": map[string]any{"file": "config.json", "fields": []any{}}}
		p["plan"].([]map[string]any)[0]["new"] = `"EVIL_UNALLOWED"`
		pp := writeJSONFile("stripped.json", p)
		_, err := applyPlanWithOptions(pp, applyOptions{BaseDir: dir, PolicyPath: polPath})
		if err == nil || !strings.Contains(err.Error(), "schema mismatch") {
			t.Fatalf("expected schema mismatch rejection, got: %v", err)
		}
	})

	t.Run("rejects_policy_without_pinned_schemas", func(t *testing.T) {
		noSchemaPol := writeJSONFile("noschema_pol.json", map[string]any{
			"version":       1,
			"allowed_files": []string{"config.json"},
		})
		pp := writeJSONFile("valid_for_noschema.json", basePlan())
		_, err := applyPlanWithOptions(pp, applyOptions{BaseDir: dir, PolicyPath: noSchemaPol})
		if err == nil || !strings.Contains(err.Error(), "schemas") {
			t.Fatalf("expected fail-closed rejection when policy lacks schemas, got: %v", err)
		}
	})

	t.Run("rejects_cross_flow_write_escalation", func(t *testing.T) {
		p := basePlan()
		p["plan"].([]map[string]any)[0]["key"] = "note"
		p["plan"].([]map[string]any)[0]["allow"] = []string{"note"}
		p["plan"].([]map[string]any)[0]["new"] = `"hijacked"`
		pp := writeJSONFile("crossflow.json", p)
		_, err := applyPlanWithOptions(pp, applyOptions{BaseDir: dir, PolicyPath: polPath})
		if err == nil || !strings.Contains(err.Error(), "policy denied flow") {
			t.Fatalf("expected flow_writes denial, got: %v", err)
		}
	})

	t.Run("rejects_manifest_sha_tamper_or_strip", func(t *testing.T) {
		p := basePlan()
		p["manifest_sha256"] = strings.Repeat("b", 64)
		pp := writeJSONFile("badsha.json", p)
		if _, err := applyPlanWithOptions(pp, applyOptions{BaseDir: dir, PolicyPath: polPath}); err == nil {
			t.Fatalf("expected manifest_sha256 mismatch error")
		}
		delete(p, "manifest_sha256")
		pp2 := writeJSONFile("nosha.json", p)
		if _, err := applyPlanWithOptions(pp2, applyOptions{BaseDir: dir, PolicyPath: polPath}); err == nil {
			t.Fatalf("expected missing manifest_sha256 rejection")
		}
	})

	t.Run("accepts_matching_policy_and_roundtrips_rollback", func(t *testing.T) {
		p := basePlan()
		// Also test creating an optional field in a second flow-less? No, allow Config.note on setTheme via a dedicated policy.
		p2Pol := map[string]any{
			"version":                 1,
			"manifest_sha256":         manifestSHA,
			"deterministic":           true,
			"allowed_files":           []string{"config.json"},
			"allowed_extern_packages": []string{},
			"allowed_writes":          map[string][]string{"Config": {"theme", "note", "extra"}},
			"flow_writes":             map[string][]string{"setTheme": {"Config.theme", "Config.note", "Config.extra"}},
			"schemas": map[string]any{
				"Config": map[string]any{
					"file": "config.json",
					"fields": []map[string]any{
						{"path": "theme", "base": "string", "is_union": true, "string_literals": []string{"light", "dark"}},
						{"path": "note", "base": "string", "optional": true},
						{"path": "extra", "base": "string", "optional": true},
					},
				},
			},
		}
		pol2 := writeJSONFile("pol2.json", p2Pol)
		p["schemas"] = p2Pol["schemas"]
		p["count"] = 3
		p["plan"] = []map[string]any{
			{"flow": "setTheme", "schema": "Config", "file": "config.json", "op": "set", "key": "theme", "allow": []string{"theme"}, "new": `"dark"`, "origin": "app.ire:1"},
			{"flow": "setTheme", "schema": "Config", "file": "config.json", "op": "delete", "key": "note", "allow": []string{"note"}, "origin": "app.ire:2"},
			{"flow": "setTheme", "schema": "Config", "file": "config.json", "op": "set", "key": "extra", "allow": []string{"extra"}, "new": `"added"`, "origin": "app.ire:3"},
		}
		pp := writeJSONFile("forward.json", p)
		rbPath := filepath.Join(dir, "rollback.json")

		if _, err := applyPlanWithOptions(pp, applyOptions{BaseDir: dir, PolicyPath: pol2, CheckOnly: true, RollbackOut: rbPath}); err == nil {
			t.Fatalf("expected error combining --check-only and --rollback-out")
		}
		res, err := applyPlanWithOptions(pp, applyOptions{BaseDir: dir, PolicyPath: pol2, RollbackOut: rbPath})
		if err != nil || !res.OK || res.Applied != 3 || res.RollbackFile != rbPath {
			t.Fatalf("forward apply failed: err=%v res=%+v", err, res)
		}
		mid, _ := os.ReadFile(cfgPath)
		if !bytes.Contains(mid, []byte(`"dark"`)) || bytes.Contains(mid, []byte(`"note"`)) || !bytes.Contains(mid, []byte(`"added"`)) {
			t.Fatalf("unexpected mid state:\n%s", mid)
		}
		// Apply rollback under the same strict policy
		rbRes, err := applyPlanWithOptions(rbPath, applyOptions{BaseDir: dir, PolicyPath: pol2})
		if err != nil || !rbRes.OK || rbRes.Applied != 3 {
			t.Fatalf("rollback apply failed: err=%v res=%+v", err, rbRes)
		}
		restored, _ := os.ReadFile(cfgPath)
		origTree, _ := rt.ParseStrictJSON([]byte(orig))
		restTree, err := rt.ParseStrictJSON(restored)
		if err != nil {
			t.Fatalf("restored JSON invalid: %v", err)
		}
		if string(origTree.FormatPretty()) != string(restTree.FormatPretty()) {
			t.Fatalf("rollback did not restore original state:\ngot:\n%s\nwant:\n%s", restTree.FormatPretty(), origTree.FormatPretty())
		}
	})
}

func TestReplayBinVerificationEndToEnd(t *testing.T) {
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	tmp := t.TempDir()
	ext := ""
	if runtime.GOOS == "windows" {
		ext = ".exe"
	}
	compiler := filepath.Join(tmp, "probatio-ire"+ext)
	if out, err := exec.Command("go", "build", "-o", compiler, filepath.Join(root, "cmd", "probatio-ire")).CombinedOutput(); err != nil {
		t.Fatalf("build compiler: %v\n%s", err, out)
	}
	themeBin := filepath.Join(tmp, "theme_app"+ext)
	if out, err := exec.Command(compiler, "build", filepath.Join(root, "examples", "theme_app"), "-o", themeBin).CombinedOutput(); err != nil {
		t.Fatalf("build theme_app: %v\n%s", err, out)
	}
	polBytes, err := exec.Command(compiler, "manifest", filepath.Join(root, "examples", "theme_app"), "--format", "policy").Output()
	if err != nil {
		t.Fatalf("manifest policy: %v", err)
	}
	work := filepath.Join(tmp, "work")
	if err := os.MkdirAll(work, 0755); err != nil {
		t.Fatal(err)
	}
	cfgSrc, err := os.ReadFile(filepath.Join(root, "examples", "theme_app", "config.json"))
	if err != nil {
		t.Fatal(err)
	}
	cfgPath := filepath.Join(work, "config.json")
	if err := os.WriteFile(cfgPath, cfgSrc, 0644); err != nil {
		t.Fatal(err)
	}
	polPath := filepath.Join(tmp, "policy.json")
	if err := os.WriteFile(polPath, polBytes, 0644); err != nil {
		t.Fatal(err)
	}
	planPath := filepath.Join(tmp, "plan.json")
	cmd := exec.Command(themeBin, "--plan-out", planPath)
	cmd.Dir = work
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("run theme_app --plan-out: %v\n%s", err, out)
	}

	// Non-deterministic policy refuses --replay-bin
	var rawPol map[string]any
	if err := json.Unmarshal(polBytes, &rawPol); err != nil {
		t.Fatal(err)
	}
	rawPol["deterministic"] = false
	nondetBytes, _ := json.Marshal(rawPol)
	nondetPolPath := filepath.Join(tmp, "nondet_policy.json")
	_ = os.WriteFile(nondetPolPath, nondetBytes, 0644)
	if _, err := applyPlanWithOptions(planPath, applyOptions{BaseDir: work, PolicyPath: nondetPolPath, ReplayBin: themeBin, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "non-deterministic") {
		t.Fatalf("expected non-deterministic rejection, got: %v", err)
	}

	// Tampered plan op (even schema-valid!) is rejected by --replay-bin
	rawPlanBytes, _ := os.ReadFile(planPath)
	tampered := strings.Replace(string(rawPlanBytes), `\"dark\"`, `\"light\"`, 1)
	if tampered == string(rawPlanBytes) {
		tampered = strings.Replace(string(rawPlanBytes), `\"light\"`, `\"dark\"`, 1)
	}
	tamperedPath := filepath.Join(tmp, "tampered.json")
	_ = os.WriteFile(tamperedPath, []byte(tampered), 0644)
	if _, err := applyPlanWithOptions(tamperedPath, applyOptions{BaseDir: work, PolicyPath: polPath, ReplayBin: themeBin, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "replay") {
		t.Fatalf("expected replay mismatch rejection, got: %v", err)
	}

	// Genuine plan passes --policy + --replay-bin and writes rollback
	if runtime.GOOS == "windows" {
		binBytes, err := os.ReadFile(themeBin)
		if err != nil {
			t.Fatal(err)
		}
		sum := sha256.Sum256(binBytes)
		binSHA := hex.EncodeToString(sum[:])
		noExtBin := strings.TrimSuffix(themeBin, ".exe")
		resNoExt, err := applyPlanWithOptions(planPath, applyOptions{
			BaseDir:      work,
			PolicyPath:   polPath,
			ReplayBin:    noExtBin,
			ReplaySHA256: binSHA,
			CheckOnly:    true,
		})
		if err != nil || !resNoExt.OK {
			t.Fatalf("expected Windows replay-bin without .exe suffix to pass, got err=%v res=%+v", err, resNoExt)
		}
	}

	rbPath := filepath.Join(tmp, "rb.json")
	res, err := applyPlanWithOptions(planPath, applyOptions{BaseDir: work, PolicyPath: polPath, ReplayBin: themeBin, RollbackOut: rbPath})
	if err != nil || !res.OK {
		t.Fatalf("expected genuine replay apply to pass, got err=%v res=%+v", err, res)
	}
	if _, err := os.Stat(rbPath); err != nil {
		t.Fatalf("expected rollback file written: %v", err)
	}
}

func TestApplyRejectsNonCanonicalPathsAndUndeclaredKeys(t *testing.T) {
	work := t.TempDir()
	sub := filepath.Join(work, "sub")
	if err := os.MkdirAll(sub, 0755); err != nil {
		t.Fatal(err)
	}
	orig := []byte("{\n  \"theme\": \"light\",\n  \"secret\": \"keep\"\n}\n")
	if err := os.WriteFile(filepath.Join(work, "config.json"), orig, 0644); err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(orig)
	sha := hex.EncodeToString(sum[:])

	for _, badPath := range []string{"./config.json", "sub/../config.json", ".//config.json", "sub\\config.json"} {
		planObj := map[string]any{
			"version": 2,
			"dry_run": true,
			"count":   1,
			"files":   []map[string]string{{"schema": "Config", "file": badPath, "sha256": sha}},
			"schemas": map[string]any{"Config": map[string]any{
				"file":   badPath,
				"fields": []map[string]any{{"path": "theme", "base": "string"}},
			}},
			"plan": []map[string]any{{
				"flow": "f", "schema": "Config", "file": badPath, "op": "set",
				"key": "theme", "allow": []string{"theme"}, "new": `"dark"`, "origin": "t.ire:1",
			}},
		}
		raw, _ := json.Marshal(planObj)
		pp := filepath.Join(t.TempDir(), "plan.json")
		_ = os.WriteFile(pp, raw, 0644)
		if _, err := applyPlanWithOptions(pp, applyOptions{BaseDir: work, CheckOnly: true}); err == nil || (!strings.Contains(err.Error(), "canonical") && !strings.Contains(err.Error(), "escapes")) {
			t.Fatalf("expected non-canonical plan path %q rejection, got: %v", badPath, err)
		}
	}

	undeclPlan := map[string]any{
		"version": 2,
		"dry_run": true,
		"count":   1,
		"files":   []map[string]string{{"schema": "Config", "file": "config.json", "sha256": sha}},
		"schemas": map[string]any{"Config": map[string]any{
			"file":   "config.json",
			"fields": []map[string]any{{"path": "theme", "base": "string"}},
		}},
		"plan": []map[string]any{{
			"flow": "f", "schema": "Config", "file": "config.json", "op": "set",
			"key": "secret", "allow": []string{""}, "new": `"pwn"`, "origin": "t.ire:1",
		}},
	}
	raw, _ := json.Marshal(undeclPlan)
	pp := filepath.Join(t.TempDir(), "undecl.json")
	_ = os.WriteFile(pp, raw, 0644)
	if _, err := applyPlanWithOptions(pp, applyOptions{BaseDir: work, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "not declared") {
		t.Fatalf("expected undeclared schema key rejection, got: %v", err)
	}
}