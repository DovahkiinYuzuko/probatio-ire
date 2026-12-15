package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func shaHex(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

func TestNoInternalImports(t *testing.T) {
	out, err := exec.Command("go", "list", "-f", "{{.Imports}}", ".").CombinedOutput()
	if err != nil {
		t.Fatalf("go list failed: %v\n%s", err, out)
	}
	if strings.Contains(string(out), "probatio-ire/internal/") {
		t.Fatalf("cmd/probatio-apply must not import internal packages, got: %s", out)
	}
}

func TestApplyPlanValidationAndAtomicity(t *testing.T) {
	newWorkspace := func(t *testing.T) (string, string, string) {
		t.Helper()
		dir := t.TempDir()
		cfg := "{\n  \"theme\": \"light\",\n  \"big_id\": 9007199254740993,\n  \"note\": \"keep\",\n  \"secret\": \"s\"\n}\n"
		cfgPath := filepath.Join(dir, "config.json")
		if err := os.WriteFile(cfgPath, []byte(cfg), 0644); err != nil {
			t.Fatal(err)
		}
		return dir, cfgPath, shaHex([]byte(cfg))
	}

	makePlan := func(sha, allow, op, key, newField string) string {
		newPart := ""
		if newField != "" {
			newPart = fmt.Sprintf(`, "new": %q`, newField)
		}
		return fmt.Sprintf(`{
  "version": 2,
  "dry_run": true,
  "count": 1,
  "files": [
    {"schema": "Config", "file": "config.json", "sha256": %q}
  ],
  "schemas": {
    "Config": {
      "file": "config.json",
      "fields": [
        {"path": "theme", "base": "string", "is_union": true, "string_literals": ["light", "dark"]},
        {"path": "note", "base": "string", "optional": true}
      ]
    }
  },
  "plan": [
    {"flow": "main", "schema": "Config", "file": "config.json", "op": %q, "key": %q, "allow": %s%s, "origin": "app.ire:1"}
  ]
}`, sha, op, key, allow, newPart)
	}

	t.Run("check_only_and_apply_preserves_raw_bytes", func(t *testing.T) {
		dir, cfgPath, sha := newWorkspace(t)
		planPath := filepath.Join(dir, "plan.json")
		_ = os.WriteFile(planPath, []byte(makePlan(sha, `["theme"]`, "set", "theme", `"dark"`)), 0644)

		res, err := applyPlanFile(planPath, dir, "", true)
		if err != nil || !res.OK || !res.CheckOnly || res.Applied != 1 {
			t.Fatalf("check-only failed: err=%v res=%+v", err, res)
		}
		before, _ := os.ReadFile(cfgPath)
		if !strings.Contains(string(before), `"theme": "light"`) {
			t.Fatalf("check-only mutated file")
		}

		res, err = applyPlanFile(planPath, dir, "", false)
		if err != nil || !res.OK || res.Applied != 1 {
			t.Fatalf("apply failed: err=%v res=%+v", err, res)
		}
		after, _ := os.ReadFile(cfgPath)
		if !strings.Contains(string(after), `"theme": "dark"`) || !strings.Contains(string(after), `9007199254740993`) {
			t.Fatalf("unexpected updated config:\n%s", after)
		}
	})

	t.Run("delete_optional_key", func(t *testing.T) {
		dir, cfgPath, sha := newWorkspace(t)
		planPath := filepath.Join(dir, "del.json")
		_ = os.WriteFile(planPath, []byte(makePlan(sha, `["note"]`, "delete", "note", "")), 0644)
		if _, err := applyPlanFile(planPath, dir, "", false); err != nil {
			t.Fatalf("delete failed: %v", err)
		}
		after, _ := os.ReadFile(cfgPath)
		if strings.Contains(string(after), `"note"`) || !strings.Contains(string(after), `"secret": "s"`) {
			t.Fatalf("unexpected after delete:\n%s", after)
		}
	})

	t.Run("rejects_sha_conflict_allowlist_schema_and_policy", func(t *testing.T) {
		dir, cfgPath, sha := newWorkspace(t)
		orig, _ := os.ReadFile(cfgPath)
		polPath := filepath.Join(dir, "policy.json")
		_ = os.WriteFile(polPath, []byte(`{"version": 1, "allowed_files": ["other.json"], "allowed_extern_packages": []}`), 0644)

		cases := []struct {
			name   string
			plan   string
			policy string
			want   string
		}{
			{"sha_mismatch", makePlan(strings.Repeat("0", 64), `["theme"]`, "set", "theme", `"dark"`), "", "conflict"},
			{"outside_allowlist", makePlan(sha, `["theme"]`, "set", "secret", `"hacked"`), "", "outside allowlist"},
			{"empty_allowlist", makePlan(sha, `[]`, "set", "theme", `"dark"`), "", "non-empty allowlist"},
			{"schema_union_violation", makePlan(sha, `["theme"]`, "set", "theme", `"neon"`), "", "schema validation failed"},
			{"delete_required_field", makePlan(sha, `["theme"]`, "delete", "theme", ""), "", "missing required field"},
			{"duplicate_key_in_plan", `{"version":2,"version":2,"dry_run":true,"count":0,"files":[],"schemas":{},"plan":[]}`, "", "duplicate"},
			{"policy_denied_file", makePlan(sha, `["theme"]`, "set", "theme", `"dark"`), polPath, "policy denied file"},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				pp := filepath.Join(dir, tc.name+".json")
				_ = os.WriteFile(pp, []byte(tc.plan), 0644)
				_, err := applyPlanFile(pp, dir, tc.policy, false)
				if err == nil || !strings.Contains(err.Error(), tc.want) {
					t.Fatalf("case %s: expected error containing %q, got %v", tc.name, tc.want, err)
				}
				cur, _ := os.ReadFile(cfgPath)
				if string(cur) != string(orig) {
					t.Fatalf("case %s: file modified despite rejection", tc.name)
				}
			})
		}
	})
}
