package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue8BaselinePolicyMonotonicLock(t *testing.T) {
	dir := t.TempDir()
	dataPath := filepath.Join(dir, "cfg.json")
	origData := "{\n  \"port\": 8080\n}\n"
	if err := os.WriteFile(dataPath, []byte(origData), 0644); err != nil {
		t.Fatal(err)
	}
	planPath := filepath.Join(dir, "plan.json")
	planJSON := `{
  "dry_run": true,
  "count": 1,
  "files": [
    {"schema": "Cfg", "file": "cfg.json"}
  ],
  "schemas": {
    "Cfg": {
      "file": "cfg.json",
      "fields": [
        {
          "path": "port",
          "base": "int",
          "constraints": [{"kind": "range", "min_int": 1, "max_int": 65535}]
        }
      ]
    }
  },
  "plan": [
    {
      "flow": "setPort",
      "schema": "Cfg",
      "file": "cfg.json",
      "op": "set",
      "key": "port",
      "new": 9090,
      "origin": "test.ire:1"
    }
  ]
}`
	if err := os.WriteFile(planPath, []byte(planJSON), 0644); err != nil {
		t.Fatal(err)
	}

	basePolPath := filepath.Join(dir, "base.policy.json")
	basePolJSON := `{
  "policy_version": 2,
  "deterministic": true,
  "allowed_files": ["cfg.json"],
  "allowed_extern_packages": ["strings"],
  "allowed_writes": {"Cfg": ["port"]},
  "flow_writes": {"setPort": ["Cfg.port"]},
  "required_tags": ["Approved"],
  "flow_required_tags": {"setPort": ["Approved"]},
  "invariants": [{"name": "PortPos", "expr": "new(Cfg.port) >= 1", "schemas": ["Cfg"]}],
  "schemas": {
    "Cfg": {
      "file": "cfg.json",
      "fields": [
        {
          "path": "port",
          "base": "int",
          "constraints": [{"kind": "range", "min_int": 1, "max_int": 65535}]
        }
      ]
    }
  }
}`
	if err := os.WriteFile(basePolPath, []byte(basePolJSON), 0644); err != nil {
		t.Fatal(err)
	}

	writePol := func(name, body string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(body), 0644); err != nil {
			t.Fatal(err)
		}
		return p
	}

	cases := []struct {
		name      string
		pol       string
		wantSubstr string
	}{
		{
			name:       "deterministic_relaxed",
			wantSubstr: "deterministic",
			pol:        strings.Replace(basePolJSON, `"deterministic": true`, `"deterministic": false`, 1),
		},
		{
			name:       "allowed_files_expanded",
			wantSubstr: "allowed_files",
			pol:        strings.Replace(basePolJSON, `"allowed_files": ["cfg.json"]`, `"allowed_files": ["cfg.json", "secret.json"]`, 1),
		},
		{
			name:       "extern_pkg_added",
			wantSubstr: "allowed_extern_packages",
			pol:        strings.Replace(basePolJSON, `"allowed_extern_packages": ["strings"]`, `"allowed_extern_packages": ["strings", "os/exec"]`, 1),
		},
		{
			name:       "flow_writes_expanded",
			wantSubstr: "flow_writes",
			pol:        strings.Replace(basePolJSON, `"flow_writes": {"setPort": ["Cfg.port"]}`, `"flow_writes": {"setPort": ["Cfg.port", "Cfg.admin"]}`, 1),
		},
		{
			name:       "required_tag_removed",
			wantSubstr: "required_tags",
			pol:        strings.Replace(basePolJSON, `"required_tags": ["Approved"]`, `"required_tags": []`, 1),
		},
		{
			name:       "invariant_removed",
			wantSubstr: "invariants",
			pol:        strings.Replace(basePolJSON, `"invariants": [{"name": "PortPos", "expr": "new(Cfg.port) >= 1", "schemas": ["Cfg"]}]`, `"invariants": []`, 1),
		},
		{
			name:       "schema_range_widened",
			wantSubstr: "widened",
			pol:        strings.Replace(basePolJSON, `"max_int": 65535`, `"max_int": 70000`, 1),
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			curPolPath := writePol(tc.name+".policy.json", tc.pol)
			_, err := applyPlanWithOptions(planPath, applyOptions{
				BaseDir:            dir,
				PolicyPath:         curPolPath,
				BaselinePolicyPath: basePolPath,
				CheckOnly:          true,
			})
			if err == nil {
				t.Fatalf("%s: expected baseline policy rejection, got nil", tc.name)
			}
			if !strings.Contains(err.Error(), tc.wantSubstr) {
				t.Fatalf("%s: expected error containing %q, got %v", tc.name, tc.wantSubstr, err)
			}
		})
	}

	// Ensure original file was never mutated.
	after, _ := os.ReadFile(dataPath)
	if string(after) != origData {
		t.Fatalf("expected cfg.json untouched, got %q", string(after))
	}

	// Same policy passes baseline check (with --check-only).
	if _, err := applyPlanWithOptions(planPath, applyOptions{
		BaseDir:            dir,
		PolicyPath:         basePolPath,
		BaselinePolicyPath: basePolPath,
		CheckOnly:          true,
	}); err != nil {
		// Note: witness verification may complain about plan lacking witnesses; ensure it's NOT a baseline violation.
		if strings.Contains(err.Error(), "baseline policy") {
			t.Fatalf("unexpected baseline policy violation for identical policy: %v", err)
		}
	}
}
