package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue7ManifestInvariantsDecode(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	baseHead := `{
  "version": 1,
  "types": [],
  "structs": [],
  "schemas": [],
  "tags": [],
  "externs": [],
  "funcs": []`

	validPath := filepath.Join(dir, "valid.json")
	validJSON := baseHead + `,
  "invariants": [
    {"name": "BoundedStep", "expr": "new(Flags.rollout) <= old(Flags.rollout) + 25", "schemas": ["Flags"]}
  ]
}
`
	if err := os.WriteFile(validPath, []byte(validJSON), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := loadManifestStrict(validPath); err != nil {
		t.Fatalf("loadManifestStrict valid invariants failed: %v", err)
	}

	badCases := []struct {
		name string
		frag string
		want string
	}{
		{"not_array", `"invariants": {}`, "expected array"},
		{"elem_not_object", `"invariants": [1]`, "expected object"},
		{"unknown_key", `"invariants": [{"name": "A", "expr": "true", "extra": 1}]`, "unknown"},
		{"missing_name", `"invariants": [{"expr": "true"}]`, "name"},
		{"missing_expr", `"invariants": [{"name": "A"}]`, "expr"},
		{"bad_schemas", `"invariants": [{"name": "A", "expr": "true", "schemas": "Flags"}]`, "schemas"},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(dir, tc.name+".json")
			if err := os.WriteFile(p, []byte(baseHead+",\n  "+tc.frag+"\n}\n"), 0o600); err != nil {
				t.Fatal(err)
			}
			_, err := loadManifestStrict(p)
			if err == nil || !strings.Contains(strings.ToLower(err.Error()), strings.ToLower(tc.want)) {
				t.Fatalf("loadManifestStrict(%s) err=%v, want substring %q", tc.name, err, tc.want)
			}
		})
	}
}
