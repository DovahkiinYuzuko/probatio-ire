package manifest_test

import (
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/parser"
)

func loadReleaseGateExample(t *testing.T) (*manifest.Manifest, *checker.CheckedProgram) {
	t.Helper()
	dir := filepath.Join("..", "..", "examples", "release_gate")
	prog, pdiags := parser.ParseTarget(dir)
	if len(pdiags) > 0 {
		t.Fatalf("parse release_gate: %+v", pdiags)
	}
	cp, cdiags := checker.Check(prog)
	if len(cdiags) > 0 {
		t.Fatalf("check release_gate: %+v", cdiags)
	}
	return manifest.Build(cp), cp
}

func TestPolicyNormalizesWindowsSchemaSeparators(t *testing.T) {
	m := &manifest.Manifest{
		Version: 1,
		Schemas: []manifest.SchemaEntry{
			{
				Name: "Config",
				File: `configs\prod\..\flags.json`,
			},
		},
	}
	pol := manifest.BuildPolicy(m)
	if len(pol.AllowedFiles) != 1 || pol.AllowedFiles[0] != "configs/flags.json" {
		t.Fatalf("expected normalized AllowedFiles [configs/flags.json], got %+v", pol.AllowedFiles)
	}
	if got := pol.Schemas["Config"].File; got != "configs/flags.json" {
		t.Fatalf("expected normalized schema file configs/flags.json, got %q", got)
	}
}

func TestProjectAgentToolsReleaseGate(t *testing.T) {
	m, cp := loadReleaseGateExample(t)

	// With no held tags, commitRelease/commitRollback/commitRollout are blocked with shortest paths.
	initial := manifest.ProjectAgentTools(m, cp, nil, nil)
	availNames := map[string]bool{}
	for _, tl := range initial.AvailableTools {
		availNames[tl.Name] = true
	}
	for _, gated := range []string{"commitRelease", "commitRollback", "commitRollout"} {
		if availNames[gated] {
			t.Fatalf("expected %s to be hidden when no tags are held", gated)
		}
	}
	blockedMap := map[string]manifest.BlockedToolEntry{}
	for _, bl := range initial.BlockedTools {
		blockedMap[bl.Name] = bl
	}
	cr, ok := blockedMap["commitRelease"]
	if !ok {
		t.Fatalf("expected commitRelease in blocked_tools, got %+v", initial.BlockedTools)
	}
	if !cr.Reachable || len(cr.ShortestPath) != 3 {
		t.Fatalf("expected commitRelease reachable in 3 gate steps, got reachable=%v steps=%+v", cr.Reachable, cr.ShortestPath)
	}
	if txt := manifest.FormatAgentProjectionText(initial); !strings.Contains(txt, "commitRelease") {
		t.Fatalf("expected formatted text summary to mention commitRelease, got:\n%s", txt)
	}

	// Providing GateChecked, ProdHardened, and VersionVerified(target="1.5.0") reveals commitRelease
	// and pins `next` to const "1.5.0".
	unlocked := manifest.ProjectAgentTools(
		m,
		cp,
		[]string{"GateChecked", "ProdHardened"},
		[]manifest.BoundTagInput{
			{Tag: "VersionVerified", Values: map[string]string{"target": "1.5.0"}},
		},
	)
	allowed, tool, blocked, err := manifest.CheckAgentCall(
		m,
		cp,
		"commitRelease",
		[]string{"GateChecked", "ProdHardened"},
		[]manifest.BoundTagInput{
			{Tag: "VersionVerified", Values: map[string]string{"target": "1.5.0"}},
		},
	)
	if err != nil || !allowed || tool == nil || blocked != nil {
		t.Fatalf("expected commitRelease allowed, got allowed=%v blocked=%+v err=%v", allowed, blocked, err)
	}
	props := tool.InputSchema["properties"].(map[string]any)
	nextSchema := props["next"].(map[string]any)
	if got := nextSchema["const"]; got != "1.5.0" {
		t.Fatalf("expected next.const == \"1.5.0\", got %#v (full schema: %+v)", got, nextSchema)
	}
	if got := tool.XProbatio.PinnedParams["next"]; got != "1.5.0" {
		t.Fatalf("expected x-probatio.pinned_params.next == \"1.5.0\", got %#v", got)
	}
	if _, err := manifest.FormatAgentProjectionJSON(unlocked); err != nil {
		t.Fatalf("FormatAgentProjectionJSON failed: %v", err)
	}

	// Multiple verified values produce a deterministic sorted enum.
	_, multiTool, _, err := manifest.CheckAgentCall(
		m,
		cp,
		"commitRelease",
		[]string{"GateChecked", "ProdHardened"},
		[]manifest.BoundTagInput{
			{Tag: "VersionVerified", Values: map[string]string{"target": "2.0.0"}},
			{Tag: "VersionVerified", Values: map[string]string{"target": "1.5.0"}},
		},
	)
	if err != nil || multiTool == nil {
		t.Fatalf("expected commitRelease allowed with multiple bindings, err=%v", err)
	}
	multiNext := multiTool.InputSchema["properties"].(map[string]any)["next"].(map[string]any)
	enumVals, ok := multiNext["enum"].([]any)
	if !ok || len(enumVals) != 2 || enumVals[0] != "1.5.0" || enumVals[1] != "2.0.0" {
		t.Fatalf("expected sorted enum [1.5.0 2.0.0], got %#v", multiNext["enum"])
	}

	// Unknown flow returns an error.
	if _, _, _, err := manifest.CheckAgentCall(m, cp, "doesNotExist", nil, nil); err == nil {
		t.Fatalf("expected error for unknown flow")
	}
}
