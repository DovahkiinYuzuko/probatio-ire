package manifest_test

import (
	"encoding/json"
	"strings"
	"testing"

	"probatio-ire/internal/manifest"
)

func TestIssue3Float64IntegerBoundsInToolsSchemaAndDiff(t *testing.T) {
	cp := checkProgram(t, `
type IntBoundedFloat = float64 where 1..10
flow adjust(r: IntBoundedFloat) -> Unit {
  return unit()
}
`)
	doc := manifest.BuildToolsSchema(manifest.Build(cp), cp)
	if len(doc.Tools) != 1 {
		t.Fatalf("expected 1 tool, got %d", len(doc.Tools))
	}
	props := doc.Tools[0].InputSchema["properties"].(map[string]any)
	rSchema := props["r"].(map[string]any)
	if rSchema["type"] != "number" {
		t.Fatalf("expected number schema, got %+v", rSchema)
	}
	if got := rSchema["minimum"]; got != float64(1) {
		t.Fatalf("expected minimum=1, got %#v", got)
	}
	if got := rSchema["maximum"]; got != float64(10) {
		t.Fatalf("expected maximum=10, got %#v", got)
	}

	// Widening: float64 where -2.0..2.0 -> float64 where -10..10 must be HIGH constraint_widened.
	mSmallFlt := buildManifest(t, `type R = float64 where -2.0..2.0`)
	mWideInt := buildManifest(t, `type R = float64 where -10..10`)
	widenDiff := manifest.Diff(mSmallFlt, mWideInt)
	if !hasDiff(widenDiff, "constraint_widened", "R", "HIGH") {
		t.Fatalf("expected HIGH constraint_widened for -2.0..2.0 -> -10..10, got %+v", widenDiff)
	}

	// Narrowing: float64 where 1..10 -> float64 where 2.0..5.0 must be LOW constraint_narrowed.
	mWideInt2 := buildManifest(t, `type R = float64 where 1..10`)
	mNarrowFlt := buildManifest(t, `type R = float64 where 2.0..5.0`)
	narrowDiff := manifest.Diff(mWideInt2, mNarrowFlt)
	if !hasDiff(narrowDiff, "constraint_narrowed", "R", "LOW") {
		t.Fatalf("expected LOW constraint_narrowed for 1..10 -> 2.0..5.0, got %+v", narrowDiff)
	}
}

func TestIssue3OpaqueTypesAndExternFieldsDiff(t *testing.T) {
	oldM := &manifest.Manifest{
		Version: 1,
		OpaqueTypes: []manifest.OpaqueTypeEntry{
			{Name: "Handle", GoPkg: "pkg/a", GoType: "Client", IsPointer: true},
			{Name: "Removed", GoPkg: "pkg/r", GoType: "Old", IsPointer: false},
		},
		Externs: []manifest.ExternEntry{
			{
				Name:         "callExt",
				Pure:         true,
				GoPkg:        "pkg/x",
				GoSymbol:     "Do",
				Params:       []string{"int"},
				ParamGoTypes: []string{"int32"},
				Return:       "int",
				ReturnGoType: "int32",
				Lift:         "",
			},
		},
	}
	curM := &manifest.Manifest{
		Version: 1,
		OpaqueTypes: []manifest.OpaqueTypeEntry{
			{Name: "Handle", GoPkg: "pkg/a", GoType: "Client", IsPointer: false},
			{Name: "Added", GoPkg: "pkg/b", GoType: "Conn", IsPointer: true},
		},
		Externs: []manifest.ExternEntry{
			{
				Name:         "callExt",
				Pure:         true,
				GoPkg:        "pkg/x",
				GoSymbol:     "Do",
				Params:       []string{"int"},
				ParamGoTypes: []string{"int64"},
				Return:       "int",
				ReturnGoType: "int64",
				Lift:         "error",
			},
		},
	}

	diff := manifest.Diff(oldM, curM)
	checks := []struct{ kind, symbol, risk string }{
		{"opaque_type_changed", "Handle", "HIGH"},
		{"opaque_type_removed", "Removed", "MEDIUM"},
		{"opaque_type_added", "Added", "MEDIUM"},
		{"extern_param_go_types_changed", "callExt", "HIGH"},
		{"extern_return_go_type_changed", "callExt", "HIGH"},
		{"extern_lift_changed", "callExt", "HIGH"},
	}
	for _, c := range checks {
		if !hasDiff(diff, c.kind, c.symbol, c.risk) {
			t.Errorf("missing diff %+v in %+v", c, diff)
		}
	}
}

func TestIssue3AgentToolsRequiredNotNullAndIntersectionAndTuples(t *testing.T) {
	src := `
type FlagName = "dark_ui" | "new_checkout"
type Percent = int where 0..100

tag ApprovedA(target: string)
tag ApprovedB(target: string)
tag RolloutApproved(flag: FlagName, next: Percent)

flow ping(note: string?) -> Result<Unit, Error> {
  return Ok(unit())
}

flow deploy(target: string) -> Result<Unit, Error>
  requires ApprovedA(target), ApprovedB(target)
{
  return Ok(unit())
}

flow commitRollout(flag: FlagName, next: Percent) -> Result<Unit, Error>
  requires RolloutApproved(flag, next)
{
  return Ok(unit())
}
`
	cp := checkProgram(t, src)
	m := manifest.Build(cp)

	// 1. Optional-only / zero-required flow must emit "required": [] (never null).
	proj0 := manifest.ProjectAgentTools(m, cp, nil, nil)
	raw0, err := manifest.FormatAgentProjectionJSON(proj0)
	if err != nil {
		t.Fatalf("FormatAgentProjectionJSON: %v", err)
	}
	if strings.Contains(string(raw0), `"required": null`) {
		t.Fatalf("expected non-null required array, got:\n%s", string(raw0))
	}
	if !strings.Contains(string(raw0), `"required": []`) {
		t.Fatalf("expected empty required array [], got:\n%s", string(raw0))
	}

	// 2. Multi-tag same param uses intersection, not union.
	allowed, tool, _, err := manifest.CheckAgentCall(m, cp, "deploy", nil, []manifest.BoundTagInput{
		{Tag: "ApprovedA", Values: map[string]string{"target": "v1"}},
		{Tag: "ApprovedA", Values: map[string]string{"target": "v2"}},
		{Tag: "ApprovedB", Values: map[string]string{"target": "v2"}},
		{Tag: "ApprovedB", Values: map[string]string{"target": "v3"}},
	})
	if err != nil || !allowed || tool == nil {
		t.Fatalf("expected deploy allowed with common value v2, allowed=%v err=%v", allowed, err)
	}
	targetProp := tool.InputSchema["properties"].(map[string]any)["target"].(map[string]any)
	if targetProp["const"] != "v2" {
		t.Fatalf("expected intersected const=v2, got %+v", targetProp)
	}

	// 3. Disjoint multi-tag bindings block the tool instead of allowing union.
	allowedBad, _, blockedBad, err := manifest.CheckAgentCall(m, cp, "deploy", nil, []manifest.BoundTagInput{
		{Tag: "ApprovedA", Values: map[string]string{"target": "v1"}},
		{Tag: "ApprovedB", Values: map[string]string{"target": "v2"}},
	})
	if err != nil || allowedBad || blockedBad == nil {
		t.Fatalf("expected disjoint bindings to block deploy, got allowed=%v blocked=%+v err=%v", allowedBad, blockedBad, err)
	}

	// 4. Multi-arg tag bindings must emit tuple constraints (anyOf) and forbid cross-product.
	allowedR, toolR, blockedR, err := manifest.CheckAgentCall(m, cp, "commitRollout", nil, []manifest.BoundTagInput{
		{Tag: "RolloutApproved", Values: map[string]string{"flag": "dark_ui", "next": "100"}},
		{Tag: "RolloutApproved", Values: map[string]string{"flag": "new_checkout", "next": "25"}},
	})
	if err != nil || !allowedR || toolR == nil || blockedR != nil {
		t.Fatalf("expected commitRollout allowed, got allowed=%v blocked=%+v err=%v", allowedR, blockedR, err)
	}
	rawR, err := json.Marshal(toolR.InputSchema)
	if err != nil {
		t.Fatal(err)
	}
	anyOf, ok := toolR.InputSchema["anyOf"].([]any)
	if !ok || len(anyOf) != 2 {
		t.Fatalf("expected 2-branch anyOf tuple constraint on InputSchema, got %s", string(rawR))
	}
	if len(toolR.XProbatio.PinnedTuples) != 2 {
		t.Fatalf("expected 2 PinnedTuples, got %+v", toolR.XProbatio.PinnedTuples)
	}
}
