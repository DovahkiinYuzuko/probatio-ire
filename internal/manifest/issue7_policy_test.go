package manifest_test

import (
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/parser"
)

func TestIssue7ManifestInvariantsAndPolicyV2(t *testing.T) {
	src := `
const MAX_STEP = 25

schema Flags @ "flags.json" {
  freeze: bool
  rollout: int
}

tag GateChecked proves (Flags.freeze == false)
tag OneShotApproval

invariant BoundedStep (
  new(Flags.rollout) <= old(Flags.rollout) + MAX_STEP
)

flow checkGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateChecked
{
  let _ = Flags.freeze.get()?
  return Ok(unit())
}

flow getApproval() produces OneShotApproval {
  return
}

flow applyRollout(next: int)
  write Flags.rollout
  requires GateChecked
  consumes OneShotApproval
{
  emit Flags.rollout.set(next)
}

flow main() -> Result<Unit, Error>
  read Flags.freeze
  write Flags.rollout
{
  checkGate()?
  getApproval()
  applyRollout(20)
  return Ok(unit())
}
`
	f, pds := parser.ParseSource("app.ire", src)
	if len(pds) > 0 {
		t.Fatalf("parse failed: %+v", pds)
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cds) > 0 {
		t.Fatalf("check failed: %+v", cds)
	}
	m := manifest.Build(cp)
	if len(m.Invariants) != 1 || m.Invariants[0].Name != "BoundedStep" || !strings.Contains(m.Invariants[0].Expr, "+ 25") {
		t.Fatalf("unexpected manifest invariants: %+v", m.Invariants)
	}

	// JSON round-trip via LoadJSON.
	raw, err := manifest.FormatJSON(m)
	if err != nil {
		t.Fatal(err)
	}
	mp := filepath.Join(t.TempDir(), "manifest.json")
	if err := os.WriteFile(mp, raw, 0o600); err != nil {
		t.Fatal(err)
	}
	reloaded, err := manifest.LoadJSON(mp)
	if err != nil {
		t.Fatalf("LoadJSON round-trip failed: %v", err)
	}
	if !reflect.DeepEqual(reloaded.Invariants, m.Invariants) {
		t.Fatalf("reloaded invariants = %+v, want %+v", reloaded.Invariants, m.Invariants)
	}

	// FormatText includes invariants section.
	txt := manifest.FormatText(m)
	if !strings.Contains(txt, "Invariants:") || !strings.Contains(txt, "BoundedStep") {
		t.Fatalf("expected FormatText to include invariants section, got:\n%s", txt)
	}

	// Manifest Diff flags removed/changed invariants as HIGH and added as LOW.
	m2 := *reloaded
	m2.Invariants = nil
	diffs := manifest.Diff(reloaded, &m2)
	foundRemoved := false
	for _, d := range diffs {
		if d.Kind == "invariant_removed" && d.Risk == "HIGH" && d.Symbol == "BoundedStep" {
			foundRemoved = true
		}
	}
	if !foundRemoved {
		t.Fatalf("expected HIGH invariant_removed diff, got %+v", diffs)
	}
	diffsAdded := manifest.Diff(&m2, reloaded)
	foundAdded := false
	for _, d := range diffsAdded {
		if d.Kind == "invariant_added" && d.Risk == "LOW" && d.Symbol == "BoundedStep" {
			foundAdded = true
		}
	}
	if !foundAdded {
		t.Fatalf("expected LOW invariant_added diff, got %+v", diffsAdded)
	}
	m3 := *reloaded
	m3.Invariants = []manifest.InvariantEntry{{
		Name:    "BoundedStep",
		Expr:    "new(Flags.rollout) <= old(Flags.rollout) + 50",
		Schemas: []string{"Flags"},
	}}
	diffsChanged := manifest.Diff(reloaded, &m3)
	foundChanged := false
	for _, d := range diffsChanged {
		if d.Kind == "invariant_changed" && d.Risk == "HIGH" && d.Symbol == "BoundedStep" {
			foundChanged = true
		}
	}
	if !foundChanged {
		t.Fatalf("expected HIGH invariant_changed diff, got %+v", diffsChanged)
	}

	// Policy v2 includes policy_version=2, flow_required_tags, flow_consumed_tags, invariants.
	pol := manifest.BuildPolicyWithProgram(m, cp)
	if pol.PolicyVersion != 2 {
		t.Fatalf("PolicyVersion = %d, want 2", pol.PolicyVersion)
	}
	if len(pol.FlowRequiredTags) != 1 || !reflect.DeepEqual(pol.FlowRequiredTags["applyRollout"], []string{"GateChecked"}) {
		t.Fatalf("FlowRequiredTags = %v, want only applyRollout:[GateChecked]", pol.FlowRequiredTags)
	}
	if len(pol.FlowConsumedTags) != 1 || !reflect.DeepEqual(pol.FlowConsumedTags["applyRollout"], []string{"OneShotApproval"}) {
		t.Fatalf("FlowConsumedTags = %v, want only applyRollout:[OneShotApproval]", pol.FlowConsumedTags)
	}
	if len(pol.Invariants) != 1 || pol.Invariants[0].Name != "BoundedStep" {
		t.Fatalf("Policy.Invariants = %+v", pol.Invariants)
	}
}
