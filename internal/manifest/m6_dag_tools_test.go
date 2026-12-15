package manifest_test

import (
	"encoding/json"
	"strings"
	"testing"

	"probatio-ire/internal/manifest"
)

func TestBuildDAGInvalidationAndCycles(t *testing.T) {
	acyclicSrc := `
schema Flags @ "flags.json" {
  freeze: bool
  pct: int
}

tag GateChecked
tag Applied

flow checkGate() -> Result<Unit, Error> read Flags.freeze produces GateChecked {
  let _f = Flags.freeze.get()?
  return Ok(Unit)
}

flow setFreeze(v: bool) -> Result<Unit, Error> write Flags.freeze {
  emit Flags.freeze.set(v)
  return Ok(Unit)
}

flow applyRollout() -> Result<Unit, Error> consumes GateChecked write Flags.pct produces Applied {
  emit Flags.pct.set(10)
  return Ok(Unit)
}
`
	m := buildManifest(t, acyclicSrc)
	d := manifest.BuildDAG(m)
	if d.HasCycles || len(d.Cycles) != 0 {
		t.Fatalf("expected acyclic tag DAG, got cycles: %+v", d.Cycles)
	}
	hasEdge := func(from, to, kind string) bool {
		for _, e := range d.Edges {
			if e.From == from && e.To == to && e.Kind == kind {
				return true
			}
		}
		return false
	}
	if !hasEdge("schema:Flags", "flow:checkGate", "reads") {
		t.Fatalf("missing reads edge: %+v", d.Edges)
	}
	if !hasEdge("flow:checkGate", "tag:GateChecked", "produces") {
		t.Fatalf("missing produces edge: %+v", d.Edges)
	}
	if !hasEdge("tag:GateChecked", "flow:applyRollout", "consumes") {
		t.Fatalf("missing consumes edge: %+v", d.Edges)
	}
	if !hasEdge("flow:setFreeze", "tag:GateChecked", "invalidates") {
		t.Fatalf("missing invalidates edge from setFreeze to GateChecked: %+v", d.Edges)
	}
	if hasEdge("flow:applyRollout", "tag:GateChecked", "invalidates") {
		t.Fatalf("disjoint write Flags.pct must not invalidate GateChecked (read Flags.freeze)")
	}
	mmd := manifest.FormatDAGMermaid(d)
	if !strings.HasPrefix(mmd, "flowchart LR") || !strings.Contains(mmd, "invalidates: Flags.freeze") {
		t.Fatalf("unexpected mermaid DAG:\n%s", mmd)
	}
	jb, err := manifest.FormatDAGJSON(d)
	if err != nil {
		t.Fatalf("FormatDAGJSON failed: %v", err)
	}
	var round manifest.DAG
	if err := json.Unmarshal(jb, &round); err != nil || len(round.Nodes) != len(d.Nodes) {
		t.Fatalf("invalid DAG JSON: err=%v raw=%s", err, string(jb))
	}

	// Cyclic tag dependency must be detected deterministically.
	cyclicSrc := `
tag X
tag Y

flow makeX() -> Result<Unit, Error> requires Y produces X {
  return Ok(Unit)
}

flow makeY() -> Result<Unit, Error> requires X produces Y {
  return Ok(Unit)
}
`
	dc := manifest.BuildDAG(buildManifest(t, cyclicSrc))
	if !dc.HasCycles || len(dc.Cycles) != 1 {
		t.Fatalf("expected 1 cycle, got has=%v cycles=%+v", dc.HasCycles, dc.Cycles)
	}
	gotCycle := strings.Join(dc.Cycles[0], "->")
	wantCycle := "flow:makeX->tag:X->flow:makeY->tag:Y->flow:makeX"
	if gotCycle != wantCycle {
		t.Fatalf("cycle = %q, want %q", gotCycle, wantCycle)
	}
}

func TestFormatToolsSchemaJSON(t *testing.T) {
	src := `
type Pct = int where 0..100
type Env = "dev" | "prod"
type Ticket = string where len(4..20), prefix("REL-"), pattern("^REL-[0-9]+$")

struct Meta {
  owner: string
  note: string?
}

schema Flags @ "flags.json" {
  freeze: bool
  pct: int
}

tag GateOK proves (Flags.freeze == false)

fn helper(x: int) -> int {
  return x
}

flow rollout(env: Env, pct: Pct, ticket: Ticket, meta: Meta, reason: string?) -> Result<Unit, Error> requires GateOK write Flags.pct {
  emit Flags.pct.set(pct)
  return Ok(Unit)
}

entry flow main() -> Result<Unit, Error> {
  return Ok(Unit)
}
`
	cp := checkProgram(t, src)
	m := manifest.Build(cp)
	raw, err := manifest.FormatToolsSchemaJSON(m, cp)
	if err != nil {
		t.Fatalf("FormatToolsSchemaJSON failed: %v", err)
	}
	var doc map[string]any
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatalf("unmarshal tools schema: %v", err)
	}
	tools := doc["tools"].([]any)
	if len(tools) != 1 {
		t.Fatalf("expected exactly 1 tool (excluding helper fn and main flow), got %d: %s", len(tools), string(raw))
	}
	tool := tools[0].(map[string]any)
	if tool["name"] != "rollout" {
		t.Fatalf("expected tool rollout, got %v", tool["name"])
	}
	in := tool["inputSchema"].(map[string]any)
	if in["additionalProperties"] != false {
		t.Fatalf("expected additionalProperties=false")
	}
	req := in["required"].([]any)
	if len(req) != 4 {
		t.Fatalf("expected 4 required fields (omitting optional reason), got %v", req)
	}
	props := in["properties"].(map[string]any)
	pct := props["pct"].(map[string]any)
	if pct["type"] != "integer" || pct["minimum"].(float64) != 0 || pct["maximum"].(float64) != 100 {
		t.Fatalf("unexpected pct schema: %+v", pct)
	}
	env := props["env"].(map[string]any)
	if len(env["enum"].([]any)) != 2 {
		t.Fatalf("unexpected env enum schema: %+v", env)
	}
	ticket := props["ticket"].(map[string]any)
	if ticket["minLength"].(float64) != 4 || ticket["maxLength"].(float64) != 20 || len(ticket["allOf"].([]any)) != 2 {
		t.Fatalf("unexpected ticket schema: %+v", ticket)
	}
	meta := props["meta"].(map[string]any)
	if meta["additionalProperties"] != false || len(meta["required"].([]any)) != 1 {
		t.Fatalf("unexpected meta struct schema: %+v", meta)
	}
	reason := props["reason"].(map[string]any)
	if len(reason["anyOf"].([]any)) != 2 {
		t.Fatalf("expected nullable anyOf for optional reason, got %+v", reason)
	}
	xp := tool["x-probatio"].(map[string]any)
	tp := xp["tag_proves"].(map[string]any)
	if tp["GateOK"] != "Flags.freeze == false" {
		t.Fatalf("unexpected x-probatio.tag_proves: %+v", tp)
	}
}
