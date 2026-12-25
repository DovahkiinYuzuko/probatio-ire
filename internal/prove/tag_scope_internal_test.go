package prove

import (
	"slices"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func TestApplyFlowTransitionScopedUnder(t *testing.T) {
	src := `
schema Flags @ "flags.json" {
  awake: bool
}
tag Awake
tag PowerOn
tag HasSnack scoped under Awake
tag SnackWarm scoped under HasSnack, PowerOn
tag AuditLogged

flow wake() -> Result<Unit, Error> read Flags.awake produces Awake {
  let _ = Flags.awake.get()?
  return Ok(unit())
}
flow grab() requires Awake produces HasSnack {}
flow warm() requires HasSnack, PowerOn produces SnackWarm {}
flow sleep() consumes Awake {}
flow flipAwake() -> Result<Unit, Error> write Flags.awake {
  emit Flags.awake.set(false)
  return Ok(unit())
}
flow rewakeWithSnack() consumes Awake produces Awake, HasSnack {}
`
	f, pdiags := parser.ParseSource("scope_transition.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %v", cdiags)
	}
	pm := buildProtocolModel(cp)

	start := map[string]bool{
		"Awake":       true,
		"PowerOn":     true,
		"HasSnack":    true,
		"SnackWarm":   true,
		"AuditLogged": true,
	}

	// consumes Awake clears HasSnack and SnackWarm, preserves PowerOn and AuditLogged.
	afterSleep, _ := pm.applyFlowTransition(start, cp.Funcs["sleep"])
	gotSleep := pm.baseNamesOf(afterSleep)
	if !slices.Equal(gotSleep, []string{"AuditLogged", "PowerOn"}) {
		t.Fatalf("after sleep: got %v, want [AuditLogged PowerOn]", gotSleep)
	}

	// write Flags.awake invalidates Awake and cascades to HasSnack and SnackWarm.
	afterFlip, invFlip := pm.applyFlowTransition(start, cp.Funcs["flipAwake"])
	gotFlip := pm.baseNamesOf(afterFlip)
	if !slices.Equal(gotFlip, []string{"AuditLogged", "PowerOn"}) {
		t.Fatalf("after flipAwake: got %v, want [AuditLogged PowerOn]", gotFlip)
	}
	if !slices.Equal(invFlip, []string{"Awake", "HasSnack", "SnackWarm"}) {
		t.Fatalf("flipAwake invalidated: got %v, want [Awake HasSnack SnackWarm]", invFlip)
	}

	// same-flow re-issue clears old SnackWarm, keeps new Awake and HasSnack.
	afterRewake, _ := pm.applyFlowTransition(start, cp.Funcs["rewakeWithSnack"])
	gotRewake := pm.baseNamesOf(afterRewake)
	if !slices.Equal(gotRewake, []string{"AuditLogged", "Awake", "HasSnack", "PowerOn"}) {
		t.Fatalf("after rewakeWithSnack: got %v, want [AuditLogged Awake HasSnack PowerOn]", gotRewake)
	}

	// Synthesize with write-capable flow must also respect cascade.
	res := Synthesize(cp, "warm", []string{"Awake", "PowerOn", "HasSnack"}, Options{})
	if !res.Reachable || len(res.Steps) != 1 || res.Steps[0].Flow != "warm" {
		t.Fatalf("expected direct warm() plan, got %+v", res)
	}
}
