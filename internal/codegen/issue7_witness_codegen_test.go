package codegen_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/testutil"
	"probatio-ire/runtime/rt"
)

func TestIssue7CodegenEmitsWitnessesRefsAndInvariantsAndPassesVerify(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	ireSrc := `
const MAX_STEP = 25

schema Flags @ "flags.json" {
  freeze: bool
  killswitch.payments: bool
  rollout.new_checkout: int
}

tag GateChecked proves (Flags.freeze == false && Flags.killswitch.payments == false)
tag OneShotApproval

invariant KillSwitchZeroRollout (
  new(Flags.killswitch.payments) => new(Flags.rollout.new_checkout) == 0
)

invariant BoundedStep (
  new(Flags.rollout.new_checkout) <= old(Flags.rollout.new_checkout) + MAX_STEP
)

flow ensureGate() -> Result<Unit, Error>
  read Flags.freeze, Flags.killswitch.payments
  produces GateChecked
{
  let f = Flags.freeze.get()?
  let k = Flags.killswitch.payments.get()?
  if f || k {
    return Err(error("blocked"))
  }
  return Ok(unit())
}

flow approveOnce() produces OneShotApproval {
  return
}

flow applyRollout(next: int)
  write Flags.rollout.new_checkout
  requires GateChecked
  consumes OneShotApproval
{
  emit Flags.rollout.new_checkout.set(next)
}

flow main() -> Result<Unit, Error>
  read Flags.freeze, Flags.killswitch.payments
  write Flags.rollout.new_checkout
{
  ensureGate()?
  approveOnce()
  let target = match envArg(0) {
    Some(s) => match s {
      "bad" => 60,
      _ => 35,
    },
    None => 35,
  }
  applyRollout(target)
  return Ok(unit())
}
`
	irePath := filepath.Join(dir, "app.ire")
	if err := os.WriteFile(irePath, []byte(ireSrc), 0o600); err != nil {
		t.Fatal(err)
	}
	flagsPath := filepath.Join(dir, "flags.json")
	origFlags := "{\n  \"freeze\": false,\n  \"killswitch\": {\n    \"payments\": false\n  },\n  \"rollout\": {\n    \"new_checkout\": 10\n  }\n}\n"
	if err := os.WriteFile(flagsPath, []byte(origFlags), 0o600); err != nil {
		t.Fatal(err)
	}

	// 1. Emit module & build binary.
	outDir := filepath.Join(dir, "gen")
	if ds := driver.EmitGoDir(irePath, outDir); len(ds) > 0 {
		t.Fatalf("EmitGoDir failed: %+v", ds)
	}
	binName := "app"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(dir, binName)
	if ds := driver.Build(irePath, binPath); len(ds) > 0 {
		t.Fatalf("Build failed: %+v", ds)
	}

	// 2. Run dry-run --plan-out and verify Plan v2 carries witnesses + witness_refs + proves + scope + consumed.
	planPath := filepath.Join(dir, "plan.json")
	cmd := exec.Command(binPath, "--plan-out", planPath)
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("run --plan-out failed: %v\n%s", err, string(out))
	}
	rawPlan, err := os.ReadFile(planPath)
	if err != nil {
		t.Fatal(err)
	}
	var plan rt.PlanDoc
	if err := json.Unmarshal(rawPlan, &plan); err != nil {
		t.Fatalf("unmarshal plan: %v\n%s", err, string(rawPlan))
	}
	if len(plan.Witnesses) < 2 {
		t.Fatalf("expected >= 2 witnesses in plan, got %+v", plan.Witnesses)
	}
	var foundGate, foundOnce bool
	for _, w := range plan.Witnesses {
		if w.Tag == "GateChecked" {
			foundGate = true
			if w.Scope == "" || !strings.Contains(w.Proves, "Flags.freeze == false") || w.Reads["Flags.freeze"] != "false" {
				t.Fatalf("GateChecked witness missing scope/proves/reads: %+v", w)
			}
		}
		if w.Tag == "OneShotApproval" {
			foundOnce = true
			if !w.Consumed {
				t.Fatalf("expected OneShotApproval witness to be marked consumed: %+v", w)
			}
		}
	}
	if !foundGate || !foundOnce {
		t.Fatalf("missing expected witnesses (gate=%v once=%v): %+v", foundGate, foundOnce, plan.Witnesses)
	}
	if len(plan.Plan) != 1 || len(plan.Plan[0].WitnessRefs) != 2 {
		t.Fatalf("expected plan[0].witness_refs to have 2 refs, got %+v", plan.Plan)
	}

	// 3. Direct live execution must reject 2-state invariant violation without mutating disk.
	badCmd := exec.Command(binPath, "--", "bad")
	badCmd.Dir = dir
	if out, err := badCmd.CombinedOutput(); err == nil {
		t.Fatalf("expected live execution with rollout=60 (+50 > 25) to fail invariant check, got success:\n%s", string(out))
	}
	afterBad, _ := os.ReadFile(flagsPath)
	if string(afterBad) != origFlags {
		t.Fatalf("flags.json was mutated despite invariant violation:\n%s", string(afterBad))
	}

	// 4. Independent probatio-verify must PASS on the generated module.
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(dir, "manifest.json")
	cp, mds := driver.Check(irePath)
	if len(mds) > 0 || cp == nil {
		t.Fatalf("driver.Check for manifest failed: %+v", mds)
	}
	mOut, err := manifest.FormatJSON(manifest.Build(cp))
	if err != nil {
		t.Fatalf("manifest FormatJSON failed: %v", err)
	}
	if err := os.WriteFile(manifestPath, mOut, 0o600); err != nil {
		t.Fatal(err)
	}
	verifyBin := testutil.ToolBinary(t, "probatio-verify")
	vCmd := exec.Command(verifyBin, outDir, manifestPath)
	vCmd.Dir = root
	if vOut, err := vCmd.CombinedOutput(); err != nil {
		t.Fatalf("probatio-verify failed on generated module: %v\n%s", err, string(vOut))
	}
}
