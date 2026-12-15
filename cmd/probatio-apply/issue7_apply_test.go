package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestIssue7PolicyMandatoryVersionBinaryAndRequiredTags(t *testing.T) {
	dir := t.TempDir()
	flagsRaw := []byte("{\n  \"freeze\": false,\n  \"killswitch\": {\n    \"payments\": false\n  },\n  \"rollout\": {\n    \"new_checkout\": 10\n  }\n}\n")
	flagsPath := filepath.Join(dir, "flags.json")
	if err := os.WriteFile(flagsPath, flagsRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	flagsSHA := witnessSHAHex(flagsRaw)

	schemas := map[string]any{
		"Flags": map[string]any{
			"file": "flags.json",
			"fields": []map[string]any{
				{"path": "freeze", "base": "bool"},
				{"path": "killswitch.payments", "base": "bool"},
				{"path": "rollout.new_checkout", "base": "int"},
			},
		},
	}
	makeFlagsPlan := func(ops []map[string]any, witnesses []map[string]any) map[string]any {
		doc := map[string]any{
			"dry_run": true,
			"count":   len(ops),
			"files": []map[string]any{
				{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA},
			},
			"schemas": schemas,
			"plan":    ops,
		}
		if witnesses != nil {
			doc["witnesses"] = witnesses
		}
		return doc
	}
	validOp := map[string]any{
		"flow":         "applyRollout",
		"schema":       "Flags",
		"file":         "flags.json",
		"op":           "set",
		"key":          "rollout.new_checkout",
		"allow":        []string{"rollout.new_checkout"},
		"old":          "10",
		"new":          "35",
		"witness_refs": []string{"w1", "w2"},
	}
	validWitnesses := []map[string]any{
		{
			"id":          "w1",
			"tag":         "GateChecked",
			"flow":        "ensureGate",
			"file_sha256": map[string]string{"flags.json": flagsSHA},
			"reads":       map[string]string{"Flags.freeze": "false", "Flags.killswitch.payments": "false"},
			"proves":      "Flags.freeze == false && Flags.killswitch.payments == false",
			"scope":       "d=0|12:Flags.freeze=0;25:Flags.killswitch.payments=0;",
		},
		{
			"id":       "w2",
			"tag":      "OneShotApproval",
			"flow":     "approveOnce",
			"consumed": true,
		},
	}
	validPlanPath := writePlanJSON(t, dir, "valid_plan.json", makeFlagsPlan([]map[string]any{validOp}, validWitnesses))

	// T10a: Missing --policy without --allow-no-policy must fail closed (both API and CLI entrypoint).
	if _, err := applyPlanWithOptions(validPlanPath, applyOptions{BaseDir: dir, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "--policy") {
		t.Fatalf("expected missing --policy rejection, got %v", err)
	}
	if code := runCLI([]string{"--dir", dir, "--check-only", validPlanPath}); code == 0 {
		t.Fatalf("expected runCLI without --policy to fail closed, got exit 0")
	}
	if code := runCLI([]string{"--dir", dir, "--check-only", "--allow-no-policy", validPlanPath}); code != 0 {
		t.Fatalf("expected runCLI with --allow-no-policy to succeed, got exit %d", code)
	}
	// Explicit --allow-no-policy permits policy-free execution.
	if _, err := applyPlanWithOptions(validPlanPath, applyOptions{BaseDir: dir, CheckOnly: true, AllowNoPolicy: true}); err != nil {
		t.Fatalf("expected --allow-no-policy to pass, got %v", err)
	}

	// T10b: Missing or wrong policy_version must fail closed.
	noVerPol := writePlanJSON(t, dir, "no_ver_pol.json", map[string]any{
		"allowed_files": []string{"flags.json"},
		"schemas":       schemas,
	})
	if _, err := applyPlanWithOptions(validPlanPath, applyOptions{BaseDir: dir, PolicyPath: noVerPol, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "policy_version") {
		t.Fatalf("expected missing policy_version error, got %v", err)
	}
	wrongVerPol := writePlanJSON(t, dir, "wrong_ver_pol.json", map[string]any{
		"policy_version": 1,
		"allowed_files":  []string{"flags.json"},
		"schemas":        schemas,
	})
	if _, err := applyPlanWithOptions(validPlanPath, applyOptions{BaseDir: dir, PolicyPath: wrongVerPol, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "policy_version") {
		t.Fatalf("expected wrong policy_version error, got %v", err)
	}

	// T11a: Policy pinning binary_sha256 must reject missing --replay-bin.
	binPol := writePlanJSON(t, dir, "bin_pol.json", map[string]any{
		"policy_version": 2,
		"binary_sha256":  strings.Repeat("a", 64),
		"allowed_files":  []string{"flags.json"},
		"schemas":        schemas,
	})
	if _, err := applyPlanWithOptions(validPlanPath, applyOptions{BaseDir: dir, PolicyPath: binPol, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "--replay-bin") {
		t.Fatalf("expected --replay-bin required error when policy pins binary_sha256, got %v", err)
	}

	// Strict Policy v2 with flow_required_tags, flow_consumed_tags, required_tags, and 2-state invariants.
	strictPol := writePlanJSON(t, dir, "strict_pol.json", map[string]any{
		"policy_version":     2,
		"allowed_files":      []string{"flags.json"},
		"allowed_writes":     map[string][]string{"Flags": {"freeze", "killswitch.payments", "rollout.new_checkout"}},
		"flow_writes":        map[string][]string{"applyRollout": {"Flags.rollout.new_checkout"}, "flipFreeze": {"Flags.freeze"}, "flipKill": {"Flags.killswitch.payments"}},
		"required_tags":      []string{"GateChecked"},
		"flow_required_tags": map[string][]string{"applyRollout": {"GateChecked"}},
		"flow_consumed_tags": map[string][]string{"applyRollout": {"OneShotApproval"}},
		"invariants": []map[string]any{
			{
				"name":    "KillSwitchZeroRollout",
				"expr":    "new(Flags.killswitch.payments) => new(Flags.rollout.new_checkout) == 0",
				"schemas": []string{"Flags"},
			},
			{
				"name":    "BoundedStep",
				"expr":    "new(Flags.rollout.new_checkout) <= old(Flags.rollout.new_checkout) + 25",
				"schemas": []string{"Flags"},
			},
		},
		"schemas": schemas,
	})

	// T2: Stripped witnesses rejected.
	strippedOp := map[string]any{
		"flow":   "applyRollout",
		"schema": "Flags",
		"file":   "flags.json",
		"op":     "set",
		"key":    "rollout.new_checkout",
		"allow":  []string{"rollout.new_checkout"},
		"old":    "10",
		"new":    "35",
	}
	strippedPlan := writePlanJSON(t, dir, "stripped_plan.json", makeFlagsPlan([]map[string]any{strippedOp}, nil))
	if _, err := applyPlanWithOptions(strippedPlan, applyOptions{BaseDir: dir, PolicyPath: strictPol, CheckOnly: true}); err == nil || !strings.Contains(err.Error(), "GateChecked") {
		t.Fatalf("expected missing required witness tag error, got %v", err)
	}

	// T3: Stale witness with Scope after preceding write in same plan rejected.
	staleScopedPlan := writePlanJSON(t, dir, "stale_scoped.json", makeFlagsPlan(
		[]map[string]any{
			{"flow": "flipFreeze", "schema": "Flags", "file": "flags.json", "op": "set", "key": "freeze", "allow": []string{"freeze"}, "new": "true"},
			validOp,
		},
		validWitnesses,
	))
	if _, err := applyPlanWithOptions(staleScopedPlan, applyOptions{BaseDir: dir, PolicyPath: strictPol, CheckOnly: true}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "stale") {
		t.Fatalf("expected stale scoped witness error, got %v", err)
	}

	// T4: Stale witness WITHOUT Scope after preceding write in same plan rejected.
	unscopedWitnesses := []map[string]any{
		{
			"id":          "w1",
			"tag":         "GateChecked",
			"flow":        "ensureGate",
			"file_sha256": map[string]string{"flags.json": flagsSHA},
			"reads":       map[string]string{"Flags.freeze": "false", "Flags.killswitch.payments": "false"},
			"proves":      "Flags.freeze == false && Flags.killswitch.payments == false",
		},
		{
			"id":       "w2",
			"tag":      "OneShotApproval",
			"flow":     "approveOnce",
			"consumed": true,
		},
	}
	staleUnscopedPlan := writePlanJSON(t, dir, "stale_unscoped.json", makeFlagsPlan(
		[]map[string]any{
			{"flow": "flipFreeze", "schema": "Flags", "file": "flags.json", "op": "set", "key": "freeze", "allow": []string{"freeze"}, "new": "true"},
			validOp,
		},
		unscopedWitnesses,
	))
	if _, err := applyPlanWithOptions(staleUnscopedPlan, applyOptions{BaseDir: dir, PolicyPath: strictPol, CheckOnly: true}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "stale") {
		t.Fatalf("expected stale unscoped witness error, got %v", err)
	}

	// T5: Legitimate RYOW witness minted AFTER preceding write passes.
	ryowWitnesses := []map[string]any{
		{
			"id":          "w1",
			"tag":         "GateChecked",
			"flow":        "ensureGate",
			"file_sha256": map[string]string{"flags.json": flagsSHA},
			"reads":       map[string]string{"Flags.freeze": "false", "Flags.killswitch.payments": "false"},
			"proves":      "Flags.freeze == false && Flags.killswitch.payments == false",
			"scope":       "d=0|12:Flags.freeze=1;25:Flags.killswitch.payments=0;",
		},
		{
			"id":       "w2",
			"tag":      "OneShotApproval",
			"flow":     "approveOnce",
			"consumed": true,
		},
	}
	ryowPlan := writePlanJSON(t, dir, "ryow.json", makeFlagsPlan(
		[]map[string]any{
			{"flow": "flipFreeze", "schema": "Flags", "file": "flags.json", "op": "set", "key": "freeze", "allow": []string{"freeze"}, "new": "false"},
			validOp,
		},
		ryowWitnesses,
	))
	if _, err := applyPlanWithOptions(ryowPlan, applyOptions{BaseDir: dir, PolicyPath: strictPol, CheckOnly: true}); err != nil {
		t.Fatalf("expected valid RYOW witness plan to pass, got %v", err)
	}

	// T6: Malformed or future-seq Scope rejected fail-closed.
	for _, badScope := range []string{"d=0|", "invalid", "d=0|12:Flags.freeze=99;"} {
		badScopePlan := writePlanJSON(t, dir, "bad_scope.json", makeFlagsPlan(
			[]map[string]any{validOp},
			[]map[string]any{
				{
					"id":          "w1",
					"tag":         "GateChecked",
					"flow":        "ensureGate",
					"file_sha256": map[string]string{"flags.json": flagsSHA},
					"reads":       map[string]string{"Flags.freeze": "false", "Flags.killswitch.payments": "false"},
					"proves":      "Flags.freeze == false && Flags.killswitch.payments == false",
					"scope":       badScope,
				},
				{"id": "w2", "tag": "OneShotApproval", "flow": "approveOnce", "consumed": true},
			},
		))
		if _, err := applyPlanWithOptions(badScopePlan, applyOptions{BaseDir: dir, PolicyPath: strictPol, CheckOnly: true}); err == nil {
			t.Fatalf("expected bad scope %q to be rejected", badScope)
		}
	}

	// T7 & T8: 2-state invariant violations rejected before touching disk.
	stepBadOp := map[string]any{
		"flow": "applyRollout", "schema": "Flags", "file": "flags.json",
		"op": "set", "key": "rollout.new_checkout", "allow": []string{"rollout.new_checkout"},
		"old": "10", "new": "50", "witness_refs": []string{"w1", "w2"},
	}
	stepBadPlan := writePlanJSON(t, dir, "step_bad.json", makeFlagsPlan([]map[string]any{stepBadOp}, validWitnesses))
	if _, err := applyPlanWithOptions(stepBadPlan, applyOptions{BaseDir: dir, PolicyPath: strictPol}); err == nil || !strings.Contains(err.Error(), "BoundedStep") {
		t.Fatalf("expected BoundedStep invariant violation, got %v", err)
	}
	killBadPlan := writePlanJSON(t, dir, "kill_bad.json", makeFlagsPlan(
		[]map[string]any{
			validOp,
			{"flow": "flipKill", "schema": "Flags", "file": "flags.json", "op": "set", "key": "killswitch.payments", "allow": []string{"killswitch.payments"}, "new": "true"},
		},
		validWitnesses,
	))
	if _, err := applyPlanWithOptions(killBadPlan, applyOptions{BaseDir: dir, PolicyPath: strictPol}); err == nil || !strings.Contains(err.Error(), "KillSwitchZeroRollout") {
		t.Fatalf("expected KillSwitchZeroRollout invariant violation, got %v", err)
	}
	// Verify disk untouched after failed applies.
	gotAfterBad, _ := os.ReadFile(flagsPath)
	if string(gotAfterBad) != string(flagsRaw) {
		t.Fatalf("flags.json mutated after rejected invariant plans:\n%s", string(gotAfterBad))
	}

	// T12: Valid apply with rollback output; rollback fails without --rollback and passes with --rollback.
	rbPath := filepath.Join(dir, "rollback.json")
	res, err := applyPlanWithOptions(validPlanPath, applyOptions{BaseDir: dir, PolicyPath: strictPol, RollbackOut: rbPath})
	if err != nil || !res.OK || res.InvariantsChecked != 2 {
		t.Fatalf("expected valid strict apply to pass with InvariantsChecked=2, got res=%+v err=%v", res, err)
	}
	if _, err := applyPlanWithOptions(rbPath, applyOptions{BaseDir: dir, PolicyPath: strictPol}); err == nil {
		t.Fatal("expected rollback plan without --rollback to fail required witness check")
	}
	if rbRes, err := applyPlanWithOptions(rbPath, applyOptions{BaseDir: dir, PolicyPath: strictPol, Rollback: true}); err != nil || !rbRes.OK {
		t.Fatalf("expected rollback plan with --rollback to pass, got res=%+v err=%v", rbRes, err)
	}
	restored, _ := os.ReadFile(flagsPath)
	if !strings.Contains(string(restored), `"new_checkout": 10`) {
		t.Fatalf("expected restored rollout=10, got:\n%s", string(restored))
	}
}

func TestIssue7EndToEndCompilePolicyBinaryAndApply(t *testing.T) {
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
		t.Fatalf("build probatio-ire: %v\n%s", err, string(out))
	}
	ireSrc := `
const MAX_STEP = 25

schema Flags @ "flags.json" {
  freeze: bool
  killswitch.payments: bool
  rollout.new_checkout: int
}

tag GateChecked proves (Flags.freeze == false && Flags.killswitch.payments == false)

invariant KillSwitchZero (
  new(Flags.killswitch.payments) => new(Flags.rollout.new_checkout) == 0
)

invariant MaxStep (
  new(Flags.rollout.new_checkout) <= old(Flags.rollout.new_checkout) + MAX_STEP
)

flow checkGate() -> Result<Unit, Error>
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

flow setRollout(next: int)
  write Flags.rollout.new_checkout
  requires GateChecked
{
  emit Flags.rollout.new_checkout.set(next)
}

flow main() -> Result<Unit, Error>
  read Flags.freeze, Flags.killswitch.payments
  write Flags.rollout.new_checkout
{
  checkGate()?
  setRollout(35)
  return Ok(unit())
}
`
	irePath := filepath.Join(tmp, "app.ire")
	if err := os.WriteFile(irePath, []byte(ireSrc), 0o600); err != nil {
		t.Fatal(err)
	}
	appBin := filepath.Join(tmp, "app"+ext)
	if out, err := exec.Command(compiler, "build", "-o", appBin, irePath).CombinedOutput(); err != nil {
		t.Fatalf("build app: %v\n%s", err, string(out))
	}
	polBytes, err := exec.Command(compiler, "manifest", "--format", "policy", "--binary", appBin, "--require-tag", "GateChecked", irePath).CombinedOutput()
	if err != nil {
		t.Fatalf("manifest policy --binary: %v\n%s", err, string(polBytes))
	}
	polPath := filepath.Join(tmp, "policy.json")
	if err := os.WriteFile(polPath, polBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	var polMap map[string]any
	if err := json.Unmarshal(polBytes, &polMap); err != nil {
		t.Fatalf("unmarshal policy: %v\n%s", err, string(polBytes))
	}
	binBytes, _ := os.ReadFile(appBin)
	sum := sha256.Sum256(binBytes)
	wantBinSHA := hex.EncodeToString(sum[:])
	if polMap["binary_sha256"] != wantBinSHA {
		t.Fatalf("policy.binary_sha256 = %v, want %s", polMap["binary_sha256"], wantBinSHA)
	}

	work := filepath.Join(tmp, "work")
	if err := os.MkdirAll(work, 0o755); err != nil {
		t.Fatal(err)
	}
	flagsPath := filepath.Join(work, "flags.json")
	if err := os.WriteFile(flagsPath, []byte("{\n  \"freeze\": false,\n  \"killswitch\": {\n    \"payments\": false\n  },\n  \"rollout\": {\n    \"new_checkout\": 10\n  }\n}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	planPath := filepath.Join(tmp, "plan.json")
	runCmd := exec.Command(appBin, "--plan-out", planPath)
	runCmd.Dir = work
	if out, err := runCmd.CombinedOutput(); err != nil {
		t.Fatalf("app --plan-out: %v\n%s", err, string(out))
	}

	// Without --replay-bin must fail because policy pins binary_sha256.
	if _, err := applyPlanWithOptions(planPath, applyOptions{BaseDir: work, PolicyPath: polPath, CheckOnly: true}); err == nil {
		t.Fatal("expected error when --replay-bin is omitted for binary_sha256-pinned policy")
	}
	// With matching --replay-bin passes and applies cleanly.
	res, err := applyPlanWithOptions(planPath, applyOptions{BaseDir: work, PolicyPath: polPath, ReplayBin: appBin})
	if err != nil || !res.OK || !res.Replayed || res.WitnessesChecked < 1 || res.InvariantsChecked != 2 {
		t.Fatalf("expected full E2E apply to succeed, got res=%+v err=%v", res, err)
	}
	updated, _ := os.ReadFile(flagsPath)
	if !strings.Contains(string(updated), `"new_checkout": 35`) {
		t.Fatalf("expected rollout=35 after E2E apply, got:\n%s", string(updated))
	}
}

func TestIssue7IntraFlowSelfMutationWitnessFreshness(t *testing.T) {
	dir := t.TempDir()
	baseRaw := []byte("{\n  \"version\": \"1.0.0\",\n  \"hash\": \"oldhash\",\n  \"approved_by\": \"init\"\n}\n")
	if err := os.WriteFile(filepath.Join(dir, "policy_state.json"), baseRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	baseSHA := witnessSHAHex(baseRaw)
	schemas := map[string]any{
		"State": map[string]any{
			"file": "policy_state.json",
			"fields": []map[string]any{
				{"path": "version", "base": "string"},
				{"path": "hash", "base": "string"},
				{"path": "approved_by", "base": "string"},
			},
		},
	}
	polPath := writePlanJSON(t, dir, "pol.json", map[string]any{
		"policy_version": 2,
		"allowed_files":  []string{"policy_state.json"},
		"allowed_writes": map[string][]string{"State": {"version", "hash", "approved_by"}},
		"flow_writes": map[string][]string{
			"commitState": {"State.version", "State.hash", "State.approved_by"},
			"otherFlow":   {"State.approved_by"},
		},
		"flow_required_tags": map[string][]string{"commitState": {"HashChecked"}},
		"schemas":            schemas,
	})
	witnesses := []map[string]any{
		{
			"id":          "w1",
			"tag":         "HashChecked",
			"flow":        "checkHash",
			"file_sha256": map[string]string{"policy_state.json": baseSHA},
			"reads":       map[string]string{"State.hash": `"oldhash"`},
			"proves":      `State.hash == "oldhash"`,
			"scope":       "d=0|10:State.hash=0;",
		},
	}
	makePlan := func(name string, ops []map[string]any) string {
		return writePlanJSON(t, dir, name, map[string]any{
			"dry_run": true,
			"count":   len(ops),
			"files": []map[string]any{
				{"schema": "State", "file": "policy_state.json", "sha256": baseSHA},
			},
			"schemas":   schemas,
			"plan":      ops,
			"witnesses": witnesses,
		})
	}

	// (a) Legitimate single-flow multi-emit: updates State.hash mid-flow then writes State.approved_by.
	legitPlan := makePlan("legit.json", []map[string]any{
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "version", "allow": []string{"version"}, "new": `"1.1.0"`, "witness_refs": []string{"w1"}},
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "hash", "allow": []string{"hash"}, "new": `"newhash"`, "witness_refs": []string{"w1"}},
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "approved_by", "allow": []string{"approved_by"}, "new": `"yuzuko"`, "witness_refs": []string{"w1"}},
	})
	if res, err := applyPlanWithOptions(legitPlan, applyOptions{BaseDir: dir, PolicyPath: polPath, CheckOnly: true}); err != nil || !res.OK {
		t.Fatalf("expected legitimate intra-flow self-mutation plan to pass, got res=%+v err=%v", res, err)
	}

	// (b) Re-mutating the witness-covered key (State.hash) a second time with the same stale witness must fail.
	remutatePlan := makePlan("remutate.json", []map[string]any{
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "hash", "allow": []string{"hash"}, "new": `"newhash1"`, "witness_refs": []string{"w1"}},
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "hash", "allow": []string{"hash"}, "new": `"newhash2"`, "witness_refs": []string{"w1"}},
	})
	if _, err := applyPlanWithOptions(remutatePlan, applyOptions{BaseDir: dir, PolicyPath: polPath, CheckOnly: true}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "stale") {
		t.Fatalf("expected stale rejection on second mutation of witness-covered key, got %v", err)
	}

	// (c) Carrying the stale witness into a subsequent different flow must fail.
	crossFlowPlan := makePlan("cross_flow.json", []map[string]any{
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "hash", "allow": []string{"hash"}, "new": `"newhash"`, "witness_refs": []string{"w1"}},
		{"flow": "otherFlow", "schema": "State", "file": "policy_state.json", "op": "set", "key": "approved_by", "allow": []string{"approved_by"}, "new": `"yuzuko"`, "witness_refs": []string{"w1"}},
	})
	if _, err := applyPlanWithOptions(crossFlowPlan, applyOptions{BaseDir: dir, PolicyPath: polPath, CheckOnly: true}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "stale") {
		t.Fatalf("expected stale rejection when carrying witness to another flow, got %v", err)
	}

	// (d) Unwitnessed mutation of covered key mid-flow evicts the active flow witness.
	evictPol := writePlanJSON(t, dir, "evict_pol.json", map[string]any{
		"policy_version": 2,
		"allowed_files":  []string{"policy_state.json"},
		"allowed_writes": map[string][]string{"State": {"version", "hash", "approved_by"}},
		"flow_writes":    map[string][]string{"commitState": {"State.version", "State.hash", "State.approved_by"}},
		"schemas":        schemas,
	})
	evictPlan := makePlan("evict.json", []map[string]any{
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "version", "allow": []string{"version"}, "new": `"1.1.0"`, "witness_refs": []string{"w1"}},
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "hash", "allow": []string{"hash"}, "new": `"newhash"`},
		{"flow": "commitState", "schema": "State", "file": "policy_state.json", "op": "set", "key": "approved_by", "allow": []string{"approved_by"}, "new": `"yuzuko"`, "witness_refs": []string{"w1"}},
	})
	if _, err := applyPlanWithOptions(evictPlan, applyOptions{BaseDir: dir, PolicyPath: evictPol, CheckOnly: true}); err == nil || !strings.Contains(strings.ToLower(err.Error()), "stale") {
		t.Fatalf("expected stale rejection after unwitnessed mutation of covered key, got %v", err)
	}
}
