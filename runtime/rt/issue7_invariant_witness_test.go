package rt

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestIssue7TwoStateInvariantEvalAndExtractRefs(t *testing.T) {
	oldEnv := map[string][]byte{
		"Flags.rollout.new_checkout": []byte("10"),
		"Flags.killswitch.payments":  []byte("false"),
		"Service.maintenance.msg":    []byte("null"),
	}
	newEnvPass := map[string][]byte{
		"Flags.rollout.new_checkout": []byte("35"),
		"Flags.killswitch.payments":  []byte("false"),
		"Service.maintenance.msg":    []byte(`"planned"`),
	}
	newEnvKillViolation := map[string][]byte{
		"Flags.rollout.new_checkout": []byte("20"),
		"Flags.killswitch.payments":  []byte("true"),
		"Service.maintenance.msg":    []byte("null"),
	}
	newEnvStepViolation := map[string][]byte{
		"Flags.rollout.new_checkout": []byte("36"),
		"Flags.killswitch.payments":  []byte("false"),
		"Service.maintenance.msg":    []byte(`"planned"`),
	}

	killExpr := `new(Flags.killswitch.payments) => new(Flags.rollout.new_checkout) == 0`
	oldKeys, newKeys, err := ExtractTwoStateRefs(killExpr)
	if err != nil {
		t.Fatalf("ExtractTwoStateRefs(killExpr): %v", err)
	}
	if len(oldKeys) != 0 {
		t.Fatalf("oldKeys = %v, want empty", oldKeys)
	}
	wantNew := []string{"Flags.killswitch.payments", "Flags.rollout.new_checkout"}
	if !reflect.DeepEqual(newKeys, wantNew) {
		t.Fatalf("newKeys = %v, want %v", newKeys, wantNew)
	}

	if pass, sup, err := EvalTwoStateInvariant(killExpr, oldEnv, newEnvPass); err != nil || !sup || !pass {
		t.Fatalf("killExpr pass case = (%v, %v, %v), want (true, true, nil)", pass, sup, err)
	}
	if pass, sup, err := EvalTwoStateInvariant(killExpr, oldEnv, newEnvKillViolation); err != nil || !sup || pass {
		t.Fatalf("killExpr violation case = (%v, %v, %v), want (false, true, nil)", pass, sup, err)
	}

	stepExpr := `new(Flags.rollout.new_checkout) <= old(Flags.rollout.new_checkout) + 25`
	oldKeys, newKeys, err = ExtractTwoStateRefs(stepExpr)
	if err != nil {
		t.Fatalf("ExtractTwoStateRefs(stepExpr): %v", err)
	}
	if !reflect.DeepEqual(oldKeys, []string{"Flags.rollout.new_checkout"}) || !reflect.DeepEqual(newKeys, []string{"Flags.rollout.new_checkout"}) {
		t.Fatalf("stepExpr refs = (%v, %v)", oldKeys, newKeys)
	}
	if pass, sup, err := EvalTwoStateInvariant(stepExpr, oldEnv, newEnvPass); err != nil || !sup || !pass {
		t.Fatalf("stepExpr boundary +25 = (%v, %v, %v), want (true, true, nil)", pass, sup, err)
	}
	if pass, sup, err := EvalTwoStateInvariant(stepExpr, oldEnv, newEnvStepViolation); err != nil || !sup || pass {
		t.Fatalf("stepExpr violation +26 = (%v, %v, %v), want (false, true, nil)", pass, sup, err)
	}

	// Optional null check + modulo + right-associative implication.
	if pass, sup, err := EvalTwoStateInvariant(`old(Service.maintenance.msg) == null && new(Service.maintenance.msg) != null && new(Flags.rollout.new_checkout) % 5 == 0`, oldEnv, newEnvPass); err != nil || !sup || !pass {
		t.Fatalf("optional + mod case = (%v, %v, %v), want (true, true, nil)", pass, sup, err)
	}
	// false => false => false must parse as false => (false => false) == true (right-associative).
	if pass, sup, err := EvalSimpleProves(`false => false => false`, nil); err != nil || !sup || !pass {
		t.Fatalf("right-associative implies = (%v, %v, %v), want (true, true, nil)", pass, sup, err)
	}
	if pass, sup, err := EvalSimpleProves(`10 % 3 == 1`, nil); err != nil || !sup || !pass {
		t.Fatalf("modulo proves = (%v, %v, %v), want (true, true, nil)", pass, sup, err)
	}

	// Empty expression must return pass=false, sup=false, err!=nil.
	if pass, sup, err := EvalTwoStateInvariant("", oldEnv, newEnvPass); pass || sup || err == nil {
		t.Fatalf("EvalTwoStateInvariant(\"\") = (%v, %v, %v), want (false, false, non-nil)", pass, sup, err)
	}

	// Reject bare Schema.key or malformed old/new calls in two-state mode.
	for _, bad := range []string{
		`Flags.killswitch.payments == false`,
		`old(Flags) == false`,
		`new(old(Flags.killswitch.payments))`,
		`old(Flags.killswitch.payments, Flags.rollout.new_checkout)`,
	} {
		if _, _, err := ExtractTwoStateRefs(bad); err == nil {
			t.Errorf("ExtractTwoStateRefs(%q) expected error, got nil", bad)
		}
		if pass, sup, err := EvalTwoStateInvariant(bad, oldEnv, newEnvPass); pass || (err == nil && sup) {
			t.Errorf("EvalTwoStateInvariant(%q) expected rejection, got pass=%v sup=%v err=%v", bad, pass, sup, err)
		}
	}
}

func TestIssue7ParseTagScopeAndKeyPatternsOverlap(t *testing.T) {
	dgen, caps, err := ParseTagScope("d=0|12:Flags.freeze=1;11:Config.port=0;")
	if err != nil {
		t.Fatalf("ParseTagScope valid: %v", err)
	}
	if dgen != 0 || caps["Flags.freeze"] != 1 || caps["Config.port"] != 0 || len(caps) != 2 {
		t.Fatalf("unexpected ParseTagScope output: dgen=%d caps=%v", dgen, caps)
	}
	for _, bad := range []string{"", "d=0|", "d=0", "bad", "d=0|99:a=0;", "d=0|1:a=x;"} {
		if _, _, err := ParseTagScope(bad); err == nil {
			t.Errorf("ParseTagScope(%q) expected error, got nil", bad)
		}
	}
	if !KeyPatternsOverlap("rollout", "rollout.new_checkout") || !KeyPatternsOverlap("rollout.new_checkout", "rollout") {
		t.Fatal("expected prefix overlap to be true")
	}
	if KeyPatternsOverlap("rollout.new_checkout", "rollout.ai_search") {
		t.Fatal("expected sibling keys not to overlap")
	}
}

func TestIssue7TxRecordMintWitnessAndTwoStateInvariantEnforcement(t *testing.T) {
	dir := t.TempDir()
	flagsPath := filepath.Join(dir, "flags.json")
	origFlags := "{\n  \"killswitch\": {\n    \"payments\": false\n  },\n  \"rollout\": {\n    \"new_checkout\": 10\n  }\n}\n"
	if err := os.WriteFile(flagsPath, []byte(origFlags), 0o600); err != nil {
		t.Fatal(err)
	}
	svcPath := filepath.Join(dir, "service.json")
	origSvc := "{\n  \"env\": \"prod\"\n}\n"
	if err := os.WriteFile(svcPath, []byte(origSvc), 0o600); err != nil {
		t.Fatal(err)
	}
	specs := []*SchemaSpec{
		{
			Name: "Flags",
			File: flagsPath,
			Rule: &SchemaRule{
				File: flagsPath,
				Fields: []SchemaFieldRule{
					{Path: "killswitch.payments", Base: "bool"},
					{Path: "rollout.new_checkout", Base: "int"},
				},
			},
		},
		{
			Name: "Service",
			File: svcPath,
			Rule: &SchemaRule{
				File: svcPath,
				Fields: []SchemaFieldRule{
					{Path: "env", Base: "string"},
				},
			},
		},
	}
	invs := []InvariantRule{
		{
			Name:    "ProdBoundedStep",
			Expr:    `(new(Service.env) == "prod") => (new(Flags.rollout.new_checkout) <= old(Flags.rollout.new_checkout) + 25)`,
			Schemas: []string{"Flags", "Service"},
		},
		{
			Name:    "KillSwitchZeroRollout",
			Expr:    `new(Flags.killswitch.payments) => new(Flags.rollout.new_checkout) == 0`,
			Schemas: []string{"Flags"},
		},
	}

	// 1. Live commit rejects invariant violation without touching disk.
	txBad, err := NewTx(specs, false, false)
	if err != nil {
		t.Fatal(err)
	}
	txBad.SetInvariants(invs)
	txBad.StageSet("setRollout", "Flags", "rollout.new_checkout", []byte("50"), "app.ire:10")
	err = txBad.Commit()
	if err == nil {
		t.Fatal("expected invariant violation error, got nil")
	}
	var invErr *InvariantError
	if !errors.As(err, &invErr) || invErr.Name != "ProdBoundedStep" {
		t.Fatalf("expected *InvariantError for ProdBoundedStep, got %T (%v)", err, err)
	}
	gotDisk, _ := os.ReadFile(flagsPath)
	if string(gotDisk) != origFlags {
		t.Fatalf("flags.json was mutated despite invariant violation:\n%s", string(gotDisk))
	}

	// 2. Dry-run records mint witness + WitnessRefs + read-only Service snapshot in plan.files.
	txDry, err := NewTx(specs, true, false)
	if err != nil {
		t.Fatal(err)
	}
	txDry.SetInvariants(invs)
	var buf bytes.Buffer
	txDry.SetDryRunWriter(&buf)
	if _, err := txDry.ReadNode("ensureGate", "Flags", "killswitch.payments", "gates.ire:1"); err != nil {
		t.Fatal(err)
	}
	scope := txDry.TagScope("Flags.killswitch.payments")
	wid := txDry.RecordMintWitness("ensureGate", "GateChecked", "", "Flags.killswitch.payments == false", scope, []string{"Flags.killswitch.payments"})
	if wid != "w1" {
		t.Fatalf("wid = %q, want w1", wid)
	}
	txDry.MarkWitnessConsumed(wid)
	txDry.StageSetWithWitnesses("setRollout", "Flags", "rollout.new_checkout", []byte("35"), "app.ire:20", []string{wid, wid})
	if err := txDry.Commit(); err != nil {
		t.Fatalf("valid dry-run commit failed: %v", err)
	}
	var plan PlanDoc
	if err := json.Unmarshal(buf.Bytes(), &plan); err != nil {
		t.Fatalf("unmarshal plan: %v\n%s", err, buf.String())
	}
	if len(plan.Witnesses) != 1 || plan.Witnesses[0].ID != "w1" || !plan.Witnesses[0].Consumed || plan.Witnesses[0].Scope != scope {
		t.Fatalf("unexpected witnesses: %+v", plan.Witnesses)
	}
	if plan.Witnesses[0].Reads["Flags.killswitch.payments"] != "false" {
		t.Fatalf("missing witness reads snapshot: %+v", plan.Witnesses[0].Reads)
	}
	if len(plan.Plan) != 1 || !reflect.DeepEqual(plan.Plan[0].WitnessRefs, []string{"w1"}) {
		t.Fatalf("unexpected op witness_refs: %+v", plan.Plan)
	}
	hasSvc := false
	for _, f := range plan.Files {
		if f.Schema == "Service" && f.SHA256 != "" {
			hasSvc = true
		}
	}
	if !hasSvc {
		t.Fatalf("expected read-only invariant schema Service in plan.files, got %+v", plan.Files)
	}

	// 3. Live commit passes when all invariants hold.
	txGood, err := NewTx(specs, false, false)
	if err != nil {
		t.Fatal(err)
	}
	txGood.SetInvariants(invs)
	txGood.StageSet("setRollout", "Flags", "rollout.new_checkout", []byte("35"), "app.ire:30")
	if err := txGood.Commit(); err != nil {
		t.Fatalf("expected valid live commit to pass, got: %v", err)
	}
	after, _ := os.ReadFile(flagsPath)
	if !strings.Contains(string(after), `"new_checkout": 35`) {
		t.Fatalf("expected updated flags.json, got:\n%s", string(after))
	}
}
