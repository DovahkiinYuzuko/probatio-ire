package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"testing"

	"probatio-ire/runtime/rt"
)

func advIssue9WriteFile(t *testing.T, path string, data []byte) {
	t.Helper()
	if err := os.WriteFile(path, data, 0o600); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func advIssue9AssertBytesEqual(t *testing.T, path string, want []byte) {
	t.Helper()
	got, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("disk file %s modified unexpectedly:\ngot:  %q\nwant: %q", path, string(got), string(want))
	}
}

func advIssue9AssertJSONPath(t *testing.T, path, dotKey, wantRaw string) {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		t.Fatalf("parse %s: %v", path, err)
	}
	node, ok := root.GetPath(dotKey)
	if !ok {
		t.Fatalf("%s: expected key %q to exist", path, dotKey)
	}
	if got := string(node.Bytes()); got != wantRaw {
		t.Fatalf("%s[%s]: got %s, want %s", path, dotKey, got, wantRaw)
	}
}

func TestIssue9AdversarialAncestorMismatchFailClosed(t *testing.T) {
	dir := t.TempDir()
	cfgRaw := []byte("{\"a\":1,\"b\":2}\n")
	cfgPath := filepath.Join(dir, "config.json")
	advIssue9WriteFile(t, cfgPath, cfgRaw)

	liveSHA := witnessSHAHex(cfgRaw)
	otherAncSHA := witnessSHAHex([]byte("{\"a\":1,\"b\":999}\n"))

	schemas := map[string]any{
		"Cfg": map[string]any{
			"file": "config.json",
			"fields": []map[string]any{
				{"path": "a", "base": "int"},
				{"path": "b", "base": "int"},
			},
		},
	}
	makePlan := func(name, sha, key, oldVal, newVal string) string {
		return writePlanJSON(t, dir, name, map[string]any{
			"dry_run": true,
			"count":   1,
			"files": []map[string]any{
				{"schema": "Cfg", "file": "config.json", "sha256": sha},
			},
			"schemas": schemas,
			"reads": []map[string]any{
				{"schema": "Cfg", "file": "config.json", "key": key, "value": oldVal},
			},
			"plan": []map[string]any{
				{
					"flow":   "update_" + key,
					"schema": "Cfg",
					"file":   "config.json",
					"op":     "set",
					"key":    key,
					"allow":  []string{key},
					"old":    oldVal,
					"new":    newVal,
				},
			},
		})
	}

	p1Live := makePlan("p1_live.json", liveSHA, "a", "1", "10")
	p2WrongAnc := makePlan("p2_wrong_anc.json", otherAncSHA, "b", "2", "20")
	p1WrongAnc := makePlan("p1_wrong_anc.json", otherAncSHA, "a", "1", "10")
	p2Live := makePlan("p2_live.json", liveSHA, "b", "2", "20")

	t.Run("plan2_ancestor_differs_from_plan1", func(t *testing.T) {
		res, err := applyRebasePlansWithOptions([]string{p1Live, p2WrongAnc}, applyOptions{
			BaseDir:       dir,
			AllowNoPolicy: true,
			Rebase:        true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected ancestor mismatch to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, cfgPath, cfgRaw)
	})

	t.Run("plan1_ancestor_differs_from_plan2_and_live", func(t *testing.T) {
		res, err := applyRebasePlansWithOptions([]string{p1WrongAnc, p2Live}, applyOptions{
			BaseDir:       dir,
			AllowNoPolicy: true,
			Rebase:        true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected plan1 ancestor mismatch to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, cfgPath, cfgRaw)
	})

	t.Run("cli_rebase_rejects_ancestor_mismatch", func(t *testing.T) {
		code := runCLI([]string{"--dir", dir, "--allow-no-policy", "--rebase", p1Live, p2WrongAnc})
		if code == 0 {
			t.Fatalf("expected non-zero CLI exit code for ancestor mismatch, got 0")
		}
		advIssue9AssertBytesEqual(t, cfgPath, cfgRaw)
	})
}

func TestIssue9AdversarialParentChildDotPathPrefixOverlap(t *testing.T) {
	dir := t.TempDir()
	cfgRaw := []byte("{\"a\":{\"b\":1,\"c\":2},\"z\":10}\n")
	cfgPath := filepath.Join(dir, "config.json")
	advIssue9WriteFile(t, cfgPath, cfgRaw)
	cfgSHA := witnessSHAHex(cfgRaw)

	schemas := map[string]any{
		"Cfg": map[string]any{
			"file": "config.json",
			"fields": []map[string]any{
				{"path": "a.b", "base": "int", "optional": true},
				{"path": "a.c", "base": "int", "optional": true},
				{"path": "z", "base": "int"},
			},
		},
	}

	makePlan := func(name string, reads []map[string]any, op map[string]any) string {
		return writePlanJSON(t, dir, name, map[string]any{
			"dry_run": true,
			"count":   1,
			"files": []map[string]any{
				{"schema": "Cfg", "file": "config.json", "sha256": cfgSHA},
			},
			"schemas": schemas,
			"reads":   reads,
			"plan":    []map[string]any{op},
		})
	}

	writeParent := map[string]any{
		"flow":   "writeParent",
		"schema": "Cfg",
		"file":   "config.json",
		"op":     "set",
		"key":    "a",
		"allow":  []string{"a"},
		"old":    `{"b":1,"c":2}`,
		"new":    `{"b":9,"c":2}`,
	}
	writeChild := map[string]any{
		"flow":   "writeChild",
		"schema": "Cfg",
		"file":   "config.json",
		"op":     "set",
		"key":    "a.b",
		"allow":  []string{"a.b"},
		"old":    "1",
		"new":    "5",
	}
	writeZ := map[string]any{
		"flow":   "writeZ",
		"schema": "Cfg",
		"file":   "config.json",
		"op":     "set",
		"key":    "z",
		"allow":  []string{"z"},
		"old":    "10",
		"new":    "20",
	}

	cases := []struct {
		name string
		p1   string
		p2   string
	}{
		{
			name: "child_write_then_parent_read",
			p1:   makePlan("cw_pr_1.json", []map[string]any{}, writeChild),
			p2: makePlan("cw_pr_2.json", []map[string]any{
				{"schema": "Cfg", "file": "config.json", "key": "a", "value": `{"b":1,"c":2}`},
			}, writeZ),
		},
		{
			name: "child_write_then_parent_witness_scope",
			p1:   makePlan("cw_pws_1.json", []map[string]any{}, writeChild),
			p2: writePlanJSON(t, dir, "cw_pws_2.json", map[string]any{
				"dry_run": true,
				"count":   1,
				"files": []map[string]any{
					{"schema": "Cfg", "file": "config.json", "sha256": cfgSHA},
				},
				"schemas": schemas,
				"reads":   []map[string]any{},
				"plan": []map[string]any{
					{
						"flow":         "writeZ",
						"schema":       "Cfg",
						"file":         "config.json",
						"op":           "set",
						"key":          "z",
						"allow":        []string{"z"},
						"old":          "10",
						"new":          "20",
						"witness_refs": []string{"wParent"},
					},
				},
				"witnesses": []map[string]any{
					{
						"id":          "wParent",
						"tag":         "ParentChecked",
						"flow":        "checkParent",
						"file_sha256": map[string]string{"config.json": cfgSHA},
						"reads":       map[string]string{"Cfg.a.c": "2"},
						"proves":      "Cfg.a.c == 2",
						"scope":       "d=0|5:Cfg.a=0;",
					},
				},
			}),
		},
	}
	_ = writeParent

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Positive controls: each plan must be independently valid on S0.
			if res, err := applyPlanWithOptions(tc.p1, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true}); err != nil || !res.OK {
				t.Fatalf("positive control failed for p1: res=%+v err=%v", res, err)
			}
			if res, err := applyPlanWithOptions(tc.p2, applyOptions{BaseDir: dir, AllowNoPolicy: true, CheckOnly: true}); err != nil || !res.OK {
				t.Fatalf("positive control failed for p2: res=%+v err=%v", res, err)
			}

			// Adversarial check: combining overlapping parent/child dot-paths must fail closed.
			res, err := applyRebasePlansWithOptions([]string{tc.p1, tc.p2}, applyOptions{
				BaseDir:       dir,
				AllowNoPolicy: true,
				Rebase:        true,
			})
			if err == nil || res.OK {
				t.Fatalf("expected dot-path prefix overlap %q to fail closed, got res=%+v err=%v", tc.name, res, err)
			}
			advIssue9AssertBytesEqual(t, cfgPath, cfgRaw)
		})
	}
}

func TestIssue9AdversarialWitnessConsumedAndPolicyEnforcement(t *testing.T) {
	dir := t.TempDir()
	flagsRaw := []byte("{\"freeze\":false,\"a\":1,\"b\":10,\"c\":100}\n")
	flagsPath := filepath.Join(dir, "flags.json")
	advIssue9WriteFile(t, flagsPath, flagsRaw)
	flagsSHA := witnessSHAHex(flagsRaw)

	schemas := map[string]any{
		"Flags": map[string]any{
			"file": "flags.json",
			"fields": []map[string]any{
				{"path": "freeze", "base": "bool"},
				{"path": "a", "base": "int"},
				{"path": "b", "base": "int"},
				{"path": "c", "base": "int"},
			},
		},
	}

	policyPath := writePlanJSON(t, dir, "policy.json", map[string]any{
		"policy_version": 2,
		"allowed_files":  []string{"flags.json"},
		"schemas":        schemas,
		"flow_required_tags": map[string][]string{
			"flowA": {"ApproveA"},
			"flowB": {"ApproveB"},
		},
		"flow_consumed_tags": map[string][]string{
			"flowA": {"ApproveA"},
			"flowB": {"ApproveB"},
		},
	})

	makeWitness := func(id, tag, flow string, consumed bool) map[string]any {
		return map[string]any{
			"id":          id,
			"tag":         tag,
			"flow":        flow,
			"file_sha256": map[string]string{"flags.json": flagsSHA},
			"reads":       map[string]string{"Flags.freeze": "false"},
			"proves":      "Flags.freeze == false",
			"consumed":    consumed,
		}
	}

	p1 := writePlanJSON(t, dir, "p1_valid.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files": []map[string]any{
			{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA},
		},
		"schemas": schemas,
		"reads": []map[string]any{
			{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
			{"schema": "Flags", "file": "flags.json", "key": "a", "value": "1"},
		},
		"plan": []map[string]any{
			{
				"flow":         "flowA",
				"schema":       "Flags",
				"file":         "flags.json",
				"op":           "set",
				"key":          "a",
				"allow":        []string{"a"},
				"old":          "1",
				"new":          "2",
				"witness_refs": []string{"wA"},
			},
		},
		"witnesses": []map[string]any{
			makeWitness("wA", "ApproveA", "flowA", true),
		},
	})

	// Positive control: valid Plan 2 with single-use consumed witness wB succeeds in check-only rebase.
	p2Good := writePlanJSON(t, dir, "p2_good.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files": []map[string]any{
			{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA},
		},
		"schemas": schemas,
		"reads": []map[string]any{
			{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
			{"schema": "Flags", "file": "flags.json", "key": "b", "value": "10"},
		},
		"plan": []map[string]any{
			{
				"flow":         "flowB",
				"schema":       "Flags",
				"file":         "flags.json",
				"op":           "set",
				"key":          "b",
				"allow":        []string{"b"},
				"old":          "10",
				"new":          "20",
				"witness_refs": []string{"wB"},
			},
		},
		"witnesses": []map[string]any{
			makeWitness("wB", "ApproveB", "flowB", true),
		},
	})
	if res, err := applyRebasePlansWithOptions([]string{p1, p2Good}, applyOptions{
		BaseDir:    dir,
		PolicyPath: policyPath,
		CheckOnly:  true,
		Rebase:     true,
	}); err != nil || !res.OK {
		t.Fatalf("positive control rebase with valid consumed witnesses failed: res=%+v err=%v", res, err)
	}

	t.Run("consumed_witness_reused_across_two_ops_in_plan2", func(t *testing.T) {
		p2Reuse := writePlanJSON(t, dir, "p2_reuse.json", map[string]any{
			"dry_run": true,
			"count":   2,
			"files": []map[string]any{
				{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA},
			},
			"schemas": schemas,
			"reads": []map[string]any{
				{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
				{"schema": "Flags", "file": "flags.json", "key": "b", "value": "10"},
				{"schema": "Flags", "file": "flags.json", "key": "c", "value": "100"},
			},
			"plan": []map[string]any{
				{
					"flow":         "flowB",
					"schema":       "Flags",
					"file":         "flags.json",
					"op":           "set",
					"key":          "b",
					"allow":        []string{"b"},
					"old":          "10",
					"new":          "20",
					"witness_refs": []string{"wB"},
				},
				{
					"flow":         "flowB",
					"schema":       "Flags",
					"file":         "flags.json",
					"op":           "set",
					"key":          "c",
					"allow":        []string{"c"},
					"old":          "100",
					"new":          "200",
					"witness_refs": []string{"wB"},
				},
			},
			"witnesses": []map[string]any{
				makeWitness("wB", "ApproveB", "flowB", true),
			},
		})

		res, err := applyRebasePlansWithOptions([]string{p1, p2Reuse}, applyOptions{
			BaseDir:    dir,
			PolicyPath: policyPath,
			Rebase:     true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected consumed witness reuse in plan2 to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, flagsRaw)
	})

	t.Run("subsequent_plan_witness_not_consumed_violates_flow_consumed_tags", func(t *testing.T) {
		p2Unconsumed := writePlanJSON(t, dir, "p2_unconsumed.json", map[string]any{
			"dry_run": true,
			"count":   1,
			"files": []map[string]any{
				{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA},
			},
			"schemas": schemas,
			"reads": []map[string]any{
				{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
				{"schema": "Flags", "file": "flags.json", "key": "b", "value": "10"},
			},
			"plan": []map[string]any{
				{
					"flow":         "flowB",
					"schema":       "Flags",
					"file":         "flags.json",
					"op":           "set",
					"key":          "b",
					"allow":        []string{"b"},
					"old":          "10",
					"new":          "20",
					"witness_refs": []string{"wB"},
				},
			},
			"witnesses": []map[string]any{
				makeWitness("wB", "ApproveB", "flowB", false),
			},
		})

		res, err := applyRebasePlansWithOptions([]string{p1, p2Unconsumed}, applyOptions{
			BaseDir:    dir,
			PolicyPath: policyPath,
			Rebase:     true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected non-consumed witness for flow_consumed_tags to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, flagsRaw)
	})

	t.Run("subsequent_plan_missing_required_tag_cannot_inherit_plan1_witness", func(t *testing.T) {
		p2MissingTag := writePlanJSON(t, dir, "p2_missing_tag.json", map[string]any{
			"dry_run": true,
			"count":   1,
			"files": []map[string]any{
				{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA},
			},
			"schemas": schemas,
			"reads": []map[string]any{
				{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
				{"schema": "Flags", "file": "flags.json", "key": "b", "value": "10"},
			},
			"plan": []map[string]any{
				{
					"flow":         "flowB",
					"schema":       "Flags",
					"file":         "flags.json",
					"op":           "set",
					"key":          "b",
					"allow":        []string{"b"},
					"old":          "10",
					"new":          "20",
					"witness_refs": []string{"wWrong"},
				},
			},
			"witnesses": []map[string]any{
				makeWitness("wWrong", "ApproveA", "flowB", true),
			},
		})

		res, err := applyRebasePlansWithOptions([]string{p1, p2MissingTag}, applyOptions{
			BaseDir:    dir,
			PolicyPath: policyPath,
			Rebase:     true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected missing required tag ApproveB on plan2 to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, flagsRaw)
	})
}

func TestIssue9AdversarialSchemaMismatchAndPostMergeViolation(t *testing.T) {
	dir := t.TempDir()
	flagsRaw := []byte("{\"rollout\":{\"a\":10,\"b\":10}}\n")
	flagsPath := filepath.Join(dir, "flags.json")
	advIssue9WriteFile(t, flagsPath, flagsRaw)
	flagsSHA := witnessSHAHex(flagsRaw)

	strictSchemas := map[string]any{
		"Flags": map[string]any{
			"file": "flags.json",
			"fields": []map[string]any{
				{
					"path": "rollout.a",
					"base": "int",
					"constraints": []map[string]any{
						{"kind": "range", "min_int": 0, "max_int": 100},
					},
				},
				{
					"path": "rollout.b",
					"base": "int",
					"constraints": []map[string]any{
						{"kind": "range", "min_int": 0, "max_int": 100},
					},
				},
			},
		},
	}

	tamperedSchemas := map[string]any{
		"Flags": map[string]any{
			"file": "flags.json",
			"fields": []map[string]any{
				{
					"path": "rollout.a",
					"base": "int",
					"constraints": []map[string]any{
						{"kind": "range", "min_int": 0, "max_int": 100},
					},
				},
				{
					"path": "rollout.b",
					"base": "int",
					"constraints": []map[string]any{
						{"kind": "range", "min_int": 0, "max_int": 1000},
					},
				},
			},
		},
	}

	p1 := writePlanJSON(t, dir, "p1.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA}},
		"schemas": strictSchemas,
		"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "rollout.a", "value": "10"}},
		"plan": []map[string]any{
			{
				"flow":   "setA",
				"schema": "Flags",
				"file":   "flags.json",
				"op":     "set",
				"key":    "rollout.a",
				"allow":  []string{"rollout.a"},
				"old":    "10",
				"new":    "50",
			},
		},
	})

	t.Run("schema_rule_tampering_across_plans_even_with_in_range_values", func(t *testing.T) {
		p2Tampered := writePlanJSON(t, dir, "p2_tampered_schema.json", map[string]any{
			"dry_run": true,
			"count":   1,
			"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA}},
			"schemas": tamperedSchemas,
			"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "rollout.b", "value": "10"}},
			"plan": []map[string]any{
				{
					"flow":   "setB",
					"schema": "Flags",
					"file":   "flags.json",
					"op":     "set",
					"key":    "rollout.b",
					"allow":  []string{"rollout.b"},
					"old":    "10",
					"new":    "20",
				},
			},
		})
		res, err := applyRebasePlansWithOptions([]string{p1, p2Tampered}, applyOptions{
			BaseDir:       dir,
			AllowNoPolicy: true,
			Rebase:        true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected schema rule mismatch across plans to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, flagsRaw)
	})

	t.Run("post_merge_range_violation", func(t *testing.T) {
		p2OutOfRange := writePlanJSON(t, dir, "p2_out_of_range.json", map[string]any{
			"dry_run": true,
			"count":   1,
			"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA}},
			"schemas": strictSchemas,
			"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "rollout.b", "value": "10"}},
			"plan": []map[string]any{
				{
					"flow":   "setB",
					"schema": "Flags",
					"file":   "flags.json",
					"op":     "set",
					"key":    "rollout.b",
					"allow":  []string{"rollout.b"},
					"old":    "10",
					"new":    "150",
				},
			},
		})
		res, err := applyRebasePlansWithOptions([]string{p1, p2OutOfRange}, applyOptions{
			BaseDir:       dir,
			AllowNoPolicy: true,
			Rebase:        true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected post-merge range violation to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, flagsRaw)
	})

	t.Run("post_merge_delete_required_field", func(t *testing.T) {
		p2DeleteReq := writePlanJSON(t, dir, "p2_delete_required.json", map[string]any{
			"dry_run": true,
			"count":   1,
			"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA}},
			"schemas": strictSchemas,
			"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "rollout.b", "value": "10"}},
			"plan": []map[string]any{
				{
					"flow":   "delB",
					"schema": "Flags",
					"file":   "flags.json",
					"op":     "delete",
					"key":    "rollout.b",
					"allow":  []string{"rollout.b"},
					"old":    "10",
				},
			},
		})
		res, err := applyRebasePlansWithOptions([]string{p1, p2DeleteReq}, applyOptions{
			BaseDir:       dir,
			AllowNoPolicy: true,
			Rebase:        true,
		})
		if err == nil || res.OK {
			t.Fatalf("expected deleting required field in rebase to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, flagsRaw)
	})
}

func TestIssue9AdversarialMalformedReadsFailClosed(t *testing.T) {
	dir := t.TempDir()
	cfgRaw := []byte("{\"x\":1,\"y\":2,\"z\":3}\n")
	cfgPath := filepath.Join(dir, "cfg.json")
	advIssue9WriteFile(t, cfgPath, cfgRaw)
	cfgSHA := witnessSHAHex(cfgRaw)

	schemas := map[string]any{
		"Cfg": map[string]any{
			"file": "cfg.json",
			"fields": []map[string]any{
				{"path": "x", "base": "int"},
				{"path": "y", "base": "int"},
				{"path": "z", "base": "int"},
				{"path": "opt", "base": "int", "optional": true},
			},
		},
	}

	p1 := writePlanJSON(t, dir, "p1.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files":   []map[string]any{{"schema": "Cfg", "file": "cfg.json", "sha256": cfgSHA}},
		"schemas": schemas,
		"reads":   []map[string]any{{"schema": "Cfg", "file": "cfg.json", "key": "x", "value": "1"}},
		"plan": []map[string]any{
			{
				"flow":   "setX",
				"schema": "Cfg",
				"file":   "cfg.json",
				"op":     "set",
				"key":    "x",
				"allow":  []string{"x"},
				"old":    "1",
				"new":    "11",
			},
		},
	})

	makeP2 := func(name string, reads []map[string]any) string {
		return writePlanJSON(t, dir, name, map[string]any{
			"dry_run": true,
			"count":   1,
			"files":   []map[string]any{{"schema": "Cfg", "file": "cfg.json", "sha256": cfgSHA}},
			"schemas": schemas,
			"reads":   reads,
			"plan": []map[string]any{
				{
					"flow":   "setY",
					"schema": "Cfg",
					"file":   "cfg.json",
					"op":     "set",
					"key":    "y",
					"allow":  []string{"y"},
					"old":    "2",
					"new":    "22",
				},
			},
		})
	}

	// Positive control: valid Plan 2 reads succeed under check-only rebase.
	p2Good := makeP2("p2_good.json", []map[string]any{
		{"schema": "Cfg", "file": "cfg.json", "key": "y", "value": "2"},
		{"schema": "Cfg", "file": "cfg.json", "key": "opt", "missing": true},
	})
	if res, err := applyRebasePlansWithOptions([]string{p1, p2Good}, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		Rebase:        true,
	}); err != nil || !res.OK {
		t.Fatalf("positive control for valid reads failed: res=%+v err=%v", res, err)
	}

	cases := []struct {
		name  string
		reads []map[string]any
	}{
		{
			name: "duplicate_schema_and_key",
			reads: []map[string]any{
				{"schema": "Cfg", "file": "cfg.json", "key": "z", "value": "3"},
				{"schema": "Cfg", "file": "cfg.json", "key": "z", "value": "3"},
			},
		},
		{
			name: "missing_true_with_non_empty_value",
			reads: []map[string]any{
				{"schema": "Cfg", "file": "cfg.json", "key": "opt", "missing": true, "value": "42"},
			},
		},
		{
			name: "non_missing_with_invalid_json_value",
			reads: []map[string]any{
				{"schema": "Cfg", "file": "cfg.json", "key": "z", "value": "{not-json"},
			},
		},
		{
			name: "unknown_schema_in_reads",
			reads: []map[string]any{
				{"schema": "GhostSchema", "file": "ghost.json", "key": "z", "value": "3"},
			},
		},
		{
			name: "reads_file_mismatches_schema_file",
			reads: []map[string]any{
				{"schema": "Cfg", "file": "other.json", "key": "z", "value": "3"},
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p2Bad := makeP2("p2_"+tc.name+".json", tc.reads)
			res, err := applyRebasePlansWithOptions([]string{p1, p2Bad}, applyOptions{
				BaseDir:       dir,
				AllowNoPolicy: true,
				Rebase:        true,
			})
			if err == nil || res.OK {
				t.Fatalf("expected malformed reads %q to fail closed, got res=%+v err=%v", tc.name, res, err)
			}
			advIssue9AssertBytesEqual(t, cfgPath, cfgRaw)
		})
	}
}

func TestIssue9AdversarialTwoStateInvariantCrossKeyCoupling(t *testing.T) {
	dir := t.TempDir()
	flagsRaw := []byte("{\"killswitch\":{\"payments\":false},\"rollout\":{\"a\":0}}\n")
	flagsPath := filepath.Join(dir, "flags.json")
	advIssue9WriteFile(t, flagsPath, flagsRaw)
	flagsSHA := witnessSHAHex(flagsRaw)

	schemas := map[string]any{
		"Flags": map[string]any{
			"file": "flags.json",
			"fields": []map[string]any{
				{"path": "killswitch.payments", "base": "bool"},
				{"path": "rollout.a", "base": "int"},
			},
		},
	}

	policyPath := writePlanJSON(t, dir, "policy.json", map[string]any{
		"policy_version": 2,
		"allowed_files":  []string{"flags.json"},
		"schemas":        schemas,
		"invariants": []map[string]any{
			{
				"name":    "killswitch_halts_rollout",
				"expr":    "new(Flags.killswitch.payments) => new(Flags.rollout.a) == 0",
				"schemas": []string{"Flags"},
			},
		},
	})

	// Plan 1: flips killswitch.payments = true (valid alone on S0 because rollout.a == 0).
	p1 := writePlanJSON(t, dir, "p1_killswitch.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA}},
		"schemas": schemas,
		"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "killswitch.payments", "value": "false"}},
		"plan": []map[string]any{
			{
				"flow":   "enableKillswitch",
				"schema": "Flags",
				"file":   "flags.json",
				"op":     "set",
				"key":    "killswitch.payments",
				"allow":  []string{"killswitch.payments"},
				"old":    "false",
				"new":    "true",
			},
		},
	})

	// Plan 2: raises rollout.a = 10 (valid alone on S0 because killswitch.payments == false).
	p2 := writePlanJSON(t, dir, "p2_rollout.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA}},
		"schemas": schemas,
		"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "rollout.a", "value": "0"}},
		"plan": []map[string]any{
			{
				"flow":   "raiseRollout",
				"schema": "Flags",
				"file":   "flags.json",
				"op":     "set",
				"key":    "rollout.a",
				"allow":  []string{"rollout.a"},
				"old":    "0",
				"new":    "10",
			},
		},
	})

	// Positive controls: both plans independently satisfy the invariant on S0.
	if res, err := applyPlanWithOptions(p1, applyOptions{BaseDir: dir, PolicyPath: policyPath, CheckOnly: true}); err != nil || !res.OK {
		t.Fatalf("positive control failed for p1 alone: res=%+v err=%v", res, err)
	}
	if res, err := applyPlanWithOptions(p2, applyOptions{BaseDir: dir, PolicyPath: policyPath, CheckOnly: true}); err != nil || !res.OK {
		t.Fatalf("positive control failed for p2 alone: res=%+v err=%v", res, err)
	}

	// Combining both disjoint plans creates write-skew violating the 2-state invariant in either order.
	for _, tc := range []struct {
		name  string
		plans []string
	}{
		{"p1_then_p2", []string{p1, p2}},
		{"p2_then_p1", []string{p2, p1}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			res, err := applyRebasePlansWithOptions(tc.plans, applyOptions{
				BaseDir:    dir,
				PolicyPath: policyPath,
				Rebase:     true,
			})
			if err == nil || res.OK {
				t.Fatalf("expected cross-key invariant write-skew (%s) to fail closed, got res=%+v err=%v", tc.name, res, err)
			}
			advIssue9AssertBytesEqual(t, flagsPath, flagsRaw)
		})
	}
}

func TestIssue9AdversarialRebaseAfterWrongAncestorRollbackPlan(t *testing.T) {
	dir := t.TempDir()
	s0Raw := []byte("{\"a\":1,\"b\":10}\n")
	flagsPath := filepath.Join(dir, "flags.json")
	advIssue9WriteFile(t, flagsPath, s0Raw)
	s0SHA := witnessSHAHex(s0Raw)
	wrongAncSHA := witnessSHAHex([]byte("{\"a\":999,\"b\":10}\n"))

	schemas := map[string]any{
		"Flags": map[string]any{
			"file": "flags.json",
			"fields": []map[string]any{
				{"path": "a", "base": "int"},
				{"path": "b", "base": "int"},
			},
		},
	}

	// Step 1: Apply Plan 1 (S0 -> S1) and capture genuine rollback plan with base_files = S0.
	p1Path := writePlanJSON(t, dir, "p1.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": s0SHA}},
		"schemas": schemas,
		"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "a", "value": "1"}},
		"plan": []map[string]any{
			{
				"flow":   "setA",
				"schema": "Flags",
				"file":   "flags.json",
				"op":     "set",
				"key":    "a",
				"allow":  []string{"a"},
				"old":    "1",
				"new":    "2",
			},
		},
	})
	rbPath := filepath.Join(dir, "p1_rollback.json")
	if res, err := applyPlanWithOptions(p1Path, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		RollbackOut:   rbPath,
	}); err != nil || !res.OK {
		t.Fatalf("apply p1 failed: res=%+v err=%v", res, err)
	}

	s1Bytes, err := os.ReadFile(flagsPath)
	if err != nil {
		t.Fatalf("read S1 flags.json: %v", err)
	}

	// Plan 2 generated legitimately from S0 (disjoint key b).
	p2ValidPath := writePlanJSON(t, dir, "p2_valid.json", map[string]any{
		"dry_run": true,
		"count":   1,
		"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": s0SHA}},
		"schemas": schemas,
		"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "b", "value": "10"}},
		"plan": []map[string]any{
			{
				"flow":   "setB",
				"schema": "Flags",
				"file":   "flags.json",
				"op":     "set",
				"key":    "b",
				"allow":  []string{"b"},
				"old":    "10",
				"new":    "20",
			},
		},
	})

	// Positive control: genuine rbPath + genuine p2Valid succeeds in check-only mode.
	if res, err := applyPlanWithOptions(p2ValidPath, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
		RebaseAfter:   rbPath,
	}); err != nil || !res.OK {
		t.Fatalf("positive control --rebase-after with matching ancestor failed: res=%+v err=%v", res, err)
	}

	t.Run("plan2_base_sha_disagrees_with_rollback_base_files", func(t *testing.T) {
		p2WrongAnc := writePlanJSON(t, dir, "p2_wrong_anc.json", map[string]any{
			"dry_run": true,
			"count":   1,
			"files":   []map[string]any{{"schema": "Flags", "file": "flags.json", "sha256": wrongAncSHA}},
			"schemas": schemas,
			"reads":   []map[string]any{{"schema": "Flags", "file": "flags.json", "key": "b", "value": "10"}},
			"plan": []map[string]any{
				{
					"flow":   "setB",
					"schema": "Flags",
					"file":   "flags.json",
					"op":     "set",
					"key":    "b",
					"allow":  []string{"b"},
					"old":    "10",
					"new":    "20",
				},
			},
		})
		res, err := applyPlanWithOptions(p2WrongAnc, applyOptions{
			BaseDir:       dir,
			AllowNoPolicy: true,
			RebaseAfter:   rbPath,
		})
		if err == nil || res.OK {
			t.Fatalf("expected --rebase-after with wrong plan2 ancestor to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, s1Bytes)
	})

	t.Run("rollback_base_files_tampered_to_wrong_ancestor", func(t *testing.T) {
		rbRaw, err := os.ReadFile(rbPath)
		if err != nil {
			t.Fatalf("read rollback plan: %v", err)
		}
		var rbDoc map[string]any
		if err := json.Unmarshal(rbRaw, &rbDoc); err != nil {
			t.Fatalf("unmarshal rollback plan: %v", err)
		}
		baseFiles, ok := rbDoc["base_files"].([]any)
		if !ok || len(baseFiles) == 0 {
			t.Fatalf("expected rollback plan to contain non-empty base_files, got %#v", rbDoc["base_files"])
		}
		bf0, ok := baseFiles[0].(map[string]any)
		if !ok {
			t.Fatalf("unexpected base_files[0] shape: %T", baseFiles[0])
		}
		bf0["sha256"] = wrongAncSHA
		tamperedRbPath := writePlanJSON(t, dir, "p1_rollback_tampered.json", rbDoc)

		res, err := applyPlanWithOptions(p2ValidPath, applyOptions{
			BaseDir:       dir,
			AllowNoPolicy: true,
			RebaseAfter:   tamperedRbPath,
		})
		if err == nil || res.OK {
			t.Fatalf("expected --rebase-after with tampered rollback base_files to fail closed, got res=%+v err=%v", res, err)
		}
		advIssue9AssertBytesEqual(t, flagsPath, s1Bytes)

		code := runCLI([]string{"--dir", dir, "--allow-no-policy", "--rebase-after", tamperedRbPath, p2ValidPath})
		if code == 0 {
			t.Fatalf("expected non-zero CLI exit code for tampered --rebase-after ancestor, got 0")
		}
		advIssue9AssertBytesEqual(t, flagsPath, s1Bytes)
	})
}

func TestIssue9AdversarialMultiFileRebaseAtomicityAndUnifiedRollback(t *testing.T) {
	dir := t.TempDir()
	origA := []byte("{\"alpha\":1}\n")
	origB := []byte("{\"x\":10,\"y\":20}\n")
	origC := []byte("{\"gamma\":100}\n")

	pathA := filepath.Join(dir, "fileA.json")
	pathB := filepath.Join(dir, "fileB.json")
	pathC := filepath.Join(dir, "fileC.json")
	advIssue9WriteFile(t, pathA, origA)
	advIssue9WriteFile(t, pathB, origB)
	advIssue9WriteFile(t, pathC, origC)

	shaA := witnessSHAHex(origA)
	shaB := witnessSHAHex(origB)
	shaC := witnessSHAHex(origC)

	schemaA := map[string]any{
		"file":   "fileA.json",
		"fields": []map[string]any{{"path": "alpha", "base": "int"}},
	}
	schemaB := map[string]any{
		"file": "fileB.json",
		"fields": []map[string]any{
			{"path": "x", "base": "int"},
			{"path": "y", "base": "int"},
		},
	}
	schemaC := map[string]any{
		"file": "fileC.json",
		"fields": []map[string]any{
			{
				"path": "gamma",
				"base": "int",
				"constraints": []map[string]any{
					{"kind": "range", "min_int": 0, "max_int": 200},
				},
			},
		},
	}

	// Plan 1 modifies fileA.json (alpha: 1->2) and fileB.json (x: 10->11).
	p1 := writePlanJSON(t, dir, "p1_ab.json", map[string]any{
		"dry_run": true,
		"count":   2,
		"files": []map[string]any{
			{"schema": "A", "file": "fileA.json", "sha256": shaA},
			{"schema": "B", "file": "fileB.json", "sha256": shaB},
		},
		"schemas": map[string]any{"A": schemaA, "B": schemaB},
		"reads": []map[string]any{
			{"schema": "A", "file": "fileA.json", "key": "alpha", "value": "1"},
			{"schema": "B", "file": "fileB.json", "key": "x", "value": "10"},
		},
		"plan": []map[string]any{
			{
				"flow":   "flowAB",
				"schema": "A",
				"file":   "fileA.json",
				"op":     "set",
				"key":    "alpha",
				"allow":  []string{"alpha"},
				"old":    "1",
				"new":    "2",
			},
			{
				"flow":   "flowAB",
				"schema": "B",
				"file":   "fileB.json",
				"op":     "set",
				"key":    "x",
				"allow":  []string{"x"},
				"old":    "10",
				"new":    "11",
			},
		},
	})

	// Part 1: Plan 2 modifies fileB.json (y: 20->21) validly, but violates range on fileC.json (gamma: 100->999).
	// Failure on fileC.json must leave fileA.json, fileB.json, and fileC.json 100% untouched on disk.
	p2Bad := writePlanJSON(t, dir, "p2_bc_bad.json", map[string]any{
		"dry_run": true,
		"count":   2,
		"files": []map[string]any{
			{"schema": "B", "file": "fileB.json", "sha256": shaB},
			{"schema": "C", "file": "fileC.json", "sha256": shaC},
		},
		"schemas": map[string]any{"B": schemaB, "C": schemaC},
		"reads": []map[string]any{
			{"schema": "B", "file": "fileB.json", "key": "y", "value": "20"},
			{"schema": "C", "file": "fileC.json", "key": "gamma", "value": "100"},
		},
		"plan": []map[string]any{
			{
				"flow":   "flowBC",
				"schema": "B",
				"file":   "fileB.json",
				"op":     "set",
				"key":    "y",
				"allow":  []string{"y"},
				"old":    "20",
				"new":    "21",
			},
			{
				"flow":   "flowBC",
				"schema": "C",
				"file":   "fileC.json",
				"op":     "set",
				"key":    "gamma",
				"allow":  []string{"gamma"},
				"old":    "100",
				"new":    "999",
			},
		},
	})

	badRbPath := filepath.Join(dir, "should_not_emit_rollback.json")
	badRes, badErr := applyRebasePlansWithOptions([]string{p1, p2Bad}, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		RollbackOut:   badRbPath,
		Rebase:        true,
	})
	if badErr == nil || badRes.OK {
		t.Fatalf("expected failure on fileC.json to abort multi-file rebase, got res=%+v err=%v", badRes, badErr)
	}
	if badRes.RollbackFile != "" {
		t.Fatalf("expected empty RollbackFile on failed rebase, got %q", badRes.RollbackFile)
	}
	advIssue9AssertBytesEqual(t, pathA, origA)
	advIssue9AssertBytesEqual(t, pathB, origB)
	advIssue9AssertBytesEqual(t, pathC, origC)

	// Part 2: Plan 2 modifies fileB.json (y: 20->21) and fileC.json (gamma: 100->150) validly.
	// Multi-file rebase succeeds across all 3 files and unified rollback restores all 3 files cleanly.
	p2Good := writePlanJSON(t, dir, "p2_bc_good.json", map[string]any{
		"dry_run": true,
		"count":   2,
		"files": []map[string]any{
			{"schema": "B", "file": "fileB.json", "sha256": shaB},
			{"schema": "C", "file": "fileC.json", "sha256": shaC},
		},
		"schemas": map[string]any{"B": schemaB, "C": schemaC},
		"reads": []map[string]any{
			{"schema": "B", "file": "fileB.json", "key": "y", "value": "20"},
			{"schema": "C", "file": "fileC.json", "key": "gamma", "value": "100"},
		},
		"plan": []map[string]any{
			{
				"flow":   "flowBC",
				"schema": "B",
				"file":   "fileB.json",
				"op":     "set",
				"key":    "y",
				"allow":  []string{"y"},
				"old":    "20",
				"new":    "21",
			},
			{
				"flow":   "flowBC",
				"schema": "C",
				"file":   "fileC.json",
				"op":     "set",
				"key":    "gamma",
				"allow":  []string{"gamma"},
				"old":    "100",
				"new":    "150",
			},
		},
	})

	unifiedRbPath := filepath.Join(dir, "unified_rollback.json")
	res, err := applyRebasePlansWithOptions([]string{p1, p2Good}, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		RollbackOut:   unifiedRbPath,
		Rebase:        true,
	})
	if err != nil || !res.OK {
		t.Fatalf("expected valid 3-file rebase to succeed, got res=%+v err=%v", res, err)
	}
	if !res.Rebased || res.PlansApplied != 2 || res.Applied != 4 || len(res.Files) != 3 || res.RollbackFile != unifiedRbPath {
		t.Fatalf("unexpected multi-file rebase result metadata: %+v", res)
	}

	advIssue9AssertJSONPath(t, pathA, "alpha", "2")
	advIssue9AssertJSONPath(t, pathB, "x", "11")
	advIssue9AssertJSONPath(t, pathB, "y", "21")
	advIssue9AssertJSONPath(t, pathC, "gamma", "150")

	rbRes, rbErr := applyPlanWithOptions(unifiedRbPath, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		Rollback:      true,
	})
	if rbErr != nil || !rbRes.OK {
		t.Fatalf("unified multi-file rollback failed: res=%+v err=%v", rbRes, rbErr)
	}

	advIssue9AssertJSONPath(t, pathA, "alpha", "1")
	advIssue9AssertJSONPath(t, pathB, "x", "10")
	advIssue9AssertJSONPath(t, pathB, "y", "20")
	advIssue9AssertJSONPath(t, pathC, "gamma", "100")
}
