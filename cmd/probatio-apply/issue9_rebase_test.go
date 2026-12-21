package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"probatio-ire/runtime/rt"
)

func makeIssue9FlagsFixtures(t *testing.T) (dir, flagsPath, polPath, flagsSHA string, origFlags []byte, schemas map[string]any) {
	t.Helper()
	dir = t.TempDir()
	// Includes an undeclared key ("_comment_unmanaged") to verify verbatim preservation.
	origFlags = []byte("{\n  \"_comment_unmanaged\": \"keep-me-verbatim\",\n  \"freeze\": false,\n  \"killswitch\": {\n    \"payments\": false\n  },\n  \"rollout\": {\n    \"a\": 10,\n    \"b\": 10\n  }\n}\n")
	flagsPath = filepath.Join(dir, "flags.json")
	if err := os.WriteFile(flagsPath, origFlags, 0o600); err != nil {
		t.Fatal(err)
	}
	flagsSHA = witnessSHAHex(origFlags)
	schemas = map[string]any{
		"Flags": map[string]any{
			"file": "flags.json",
			"fields": []map[string]any{
				{"path": "freeze", "base": "bool"},
				{"path": "killswitch.payments", "base": "bool"},
				{"path": "rollout.a", "base": "int", "constraints": []map[string]any{{"kind": "range", "min_int": 0, "max_int": 100}}},
				{"path": "rollout.b", "base": "int", "constraints": []map[string]any{{"kind": "range", "min_int": 0, "max_int": 100}}},
				{"path": "note", "base": "string", "optional": true},
			},
		},
	}
	polPath = writePlanJSON(t, dir, "policy.json", map[string]any{
		"policy_version": 2,
		"allowed_files":  []string{"flags.json"},
		"allowed_writes": map[string][]string{"Flags": {"freeze", "killswitch.payments", "rollout.a", "rollout.b", "note"}},
		"flow_writes": map[string][]string{
			"updateA":    {"Flags.rollout.a"},
			"updateB":    {"Flags.rollout.b"},
			"updateNote": {"Flags.note"},
			"flipFreeze": {"Flags.freeze"},
			"flipKill":   {"Flags.killswitch.payments"},
		},
		"flow_required_tags": map[string][]string{
			"updateA": {"GateChecked"},
			"updateB": {"GateChecked"},
		},
		"invariants": []map[string]any{
			{
				"name":    "KillSwitchZeroA",
				"expr":    "new(Flags.killswitch.payments) => new(Flags.rollout.a) == 0",
				"schemas": []string{"Flags"},
			},
			{
				"name":    "BoundedCompositeStep",
				"expr":    "new(Flags.rollout.a) + new(Flags.rollout.b) <= old(Flags.rollout.a) + old(Flags.rollout.b) + 25",
				"schemas": []string{"Flags"},
			},
		},
		"schemas": schemas,
	})
	return dir, flagsPath, polPath, flagsSHA, origFlags, schemas
}

func makeIssue9PlanDoc(flagsSHA string, schemas map[string]any, reads []map[string]any, ops []map[string]any, witnesses []map[string]any) map[string]any {
	doc := map[string]any{
		"dry_run": true,
		"count":   len(ops),
		"files": []map[string]any{
			{"schema": "Flags", "file": "flags.json", "sha256": flagsSHA},
		},
		"schemas": schemas,
		"plan":    ops,
	}
	if reads != nil {
		doc["reads"] = reads
	}
	if witnesses != nil {
		doc["witnesses"] = witnesses
	}
	return doc
}

func gateWitness(flagsSHA string) map[string]any {
	return map[string]any{
		"id":          "w_gate",
		"tag":         "GateChecked",
		"flow":        "ensureGate",
		"file_sha256": map[string]string{"flags.json": flagsSHA},
		"reads": map[string]string{
			"Flags.freeze":              "false",
			"Flags.killswitch.payments": "false",
		},
		"proves": "Flags.freeze == false && Flags.killswitch.payments == false",
		"scope":  "d=0|12:Flags.freeze=0;25:Flags.killswitch.payments=0;",
	}
}

func TestIssue9BatchRebaseDisjointJSONAndUnifiedRollback(t *testing.T) {
	dir, flagsPath, polPath, flagsSHA, origFlags, schemas := makeIssue9FlagsFixtures(t)

	plan1Path := writePlanJSON(t, dir, "plan1.json", makeIssue9PlanDoc(
		flagsSHA,
		schemas,
		[]map[string]any{
			{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
			{"schema": "Flags", "file": "flags.json", "key": "killswitch.payments", "value": "false"},
		},
		[]map[string]any{
			{
				"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set",
				"key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "20",
				"origin": "p1.ire:1", "witness_refs": []string{"w_gate"},
			},
		},
		[]map[string]any{gateWitness(flagsSHA)},
	))
	plan2Path := writePlanJSON(t, dir, "plan2.json", makeIssue9PlanDoc(
		flagsSHA,
		schemas,
		[]map[string]any{
			{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
			{"schema": "Flags", "file": "flags.json", "key": "killswitch.payments", "value": "false"},
		},
		[]map[string]any{
			{
				"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set",
				"key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "25",
				"origin": "p2.ire:1", "witness_refs": []string{"w_gate"},
			},
		},
		[]map[string]any{gateWitness(flagsSHA)},
	))

	// --check-only must validate without modifying disk.
	chkRes, err := applyRebasePlansWithOptions([]string{plan1Path, plan2Path}, applyOptions{
		BaseDir: dir, PolicyPath: polPath, Rebase: true, CheckOnly: true,
	})
	if err != nil || !chkRes.OK || !chkRes.Rebased || chkRes.PlansApplied != 2 || chkRes.Applied != 2 {
		t.Fatalf("check-only batch rebase failed: err=%v res=%+v", err, chkRes)
	}
	afterChk, _ := os.ReadFile(flagsPath)
	if !bytes.Equal(afterChk, origFlags) {
		t.Fatalf("check-only mutated flags.json")
	}

	// Real apply with --rollback-out generates unified S2 -> S0 rollback plan.
	rbPath := filepath.Join(dir, "unified_rollback.json")
	res, err := applyRebasePlansWithOptions([]string{plan1Path, plan2Path}, applyOptions{
		BaseDir: dir, PolicyPath: polPath, Rebase: true, RollbackOut: rbPath,
	})
	if err != nil || !res.OK || !res.Rebased || res.PlansApplied != 2 || res.Applied != 2 || res.RollbackFile != rbPath {
		t.Fatalf("batch rebase apply failed: err=%v res=%+v", err, res)
	}
	mergedRaw, err := os.ReadFile(flagsPath)
	if err != nil {
		t.Fatal(err)
	}
	tree, err := rt.ParseStrictJSON(mergedRaw)
	if err != nil {
		t.Fatalf("merged JSON invalid: %v", err)
	}
	if n, ok := tree.GetPath("rollout.a"); !ok || string(n.Bytes()) != "20" {
		t.Fatalf("expected rollout.a=20, got %v (%v)", n, ok)
	}
	if n, ok := tree.GetPath("rollout.b"); !ok || string(n.Bytes()) != "25" {
		t.Fatalf("expected rollout.b=25, got %v (%v)", n, ok)
	}
	if n, ok := tree.GetPath("_comment_unmanaged"); !ok || n.Str != "keep-me-verbatim" {
		t.Fatalf("undeclared key was not preserved: %s", string(mergedRaw))
	}

	// Apply unified rollback under the same strict policy -> restores exact S0.
	rbRes, err := applyPlanWithOptions(rbPath, applyOptions{
		BaseDir: dir, PolicyPath: polPath, Rollback: true,
	})
	if err != nil || !rbRes.OK || rbRes.Applied != 2 {
		t.Fatalf("unified rollback failed: err=%v res=%+v", err, rbRes)
	}
	restoredRaw, _ := os.ReadFile(flagsPath)
	if !bytes.Equal(restoredRaw, origFlags) {
		t.Fatalf("unified rollback did not restore exact S0:\ngot:\n%s\nwant:\n%s", restoredRaw, origFlags)
	}
}

func TestIssue9PostApplyRebaseAfterRollbackAndForwardPlanAndChained3Way(t *testing.T) {
	t.Run("rebase_after_rollback_plan_and_3way_chain", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, origFlags, schemas := makeIssue9FlagsFixtures(t)
		plan1Path := writePlanJSON(t, dir, "plan1.json", makeIssue9PlanDoc(
			flagsSHA, schemas,
			[]map[string]any{{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"}},
			[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "20", "origin": "p1:1", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		plan2Path := writePlanJSON(t, dir, "plan2.json", makeIssue9PlanDoc(
			flagsSHA, schemas,
			[]map[string]any{{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"}},
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "20", "origin": "p2:1", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		plan3Path := writePlanJSON(t, dir, "plan3.json", makeIssue9PlanDoc(
			flagsSHA, schemas,
			[]map[string]any{{"schema": "Flags", "file": "flags.json", "key": "note", "missing": true}},
			[]map[string]any{{"flow": "updateNote", "schema": "Flags", "file": "flags.json", "op": "set", "key": "note", "allow": []string{"note"}, "new": `"hello"`, "origin": "p3:1"}},
			nil,
		))

		// Step 1: Apply plan1 normally with --rollback-out rb1.json.
		rb1Path := filepath.Join(dir, "rb1.json")
		if _, err := applyPlanWithOptions(plan1Path, applyOptions{BaseDir: dir, PolicyPath: polPath, RollbackOut: rb1Path}); err != nil {
			t.Fatalf("apply plan1: %v", err)
		}
		// Direct apply of plan2 without --rebase-after must fail SHA-256 conflict.
		if _, err := applyPlanWithOptions(plan2Path, applyOptions{BaseDir: dir, PolicyPath: polPath}); err == nil || !strings.Contains(err.Error(), "conflict") {
			t.Fatalf("expected direct plan2 apply to fail sha256 conflict, got %v", err)
		}

		// Step 2: Rebase plan2 after rb1.json, producing unified rb12.json (S2 -> S0).
		rb12Path := filepath.Join(dir, "rb12.json")
		res2, err := applyPlanWithOptions(plan2Path, applyOptions{
			BaseDir: dir, PolicyPath: polPath, RebaseAfter: rb1Path, RollbackOut: rb12Path,
		})
		if err != nil || !res2.OK || !res2.Rebased {
			t.Fatalf("rebase-after rb1 failed: err=%v res=%+v", err, res2)
		}

		// Step 3: Chain plan3 after unified rb12.json, producing unified rb123.json (S3 -> S0).
		rb123Path := filepath.Join(dir, "rb123.json")
		res3, err := applyPlanWithOptions(plan3Path, applyOptions{
			BaseDir: dir, PolicyPath: polPath, RebaseAfter: rb12Path, RollbackOut: rb123Path,
		})
		if err != nil || !res3.OK || !res3.Rebased {
			t.Fatalf("chained 3-way rebase-after rb12 failed: err=%v res=%+v", err, res3)
		}
		rawS3, _ := os.ReadFile(flagsPath)
		treeS3, _ := rt.ParseStrictJSON(rawS3)
		if n, _ := treeS3.GetPath("rollout.a"); string(n.Bytes()) != "20" {
			t.Fatalf("S3 rollout.a = %s, want 20", n.Bytes())
		}
		if n, _ := treeS3.GetPath("rollout.b"); string(n.Bytes()) != "20" {
			t.Fatalf("S3 rollout.b = %s, want 20", n.Bytes())
		}
		if n, _ := treeS3.GetPath("note"); n == nil || n.Str != "hello" {
			t.Fatalf("S3 note = %v, want hello", n)
		}

		// Apply unified rb123.json -> restores exact original S0 in a single rollback.
		if rbRes, err := applyPlanWithOptions(rb123Path, applyOptions{BaseDir: dir, PolicyPath: polPath, Rollback: true}); err != nil || !rbRes.OK || rbRes.Applied != 3 {
			t.Fatalf("unified 3-way rollback failed: err=%v res=%+v", err, rbRes)
		}
		restored, _ := os.ReadFile(flagsPath)
		if !bytes.Equal(restored, origFlags) {
			t.Fatalf("unified 3-way rollback did not restore S0:\ngot:\n%s\nwant:\n%s", restored, origFlags)
		}
	})

	t.Run("rebase_after_forward_plan1_directly", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, origFlags, schemas := makeIssue9FlagsFixtures(t)
		plan1Path := writePlanJSON(t, dir, "plan1.json", makeIssue9PlanDoc(
			flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "20", "origin": "p1:1", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		plan2Path := writePlanJSON(t, dir, "plan2.json", makeIssue9PlanDoc(
			flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "20", "origin": "p2:1", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))

		if _, err := applyPlanWithOptions(plan1Path, applyOptions{BaseDir: dir, PolicyPath: polPath}); err != nil {
			t.Fatalf("apply plan1: %v", err)
		}
		rbUnified := filepath.Join(dir, "rb_unified.json")
		res, err := applyPlanWithOptions(plan2Path, applyOptions{
			BaseDir: dir, PolicyPath: polPath, RebaseAfter: plan1Path, RollbackOut: rbUnified,
		})
		if err != nil || !res.OK || !res.Rebased {
			t.Fatalf("rebase-after forward plan1 failed: err=%v res=%+v", err, res)
		}
		// Unified rollback restores S0.
		if _, err := applyPlanWithOptions(rbUnified, applyOptions{BaseDir: dir, PolicyPath: polPath, Rollback: true}); err != nil {
			t.Fatalf("rollback from forward-plan rebase failed: %v", err)
		}
		restored, _ := os.ReadFile(flagsPath)
		if !bytes.Equal(restored, origFlags) {
			t.Fatalf("restored mismatch:\ngot:\n%s\nwant:\n%s", restored, origFlags)
		}
	})
}

func TestIssue9NonJSONBidirectionalLensRebasePreservesCommentsAndEOL(t *testing.T) {
	cases := []struct {
		name     string
		fileName string
		schema   string
		orig     string
		key1     string
		old1     string
		new1     string
		key2     string
		old2     string
		new2     string
		wantSub1 string
		wantSub2 string
		comment  string
	}{
		{
			name:     "env_crlf",
			fileName: ".env",
			schema:   "EnvCfg",
			orig:     "# top comment\r\nAPP_A=10 # inline A\r\nUNMANAGED_SECRET=keep\r\nAPP_B=20\r\n",
			key1:     "APP_A", old1: "10", new1: "15",
			key2:     "APP_B", old2: "20", new2: "25",
			wantSub1: "APP_A=15 # inline A\r\n",
			wantSub2: "APP_B=25\r\n",
			comment:  "UNMANAGED_SECRET=keep\r\n",
		},
		{
			name:     "toml_comments",
			fileName: "config.toml",
			schema:   "TomlCfg",
			orig:     "# header comment\n[rollout]\na = 10 # keep a comment\nb = 20\n# unmanaged block\n[extra]\nkeep = \"yes\"\n",
			key1:     "rollout.a", old1: "10", new1: "15",
			key2:     "rollout.b", old2: "20", new2: "25",
			wantSub1: "a = 15 # keep a comment\n",
			wantSub2: "b = 25\n",
			comment:  "# unmanaged block\n[extra]\nkeep = \"yes\"\n",
		},
		{
			name:     "yaml_comments",
			fileName: "config.yaml",
			schema:   "YamlCfg",
			orig:     "# yaml header\nrollout:\n  a: 10 # keep yaml comment\n  b: 20\nunmanaged:\n  flag: true\n",
			key1:     "rollout.a", old1: "10", new1: "15",
			key2:     "rollout.b", old2: "20", new2: "25",
			wantSub1: "a: 15 # keep yaml comment\n",
			wantSub2: "b: 25\n",
			comment:  "unmanaged:\n  flag: true\n",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			fp := filepath.Join(dir, tc.fileName)
			if err := os.WriteFile(fp, []byte(tc.orig), 0o600); err != nil {
				t.Fatal(err)
			}
			sha := witnessSHAHex([]byte(tc.orig))
			schemas := map[string]any{
				tc.schema: map[string]any{
					"file": tc.fileName,
					"fields": []map[string]any{
						{"path": tc.key1, "base": "int"},
						{"path": tc.key2, "base": "int"},
					},
				},
			}
			polPath := writePlanJSON(t, dir, "policy.json", map[string]any{
				"policy_version": 2,
				"allowed_files":  []string{tc.fileName},
				"allowed_writes": map[string][]string{tc.schema: {tc.key1, tc.key2}},
				"schemas":        schemas,
			})
			p1 := writePlanJSON(t, dir, "p1.json", map[string]any{
				"dry_run": true, "count": 1,
				"files":   []map[string]any{{"schema": tc.schema, "file": tc.fileName, "sha256": sha}},
				"schemas": schemas,
				"reads":   []any{},
				"plan": []map[string]any{
					{"flow": "f1", "schema": tc.schema, "file": tc.fileName, "op": "set", "key": tc.key1, "allow": []string{tc.key1}, "old": tc.old1, "new": tc.new1},
				},
			})
			p2 := writePlanJSON(t, dir, "p2.json", map[string]any{
				"dry_run": true, "count": 1,
				"files":   []map[string]any{{"schema": tc.schema, "file": tc.fileName, "sha256": sha}},
				"schemas": schemas,
				"reads":   []any{},
				"plan": []map[string]any{
					{"flow": "f2", "schema": tc.schema, "file": tc.fileName, "op": "set", "key": tc.key2, "allow": []string{tc.key2}, "old": tc.old2, "new": tc.new2},
				},
			})
			rbPath := filepath.Join(dir, "rb.json")
			if res, err := applyRebasePlansWithOptions([]string{p1, p2}, applyOptions{
				BaseDir: dir, PolicyPath: polPath, Rebase: true, RollbackOut: rbPath,
			}); err != nil || !res.OK {
				t.Fatalf("non-JSON rebase failed: err=%v res=%+v", err, res)
			}
			got, _ := os.ReadFile(fp)
			sGot := string(got)
			if !strings.Contains(sGot, tc.wantSub1) || !strings.Contains(sGot, tc.wantSub2) || !strings.Contains(sGot, tc.comment) {
				t.Fatalf("bidirectional lens did not preserve comments/EOL/values:\n%s", sGot)
			}
			// Unified rollback must restore exact byte-for-byte original content.
			if _, err := applyPlanWithOptions(rbPath, applyOptions{BaseDir: dir, PolicyPath: polPath, Rollback: true}); err != nil {
				t.Fatalf("non-JSON unified rollback failed: %v", err)
			}
			restored, _ := os.ReadFile(fp)
			if string(restored) != tc.orig {
				t.Fatalf("non-JSON unified rollback mismatch:\ngot:\n%q\nwant:\n%q", string(restored), tc.orig)
			}
		})
	}
}

func TestIssue9FailClosedConflictAndSecurityCases(t *testing.T) {
	assertUnchanged := func(t *testing.T, flagsPath string, orig []byte) {
		t.Helper()
		cur, err := os.ReadFile(flagsPath)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(cur, orig) {
			t.Fatalf("file was mutated despite fail-closed rejection:\n%s", string(cur))
		}
	}

	t.Run("same_key_write_write_conflict", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, orig, schemas := makeIssue9FlagsFixtures(t)
		p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "15", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		p2 := writePlanJSON(t, dir, "p2.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "20", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		if _, err := applyRebasePlansWithOptions([]string{p1, p2}, applyOptions{BaseDir: dir, PolicyPath: polPath, Rebase: true}); err == nil || !strings.Contains(err.Error(), "write-write") {
			t.Fatalf("expected write-write conflict, got %v", err)
		}
		assertUnchanged(t, flagsPath, orig)
	})

	t.Run("read_set_interference_existing_key", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, orig, schemas := makeIssue9FlagsFixtures(t)
		p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "flipFreeze", "schema": "Flags", "file": "flags.json", "op": "set", "key": "freeze", "allow": []string{"freeze"}, "old": "false", "new": "true"}},
			nil,
		))
		// p2 has no witness, only a normal Plan v2 read on Flags.freeze, writing unrelated Flags.note.
		p2 := writePlanJSON(t, dir, "p2.json", makeIssue9PlanDoc(flagsSHA, schemas,
			[]map[string]any{{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"}},
			[]map[string]any{{"flow": "updateNote", "schema": "Flags", "file": "flags.json", "op": "set", "key": "note", "allow": []string{"note"}, "new": `"ok"`}},
			nil,
		))
		if _, err := applyRebasePlansWithOptions([]string{p1, p2}, applyOptions{BaseDir: dir, PolicyPath: polPath, Rebase: true}); err == nil || !strings.Contains(err.Error(), "write-read") {
			t.Fatalf("expected write-read conflict, got %v", err)
		}
		assertUnchanged(t, flagsPath, orig)
	})

	t.Run("read_set_interference_missing_optional_key_created", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, orig, schemas := makeIssue9FlagsFixtures(t)
		p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateNote", "schema": "Flags", "file": "flags.json", "op": "set", "key": "note", "allow": []string{"note"}, "new": `"created"`}},
			nil,
		))
		p2 := writePlanJSON(t, dir, "p2.json", makeIssue9PlanDoc(flagsSHA, schemas,
			[]map[string]any{{"schema": "Flags", "file": "flags.json", "key": "note", "missing": true}},
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "15", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		if _, err := applyRebasePlansWithOptions([]string{p1, p2}, applyOptions{BaseDir: dir, PolicyPath: polPath, Rebase: true}); err == nil || !strings.Contains(err.Error(), "write-read") {
			t.Fatalf("expected write-read conflict on missing optional key, got %v", err)
		}
		assertUnchanged(t, flagsPath, orig)
	})

	t.Run("witness_wildcard_scope_and_opaque_file_witness_conflict", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, orig, schemas := makeIssue9FlagsFixtures(t)
		p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateNote", "schema": "Flags", "file": "flags.json", "op": "set", "key": "note", "allow": []string{"note"}, "new": `"x"`}},
			nil,
		))
		// Wildcard scope witness on Flags.* must conflict with any prior write to Flags.
		p2Wild := writePlanJSON(t, dir, "p2_wild.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "15", "witness_refs": []string{"w_wild"}}},
			[]map[string]any{{
				"id": "w_wild", "tag": "GateChecked", "flow": "ensureGate",
				"file_sha256": map[string]string{"flags.json": flagsSHA},
				"reads":       map[string]string{"Flags.freeze": "false"},
				"proves":      "Flags.freeze == false",
				"scope":       "d=0|7:Flags.*=0;",
			}},
		))
		if _, err := applyRebasePlansWithOptions([]string{p1, p2Wild}, applyOptions{BaseDir: dir, PolicyPath: polPath, Rebase: true}); err == nil || !strings.Contains(err.Error(), "write-witness") {
			t.Fatalf("expected wildcard witness conflict, got %v", err)
		}
		// Opaque witness (file_sha256 only, no reads, no scope) must fail closed.
		p2Opaque := writePlanJSON(t, dir, "p2_opaque.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "15", "witness_refs": []string{"w_op"}}},
			[]map[string]any{{
				"id": "w_op", "tag": "GateChecked", "flow": "ensureGate",
				"file_sha256": map[string]string{"flags.json": flagsSHA},
			}},
		))
		if _, err := applyRebasePlansWithOptions([]string{p1, p2Opaque}, applyOptions{BaseDir: dir, PolicyPath: polPath, Rebase: true}); err == nil || !strings.Contains(err.Error(), "write-opaque-witness") {
			t.Fatalf("expected opaque witness conflict, got %v", err)
		}
		assertUnchanged(t, flagsPath, orig)
	})

	t.Run("disjoint_plans_violating_composite_two_state_invariant", func(t *testing.T) {
		// Exact Quint counterexample translated to Go regression test:
		// S0: rollout.a=10, rollout.b=10 (sum 20).
		// P1: rollout.a=30 (+20 <= 25 OK). P2: rollout.b=35 (+25 <= 25 OK).
		// Composite S0->S2: 30+35=65 > 20+25=45 -> MUST BE REJECTED.
		dir, flagsPath, polPath, flagsSHA, orig, schemas := makeIssue9FlagsFixtures(t)
		p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "30", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		p2 := writePlanJSON(t, dir, "p2.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "35", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		if _, err := applyRebasePlansWithOptions([]string{p1, p2}, applyOptions{BaseDir: dir, PolicyPath: polPath, Rebase: true}); err == nil || !strings.Contains(err.Error(), "BoundedCompositeStep") {
			t.Fatalf("expected composite S0->S2 invariant rejection, got %v", err)
		}
		assertUnchanged(t, flagsPath, orig)
	})

	t.Run("legacy_plan_without_reads_field_rejected_on_rebase", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, orig, schemas := makeIssue9FlagsFixtures(t)
		p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "15", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		// reads == nil -> field omitted from JSON (legacy plan).
		p2Legacy := writePlanJSON(t, dir, "p2_legacy.json", makeIssue9PlanDoc(flagsSHA, schemas, nil,
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "15", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		// Single-plan apply of legacy plan still works (backward compatibility).
		if _, err := applyPlanWithOptions(p2Legacy, applyOptions{BaseDir: dir, PolicyPath: polPath, CheckOnly: true}); err != nil {
			t.Fatalf("expected legacy plan single apply to remain compatible, got %v", err)
		}
		// Rebase must fail closed when subsequent plan omits "reads".
		if _, err := applyRebasePlansWithOptions([]string{p1, p2Legacy}, applyOptions{BaseDir: dir, PolicyPath: polPath, Rebase: true}); err == nil || !strings.Contains(err.Error(), `"reads"`) {
			t.Fatalf("expected fail-closed rejection for missing reads field, got %v", err)
		}
		assertUnchanged(t, flagsPath, orig)
	})

	t.Run("external_tampering_detected_on_rebase_after", func(t *testing.T) {
		dir, flagsPath, polPath, flagsSHA, _, schemas := makeIssue9FlagsFixtures(t)
		p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "15", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		p2 := writePlanJSON(t, dir, "p2.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
			[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "15", "witness_refs": []string{"w_gate"}}},
			[]map[string]any{gateWitness(flagsSHA)},
		))
		rb1 := filepath.Join(dir, "rb1.json")
		if _, err := applyPlanWithOptions(p1, applyOptions{BaseDir: dir, PolicyPath: polPath, RollbackOut: rb1}); err != nil {
			t.Fatalf("apply p1: %v", err)
		}
		// Tamper with the undeclared field on disk between P1 and P2!
		s1Raw, _ := os.ReadFile(flagsPath)
		tampered := bytes.Replace(s1Raw, []byte("keep-me-verbatim"), []byte("TAMPERED-EVIL!!!"), 1)
		if err := os.WriteFile(flagsPath, tampered, 0o600); err != nil {
			t.Fatal(err)
		}
		// Both --rebase-after rb1 and --rebase-after p1 must reject external tampering!
		if _, err := applyPlanWithOptions(p2, applyOptions{BaseDir: dir, PolicyPath: polPath, RebaseAfter: rb1}); err == nil || !strings.Contains(err.Error(), "sha256") {
			t.Fatalf("expected sha256 tamper rejection via rb1, got %v", err)
		}
		if _, err := applyPlanWithOptions(p2, applyOptions{BaseDir: dir, PolicyPath: polPath, RebaseAfter: p1}); err == nil || !strings.Contains(err.Error(), "sha256") {
			t.Fatalf("expected sha256 tamper rejection via forward p1, got %v", err)
		}
		assertUnchanged(t, flagsPath, tampered)
	})
}

func TestIssue9CLIFlagsAndEndToEndCompiledPlansRebase(t *testing.T) {
	dir, flagsPath, polPath, flagsSHA, _, schemas := makeIssue9FlagsFixtures(t)
	p1 := writePlanJSON(t, dir, "p1.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
		[]map[string]any{{"flow": "updateA", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.a", "allow": []string{"rollout.a"}, "old": "10", "new": "18", "witness_refs": []string{"w_gate"}}},
		[]map[string]any{gateWitness(flagsSHA)},
	))
	p2 := writePlanJSON(t, dir, "p2.json", makeIssue9PlanDoc(flagsSHA, schemas, []map[string]any{},
		[]map[string]any{{"flow": "updateB", "schema": "Flags", "file": "flags.json", "op": "set", "key": "rollout.b", "allow": []string{"rollout.b"}, "old": "10", "new": "18", "witness_refs": []string{"w_gate"}}},
		[]map[string]any{gateWitness(flagsSHA)},
	))

	// Invalid flag combinations must exit 2.
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rebase", p1}); code != 2 {
		t.Fatalf("expected exit 2 for --rebase with 1 plan, got %d", code)
	}
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rebase", "--rebase-after", p1, p1, p2}); code != 2 {
		t.Fatalf("expected exit 2 for --rebase + --rebase-after, got %d", code)
	}
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rollback", "--rebase", p1, p2}); code != 2 {
		t.Fatalf("expected exit 2 for --rollback + --rebase, got %d", code)
	}
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rebase-after"}); code != 2 {
		t.Fatalf("expected exit 2 for missing --rebase-after arg, got %d", code)
	}
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rebase-after=" + p1, p1, p2}); code != 2 {
		t.Fatalf("expected exit 2 for --rebase-after with 2 plans, got %d", code)
	}

	// Valid CLI --rebase --json execution + --rollback-out, then rollback and exercise CLI --rebase-after.
	rbCLI := filepath.Join(dir, "cli_rb.json")
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rebase", "--rollback-out", rbCLI, "--json", p1, p2}); code != 0 {
		t.Fatalf("expected exit 0 for valid CLI --rebase, got %d", code)
	}
	raw, _ := os.ReadFile(flagsPath)
	tree, _ := rt.ParseStrictJSON(raw)
	if n, _ := tree.GetPath("rollout.a"); string(n.Bytes()) != "18" {
		t.Fatalf("CLI rebase rollout.a = %s, want 18", n.Bytes())
	}
	if n, _ := tree.GetPath("rollout.b"); string(n.Bytes()) != "18" {
		t.Fatalf("CLI rebase rollout.b = %s, want 18", n.Bytes())
	}
	// Restore S0, apply p1 with --rollback-out, then run CLI --rebase-after=... p2.
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rollback", rbCLI}); code != 0 {
		t.Fatalf("CLI rollback failed: %d", code)
	}
	rb1CLI := filepath.Join(dir, "cli_rb1.json")
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rollback-out", rb1CLI, p1}); code != 0 {
		t.Fatalf("CLI apply p1 failed: %d", code)
	}
	if code := runCLI([]string{"--dir", dir, "--policy", polPath, "--rebase-after=" + rb1CLI, p2}); code != 0 {
		t.Fatalf("CLI --rebase-after failed: %d", code)
	}

	// Malformed "reads" field cases must fail decodePlan cleanly.
	badReadsDocs := []any{
		"not-an-array",
		[]any{"not-an-object"},
		[]any{map[string]any{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false", "extra": 1}},
		[]any{map[string]any{"schema": "", "file": "flags.json", "key": "freeze", "value": "false"}},
		[]any{map[string]any{"schema": "Flags", "file": "../escape.json", "key": "freeze", "value": "false"}},
		[]any{map[string]any{"schema": "Flags", "file": "flags.json", "key": "bad..key", "value": "false"}},
		[]any{map[string]any{"schema": "Flags", "file": "flags.json", "key": "note", "missing": true, "value": `"x"`}},
		[]any{map[string]any{"schema": "Flags", "file": "flags.json", "key": "freeze"}},
		[]any{map[string]any{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "{bad json"}},
		[]any{
			map[string]any{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
			map[string]any{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "false"},
		},
	}
	for i, br := range badReadsDocs {
		badDoc := makeIssue9PlanDoc(flagsSHA, schemas, nil, []map[string]any{}, nil)
		badDoc["reads"] = br
		bp := writePlanJSON(t, dir, "bad_reads_"+string(rune('a'+i))+".json", badDoc)
		if _, err := applyPlanWithOptions(bp, applyOptions{BaseDir: dir, PolicyPath: polPath, CheckOnly: true}); err == nil {
			t.Fatalf("badReadsDocs[%d] expected decode rejection, got nil", i)
		}
	}

	// E2E test with compiled Probatio Ire binary emitting two disjoint Plan v2 files with real reads + witnesses.
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	tmp := t.TempDir()
	ext := ""
	if runtime.GOOS == "windows" {
		ext = ".exe"
	}
	ireSrc := `
schema Flags @ "flags.json" {
  freeze: bool
  rollout.a: int
  rollout.b: int
}

tag GateOk proves (Flags.freeze == false)

invariant BoundedTotal (
  new(Flags.rollout.a) + new(Flags.rollout.b) <= old(Flags.rollout.a) + old(Flags.rollout.b) + 25
)

flow checkGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateOk
{
  let f = Flags.freeze.get()?
  if f {
    return Err(error("frozen"))
  }
  return Ok(unit())
}

flow setA(v: int)
  write Flags.rollout.a
  requires GateOk
{
  emit Flags.rollout.a.set(v)
}

flow setB(v: int)
  write Flags.rollout.b
  requires GateOk
{
  emit Flags.rollout.b.set(v)
}

flow main() -> Result<Unit, Error>
  read Flags.freeze
  write Flags.rollout.a, Flags.rollout.b
{
  checkGate()?
  let which = match envArg(0) {
    Some(s) => s,
    None => "a",
  }
  if which == "a" {
    setA(20)
  } else {
    setB(22)
  }
  return Ok(unit())
}
`
	ireFile := filepath.Join(tmp, "app.ire")
	if err := os.WriteFile(ireFile, []byte(ireSrc), 0o600); err != nil {
		t.Fatal(err)
	}
	compiler := filepath.Join(tmp, "probatio-ire"+ext)
	if out, err := exec.Command("go", "build", "-o", compiler, filepath.Join(root, "cmd", "probatio-ire")).CombinedOutput(); err != nil {
		t.Fatalf("build compiler: %v\n%s", err, out)
	}
	appBin := filepath.Join(tmp, "app"+ext)
	if out, err := exec.Command(compiler, "build", ireFile, "-o", appBin).CombinedOutput(); err != nil {
		t.Fatalf("build app.ire: %v\n%s", err, out)
	}
	polBytes, err := exec.Command(compiler, "manifest", ireFile, "--format", "policy").Output()
	if err != nil {
		t.Fatalf("manifest policy: %v", err)
	}
	e2ePolPath := filepath.Join(tmp, "policy.json")
	if err := os.WriteFile(e2ePolPath, polBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	work := filepath.Join(tmp, "work")
	if err := os.MkdirAll(work, 0o755); err != nil {
		t.Fatal(err)
	}
	e2eOrig := "{\n  \"_unmanaged\": \"intact\",\n  \"freeze\": false,\n  \"rollout\": {\n    \"a\": 10,\n    \"b\": 10\n  }\n}\n"
	e2eFlags := filepath.Join(work, "flags.json")
	if err := os.WriteFile(e2eFlags, []byte(e2eOrig), 0o600); err != nil {
		t.Fatal(err)
	}

	planAPath := filepath.Join(tmp, "planA.json")
	cmdA := exec.Command(appBin, "--plan-out", planAPath, "--", "a")
	cmdA.Dir = work
	if out, err := cmdA.CombinedOutput(); err != nil {
		t.Fatalf("emit planA: %v\n%s", err, out)
	}
	planBPath := filepath.Join(tmp, "planB.json")
	cmdB := exec.Command(appBin, "--plan-out", planBPath, "--", "b")
	cmdB.Dir = work
	if out, err := cmdB.CombinedOutput(); err != nil {
		t.Fatalf("emit planB: %v\n%s", err, out)
	}

	// Verify emitted Plan v2 contains real "reads" entries.
	rawPlanB, _ := os.ReadFile(planBPath)
	var docB rt.PlanDoc
	if err := json.Unmarshal(rawPlanB, &docB); err != nil {
		t.Fatalf("unmarshal planB: %v", err)
	}
	if len(docB.Reads) != 1 || docB.Reads[0].Key != "freeze" || docB.Reads[0].Value != "false" {
		t.Fatalf("expected planB.reads to record Flags.freeze=false, got %+v", docB.Reads)
	}

	// Tampering with planB.reads (stripping entries or altering value) MUST be rejected by --replay-bin!
	var tamperedMap map[string]any
	if err := json.Unmarshal(rawPlanB, &tamperedMap); err != nil {
		t.Fatal(err)
	}
	tamperedMap["reads"] = []any{}
	planBStrippedReads := writePlanJSON(t, tmp, "planB_stripped_reads.json", tamperedMap)
	if _, err := applyRebasePlansWithOptions([]string{planAPath, planBStrippedReads}, applyOptions{
		BaseDir:    work,
		PolicyPath: e2ePolPath,
		Rebase:     true,
		ReplayBin:  appBin,
		CheckOnly:  true,
	}); err == nil || !strings.Contains(err.Error(), "reads diverged") {
		t.Fatalf("expected --replay-bin to reject stripped reads, got %v", err)
	}
	tamperedMap["reads"] = []map[string]any{
		{"schema": "Flags", "file": "flags.json", "key": "freeze", "value": "true"},
	}
	planBWrongVal := writePlanJSON(t, tmp, "planB_wrong_read_val.json", tamperedMap)
	if _, err := applyRebasePlansWithOptions([]string{planAPath, planBWrongVal}, applyOptions{
		BaseDir:    work,
		PolicyPath: e2ePolPath,
		Rebase:     true,
		ReplayBin:  appBin,
		CheckOnly:  true,
	}); err == nil || !strings.Contains(err.Error(), "reads diverged") {
		t.Fatalf("expected --replay-bin to reject tampered read value, got %v", err)
	}

	// Rebase both compiled plans with --replay-bin verification + unified rollback!
	e2eRB := filepath.Join(tmp, "e2e_rb.json")
	res, err := applyRebasePlansWithOptions([]string{planAPath, planBPath}, applyOptions{
		BaseDir:     work,
		PolicyPath:  e2ePolPath,
		Rebase:      true,
		ReplayBin:   appBin,
		RollbackOut: e2eRB,
	})
	if err != nil || !res.OK || !res.Rebased || !res.Replayed {
		t.Fatalf("E2E compiled rebase with --replay-bin failed: err=%v res=%+v", err, res)
	}
	afterE2E, _ := os.ReadFile(e2eFlags)
	treeE2E, _ := rt.ParseStrictJSON(afterE2E)
	if n, _ := treeE2E.GetPath("rollout.a"); string(n.Bytes()) != "20" {
		t.Fatalf("E2E rollout.a = %s, want 20", n.Bytes())
	}
	if n, _ := treeE2E.GetPath("rollout.b"); string(n.Bytes()) != "22" {
		t.Fatalf("E2E rollout.b = %s, want 22", n.Bytes())
	}
	if n, _ := treeE2E.GetPath("_unmanaged"); n == nil || n.Str != "intact" {
		t.Fatalf("E2E _unmanaged lost:\n%s", afterE2E)
	}
}
