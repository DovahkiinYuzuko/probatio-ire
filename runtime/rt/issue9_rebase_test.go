package rt

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestIssue9TxRecordsExternalReadsDeterministicallyAndExcludesRYOW(t *testing.T) {
	dir := t.TempDir()
	flagsPath := filepath.Join(dir, "flags.json")
	orig := "{\n  \"freeze\": false,\n  \"rollout\": {\n    \"a\": 10,\n    \"b\": 20\n  }\n}\n"
	if err := os.WriteFile(flagsPath, []byte(orig), 0o600); err != nil {
		t.Fatal(err)
	}
	spec := &SchemaSpec{
		Name: "Flags",
		File: flagsPath,
		Rule: &SchemaRule{
			File: flagsPath,
			Fields: []SchemaFieldRule{
				{Path: "freeze", Base: "bool"},
				{Path: "rollout.a", Base: "int"},
				{Path: "rollout.b", Base: "int"},
				{Path: "note", Base: "string", Optional: true},
			},
		},
	}

	tx, err := NewTx([]*SchemaSpec{spec}, true, false)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	tx.SetDryRunWriter(&out)

	// 1. External read of existing key (read twice -> deduplicated, preserves first value).
	if _, err := tx.ReadNode("main", "Flags", "rollout.b", "test:1"); err != nil {
		t.Fatalf("ReadNode rollout.b: %v", err)
	}
	if _, err := tx.ReadNode("main", "Flags", "rollout.b", "test:2"); err != nil {
		t.Fatalf("second ReadNode rollout.b: %v", err)
	}
	// 2. External read of missing optional key -> recorded with Missing=true.
	if _, err := tx.ReadNode("main", "Flags", "note", "test:3"); err == nil {
		t.Fatal("expected ErrFieldMissing for note")
	}
	// 3. ViewKeys records existing and missing keys.
	viewRes := tx.ViewKeys("main", "Flags", "test:4", "freeze", "missing_opt")
	if !viewRes.IsOk {
		t.Fatalf("ViewKeys failed: %s", viewRes.Err)
	}
	// 4. Write to rollout.a BEFORE any read, then read rollout.a (RYOW) -> NOT an external read.
	tx.StageSet("main", "Flags", "rollout.a", []byte("15"), "test:5")
	ryowNode, err := tx.ReadNode("main", "Flags", "rollout.a", "test:6")
	if err != nil || string(ryowNode.Bytes()) != "15" {
		t.Fatalf("expected RYOW read of rollout.a = 15, got node=%v err=%v", ryowNode, err)
	}
	// 5. Write to rollout.b AFTER reading it -> original external read (20) must remain recorded.
	tx.StageSet("main", "Flags", "rollout.b", []byte("25"), "test:7")

	if err := tx.Commit(); err != nil {
		t.Fatalf("dry-run Commit failed: %v", err)
	}

	var doc PlanDoc
	if err := json.Unmarshal(out.Bytes(), &doc); err != nil {
		t.Fatalf("unmarshal dry-run plan: %v\n%s", err, out.String())
	}
	cleanFile := filepath.ToSlash(filepath.Clean(flagsPath))
	wantReads := []PlanRead{
		{Schema: "Flags", File: cleanFile, Key: "freeze", Value: "false"},
		{Schema: "Flags", File: cleanFile, Key: "missing_opt", Missing: true},
		{Schema: "Flags", File: cleanFile, Key: "note", Missing: true},
		{Schema: "Flags", File: cleanFile, Key: "rollout.b", Value: "20"},
	}
	if !reflect.DeepEqual(doc.Reads, wantReads) {
		t.Fatalf("PlanDoc.Reads mismatch:\ngot:  %+v\nwant: %+v", doc.Reads, wantReads)
	}
}

func TestIssue9TxEmitsExplicitEmptyReadsArrayAndResetsOnDiscard(t *testing.T) {
	dir := t.TempDir()
	flagsPath := filepath.Join(dir, "flags.json")
	if err := os.WriteFile(flagsPath, []byte("{\"a\": 1, \"b\": 2}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	spec := &SchemaSpec{
		Name: "Flags",
		File: flagsPath,
		Rule: &SchemaRule{
			File: flagsPath,
			Fields: []SchemaFieldRule{
				{Path: "a", Base: "int"},
				{Path: "b", Base: "int"},
			},
		},
	}

	tx, err := NewTx([]*SchemaSpec{spec}, true, false)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	tx.SetDryRunWriter(&out)

	// Read a, then Discard -> reads must be cleared.
	if _, err := tx.ReadNode("main", "Flags", "a", "test:1"); err != nil {
		t.Fatal(err)
	}
	tx.Discard()
	tx.StageSet("main", "Flags", "b", []byte("3"), "test:2")
	if err := tx.Commit(); err != nil {
		t.Fatal(err)
	}
	// JSON must contain explicit `"reads": []` so rebase can distinguish empty reads from legacy plans.
	if !strings.Contains(out.String(), `"reads": []`) {
		t.Fatalf("expected explicit empty \"reads\": [] in Plan v2 JSON, got:\n%s", out.String())
	}
}

func TestIssue9TxRecordMintWitnessAndMultiSchemaReadSortAndZeroOpCommit(t *testing.T) {
	dir := t.TempDir()
	aPath := filepath.Join(dir, "a.json")
	bPath := filepath.Join(dir, "b.json")
	if err := os.WriteFile(aPath, []byte("{\"k1\": 1}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(bPath, []byte("{\"k2\": 2}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	specA := &SchemaSpec{
		Name: "Alpha",
		File: aPath,
		Rule: &SchemaRule{
			File: aPath,
			Fields: []SchemaFieldRule{
				{Path: "k1", Base: "int"},
				{Path: "optA", Base: "string", Optional: true},
			},
		},
	}
	specB := &SchemaSpec{
		Name: "Beta",
		File: bPath,
		Rule: &SchemaRule{
			File: bPath,
			Fields: []SchemaFieldRule{
				{Path: "k2", Base: "int"},
				{Path: "optB", Base: "string", Optional: true},
			},
		},
	}

	// Dry-run tx: RecordMintWitness with both explicit missing key and wildcard schema cap across two schemas.
	tx, err := NewTx([]*SchemaSpec{specB, specA}, true, false)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	tx.SetDryRunWriter(&out)
	tx.RecordMintWitness("check", "TagB", "", "Beta.k2 == 2", "", []string{"Beta.k2", "Beta.optB", "Alpha.*"})
	// 0-op Commit with snaps still writes reads deterministically sorted by (Schema, Key).
	if err := tx.Commit(); err != nil {
		t.Fatalf("0-op dry-run Commit failed: %v", err)
	}
	var doc PlanDoc
	if err := json.Unmarshal(out.Bytes(), &doc); err != nil {
		t.Fatalf("unmarshal 0-op plan: %v", err)
	}
	if len(doc.Reads) != 4 || doc.Reads[0].Schema != "Alpha" || doc.Reads[0].Key != "k1" ||
		doc.Reads[1].Schema != "Alpha" || doc.Reads[1].Key != "optA" || !doc.Reads[1].Missing ||
		doc.Reads[2].Schema != "Beta" || doc.Reads[2].Key != "k2" ||
		doc.Reads[3].Schema != "Beta" || doc.Reads[3].Key != "optB" || !doc.Reads[3].Missing {
		t.Fatalf("unexpected sorted reads from RecordMintWitness: %+v", doc.Reads)
	}

	// Non-dry-run 0-op Commit (no snaps and with snaps) resets tx.reads cleanly.
	txLive, err := NewTx([]*SchemaSpec{specA}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	if err := txLive.Commit(); err != nil {
		t.Fatalf("empty live Commit: %v", err)
	}
	if _, err := txLive.ReadNode("main", "Alpha", "k1", "test:1"); err != nil {
		t.Fatal(err)
	}
	if err := txLive.Commit(); err != nil {
		t.Fatalf("read-only live Commit: %v", err)
	}
	if len(txLive.sortedReads()) != 0 {
		t.Fatalf("expected tx.reads cleared after live Commit, got %+v", txLive.sortedReads())
	}

	// Defensive nil/empty guards on recordExternalRead must not panic or record invalid entries.
	var nilTx *Tx
	nilTx.recordExternalRead("Alpha", aPath, "k1", []byte("1"), false)
	txLive.recordExternalRead("", aPath, "k1", []byte("1"), false)
	txLive.recordExternalRead("Alpha", aPath, "", []byte("1"), false)
	if len(txLive.sortedReads()) != 0 {
		t.Fatalf("expected empty schema/key reads to be ignored, got %+v", txLive.sortedReads())
	}
}

func TestIssue9CheckPlanDisjointGranularityAndOverlaps(t *testing.T) {
	w1 := []KeyRef{
		{Schema: "Flags", File: "flags.json", Key: "rollout.a", Source: "write"},
	}
	// 1. Disjoint sibling key in same file -> no conflicts.
	r2Ok := []KeyRef{
		{Schema: "Flags", File: "flags.json", Key: "freeze", Source: "read"},
	}
	w2Ok := []KeyRef{
		{Schema: "Flags", File: "flags.json", Key: "rollout.b", Source: "write"},
	}
	if cs := CheckPlanDisjoint(w1, r2Ok, w2Ok); len(cs) != 0 {
		t.Fatalf("expected disjoint sibling plans, got conflicts: %+v", cs)
	}

	// 2. Write-write exact same key -> conflict.
	if cs := CheckPlanDisjoint(w1, nil, []KeyRef{{Schema: "Flags", File: "flags.json", Key: "rollout.a", Source: "write"}}); len(cs) != 1 || cs[0].Kind != "write-write" {
		t.Fatalf("expected single write-write conflict, got %+v", cs)
	}

	// 3. Parent-child prefix overlap (prior writes parent "rollout", subsequent reads/writes "rollout.a").
	wParent := []KeyRef{{Schema: "Flags", File: "flags.json", Key: "rollout", Source: "write"}}
	if cs := CheckPlanDisjoint(wParent, []KeyRef{{Schema: "Flags", File: "flags.json", Key: "rollout.a", Source: "read"}}, nil); len(cs) != 1 || cs[0].Kind != "write-read" {
		t.Fatalf("expected parent-child write-read conflict, got %+v", cs)
	}
	// Reverse direction: prior writes child "rollout.a", subsequent reads parent "rollout".
	if cs := CheckPlanDisjoint(w1, []KeyRef{{Schema: "Flags", File: "flags.json", Key: "rollout", Source: "read"}}, nil); len(cs) != 1 || cs[0].Kind != "write-read" {
		t.Fatalf("expected child-parent write-read conflict, got %+v", cs)
	}

	// 4. Witness wildcard scope and opaque file-only witness conflicts.
	rWitWild := []KeyRef{{Schema: "Flags", File: "flags.json", Key: "*", Source: "witness_scope"}}
	if cs := CheckPlanDisjoint(w1, rWitWild, nil); len(cs) != 1 || cs[0].Kind != "write-witness" {
		t.Fatalf("expected write-witness wildcard conflict, got %+v", cs)
	}
	rOpaque := []KeyRef{{Schema: "", File: "flags.json", Key: "*", Source: "witness_file"}}
	if cs := CheckPlanDisjoint(w1, rOpaque, nil); len(cs) != 1 || cs[0].Kind != "write-opaque-witness" {
		t.Fatalf("expected write-opaque-witness conflict, got %+v", cs)
	}

	// 5. Different schema and different file -> no conflict even on identical key name.
	wOtherFile := []KeyRef{{Schema: "Service", File: "service.json", Key: "rollout.a", Source: "write"}}
	if cs := CheckPlanDisjoint(w1, nil, wOtherFile); len(cs) != 0 {
		t.Fatalf("expected disjoint across distinct files/schemas, got %+v", cs)
	}
}
