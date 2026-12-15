package rt

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"testing"
)

func sha256Hex(b []byte) string {
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

func TestTxReadOnlySnapshotConflictOnDirectCommit(t *testing.T) {
	newPair := func(t *testing.T, dryRun bool) (string, string, []byte, []byte, *Tx) {
		t.Helper()
		dir := t.TempDir()
		flagsPath := filepath.Join(dir, "flags.json")
		svcPath := filepath.Join(dir, "service.json")
		flagsOrig := []byte(`{   "freeze" : false }` + "\n")
		svcOrig := []byte("{\n  \"ver\": \"1.0.0\"\n}\n")
		if err := os.WriteFile(flagsPath, flagsOrig, 0644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(svcPath, svcOrig, 0644); err != nil {
			t.Fatal(err)
		}
		tx, err := NewTx([]*SchemaSpec{
			{Name: "Flags", File: flagsPath},
			{Name: "Service", File: svcPath},
		}, dryRun, false)
		if err != nil {
			t.Fatal(err)
		}
		return flagsPath, svcPath, flagsOrig, svcOrig, tx
	}

	t.Run("modified_readonly_file_blocks_commit", func(t *testing.T) {
		flagsPath, svcPath, flagsOrig, svcOrig, tx := newPair(t, false)
		if _, err := tx.ReadNode("gate", "Flags", "freeze", "t.ire:1"); err != nil {
			t.Fatal(err)
		}
		flagsExt := []byte(`{"freeze": true}` + "\n")
		if err := os.WriteFile(flagsPath, flagsExt, 0644); err != nil {
			t.Fatal(err)
		}
		tx.StageSet("deploy", "Service", "ver", EncodeJSONString("2.0.0"), "t.ire:2")
		err := tx.Commit()
		var ce *ConflictError
		if !errors.As(err, &ce) {
			t.Fatalf("expected ConflictError for modified read-only snapshot, got %T: %v", err, err)
		}
		if ce.ExpectedSHA != sha256Hex(flagsOrig) || ce.ActualSHA != sha256Hex(flagsExt) {
			t.Fatalf("unexpected ConflictError SHAs: got expected=%s actual=%s", ce.ExpectedSHA, ce.ActualSHA)
		}
		if gotSvc, _ := os.ReadFile(svcPath); !bytes.Equal(gotSvc, svcOrig) {
			t.Fatalf("service.json was mutated despite read-only conflict:\n%s", gotSvc)
		}
	})

	t.Run("deleted_readonly_file_blocks_commit", func(t *testing.T) {
		flagsPath, svcPath, _, svcOrig, tx := newPair(t, false)
		if _, err := tx.ReadNode("gate", "Flags", "freeze", "t.ire:1"); err != nil {
			t.Fatal(err)
		}
		if err := os.Remove(flagsPath); err != nil {
			t.Fatal(err)
		}
		tx.StageSet("deploy", "Service", "ver", EncodeJSONString("2.0.0"), "t.ire:2")
		if err := tx.Commit(); err == nil {
			t.Fatalf("expected error when read-only snapshotted file is removed before commit")
		}
		if gotSvc, _ := os.ReadFile(svcPath); !bytes.Equal(gotSvc, svcOrig) {
			t.Fatalf("service.json was mutated despite read-only deletion:\n%s", gotSvc)
		}
	})

	t.Run("modified_readonly_file_blocks_dry_run_commit", func(t *testing.T) {
		flagsPath, _, _, _, tx := newPair(t, true)
		var buf bytes.Buffer
		tx.SetDryRunWriter(&buf)
		if _, err := tx.ReadNode("gate", "Flags", "freeze", "t.ire:1"); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(flagsPath, []byte(`{"freeze": true}`+"\n"), 0644); err != nil {
			t.Fatal(err)
		}
		tx.StageSet("deploy", "Service", "ver", EncodeJSONString("2.0.0"), "t.ire:2")
		err := tx.Commit()
		var ce *ConflictError
		if !errors.As(err, &ce) {
			t.Fatalf("expected ConflictError on dry-run commit, got %T: %v", err, err)
		}
	})

	t.Run("modified_readonly_file_blocks_empty_commit", func(t *testing.T) {
		flagsPath, _, _, _, tx := newPair(t, false)
		if _, err := tx.ReadNode("gate", "Flags", "freeze", "t.ire:1"); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(flagsPath, []byte(`{"freeze": true}`+"\n"), 0644); err != nil {
			t.Fatal(err)
		}
		err := tx.Commit()
		var ce *ConflictError
		if !errors.As(err, &ce) {
			t.Fatalf("expected ConflictError on empty commit when read snapshot changed, got %T: %v", err, err)
		}
	})

	t.Run("unchanged_readonly_file_succeeds_without_rewriting", func(t *testing.T) {
		flagsPath, svcPath, flagsOrig, _, tx := newPair(t, false)
		if _, err := tx.ReadNode("gate", "Flags", "freeze", "t.ire:1"); err != nil {
			t.Fatal(err)
		}
		tx.StageSet("deploy", "Service", "ver", EncodeJSONString("2.0.0"), "t.ire:2")
		if err := tx.Commit(); err != nil {
			t.Fatalf("unexpected commit failure: %v", err)
		}
		if gotFlags, _ := os.ReadFile(flagsPath); !bytes.Equal(gotFlags, flagsOrig) {
			t.Fatalf("read-only file bytes altered: got %q want %q", gotFlags, flagsOrig)
		}
		if gotSvc, _ := os.ReadFile(svcPath); !bytes.Contains(gotSvc, []byte(`"2.0.0"`)) {
			t.Fatalf("service.json not updated: %s", gotSvc)
		}
	})
}

func TestTxReadYourOwnWritesOverlay(t *testing.T) {
	newTx := func(t *testing.T, dryRun bool) (string, []byte, *Tx) {
		t.Helper()
		dir := t.TempDir()
		p := filepath.Join(dir, "flags.json")
		orig := []byte("{\n  \"freeze\": false,\n  \"note\": \"init\",\n  \"secret\": \"s0\"\n}\n")
		if err := os.WriteFile(p, orig, 0644); err != nil {
			t.Fatal(err)
		}
		tx, err := NewTx([]*SchemaSpec{{Name: "Flags", File: p}}, dryRun, false)
		if err != nil {
			t.Fatal(err)
		}
		return p, orig, tx
	}

	t.Run("read_after_emit_and_chained_writes", func(t *testing.T) {
		_, _, tx := newTx(t, false)
		n, err := tx.ReadNode("f", "Flags", "freeze", "t.ire:1")
		if err != nil || string(n.Bytes()) != "false" {
			t.Fatalf("initial read failed: n=%v err=%v", n, err)
		}
		tx.StageSet("f", "Flags", "freeze", []byte("true"), "t.ire:2")
		n, err = tx.ReadNode("f", "Flags", "freeze", "t.ire:3")
		if err != nil || string(n.Bytes()) != "true" {
			t.Fatalf("expected overlaid true after StageSet, got n=%v err=%v", n, err)
		}
		tx.StageSet("f", "Flags", "note", EncodeJSONString("v2"), "t.ire:4")
		tx.StageSet("f", "Flags", "note", EncodeJSONString("v3"), "t.ire:5")
		n, err = tx.ReadNode("f", "Flags", "note", "t.ire:6")
		if err != nil || n.Str != "v3" {
			t.Fatalf("expected chained v3, got n=%v err=%v", n, err)
		}
		// Discard resets overlay cleanly back to original snapshot
		tx.Discard()
		n, err = tx.ReadNode("f", "Flags", "freeze", "t.ire:7")
		if err != nil || string(n.Bytes()) != "false" {
			t.Fatalf("expected original false after Discard, got n=%v err=%v", n, err)
		}
	})

	t.Run("write_before_first_read_preserves_disk_snapshot_sha", func(t *testing.T) {
		_, orig, tx := newTx(t, true)
		var buf bytes.Buffer
		tx.SetDryRunWriter(&buf)
		tx.StageSet("f", "Flags", "freeze", []byte("true"), "t.ire:1")
		n, err := tx.ReadNode("f", "Flags", "freeze", "t.ire:2")
		if err != nil || string(n.Bytes()) != "true" {
			t.Fatalf("expected overlaid true on write-before-read, got n=%v err=%v", n, err)
		}
		if err := tx.Commit(); err != nil {
			t.Fatalf("dry-run commit failed: %v", err)
		}
		var plan struct {
			Files []PlanFileSpec `json:"files"`
			Plan  []PlanOp       `json:"plan"`
		}
		if err := json.Unmarshal(buf.Bytes(), &plan); err != nil {
			t.Fatalf("invalid plan JSON: %v", err)
		}
		if len(plan.Files) != 1 || plan.Files[0].SHA256 != sha256Hex(orig) {
			t.Fatalf("plan snapshot SHA mutated: got %+v, want %s", plan.Files, sha256Hex(orig))
		}
		if len(plan.Plan) != 1 || plan.Plan[0].OldJSON != "false" || plan.Plan[0].NewJSON != "true" {
			t.Fatalf("plan old/new mismatch: %+v", plan.Plan)
		}
	})

	t.Run("dynamic_set_delete_and_viewkeys_projection", func(t *testing.T) {
		_, _, tx := newTx(t, false)
		tx.StageSetDynamic("f", "Flags", []string{"note"}, "note", JsonStr("updated"), "t.ire:1")
		tx.StageSet("f", "Flags", "secret", EncodeJSONString("s1"), "t.ire:2")
		v := tx.ViewKeys("f", "Flags", "t.ire:3", "note")
		if !v.IsOk {
			t.Fatalf("ViewKeys failed: %s", v.Err)
		}
		if got := v.Val.GetString("note"); !got.Some || got.Val != "updated" {
			t.Fatalf("expected Some(updated), got %+v", got)
		}
		if got := v.Val.GetString("secret"); got.Some {
			t.Fatalf("unprojected secret leaked via overlay: %+v", got)
		}
		tx.StageDeleteDynamic("f", "Flags", []string{"note"}, "note", "t.ire:4")
		_, err := tx.ReadNode("f", "Flags", "note", "t.ire:5")
		if !errors.Is(err, ErrFieldMissing) {
			t.Fatalf("expected ErrFieldMissing after StageDeleteDynamic, got %v", err)
		}
		v2 := tx.ViewKeys("f", "Flags", "t.ire:6", "note")
		if !v2.IsOk || v2.Val.GetString("note").Some {
			t.Fatalf("expected deleted note absent in ViewKeys, got %+v", v2)
		}
		tx.StageSet("f", "Flags", "note", EncodeJSONString("reborn"), "t.ire:7")
		n, err := tx.ReadNode("f", "Flags", "note", "t.ire:8")
		if err != nil || n.Str != "reborn" {
			t.Fatalf("expected reborn after re-set, got n=%v err=%v", n, err)
		}
	})

	t.Run("disallowed_dynamic_op_returns_boundary_error_on_read", func(t *testing.T) {
		_, _, tx := newTx(t, false)
		tx.StageSetDynamic("f", "Flags", []string{"note"}, "secret", JsonStr("evil"), "t.ire:1")
		_, err := tx.ReadNode("f", "Flags", "note", "t.ire:2")
		var be *BoundaryError
		if !errors.As(err, &be) {
			t.Fatalf("expected BoundaryError from ReadNode, got %T: %v", err, err)
		}
		if v := tx.ViewKeys("f", "Flags", "t.ire:3", "note"); v.IsOk {
			t.Fatalf("expected ViewKeys error on disallowed staged op")
		}
	})

	t.Run("external_modification_still_conflicts_against_original_snapshot", func(t *testing.T) {
		p, orig, tx := newTx(t, false)
		tx.StageSet("f", "Flags", "freeze", []byte("true"), "t.ire:1")
		if _, err := tx.ReadNode("f", "Flags", "freeze", "t.ire:2"); err != nil {
			t.Fatal(err)
		}
		// Write the exact staged value externally; commit must still detect drift vs original disk snapshot.
		ext := []byte("{\n  \"freeze\": true,\n  \"note\": \"init\",\n  \"secret\": \"s0\"\n}\n")
		if err := os.WriteFile(p, ext, 0644); err != nil {
			t.Fatal(err)
		}
		err := tx.Commit()
		var ce *ConflictError
		if !errors.As(err, &ce) || ce.ExpectedSHA != sha256Hex(orig) {
			t.Fatalf("expected ConflictError against original snapshot, got %T: %v", err, err)
		}
	})
}

func TestWholeSchemaDynamicWriteRejectsUndeclaredKey(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "s.json")
	orig := []byte("{\n  \"k\": \"ok\",\n  \"secret\": \"keep\"\n}\n")
	if err := os.WriteFile(path, orig, 0644); err != nil {
		t.Fatal(err)
	}
	sc := &SchemaSpec{
		Name: "S",
		File: path,
		Rule: &SchemaRule{
			File:   "s.json",
			Fields: []SchemaFieldRule{{Path: "k", Base: "string"}},
		},
	}
	tx, err := NewTx([]*SchemaSpec{sc}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	tx.StageSetDynamic("main", "S", []string{""}, "secret", JsonStr("pwned"), "t.ire:1")
	if err := tx.Commit(); err == nil {
		t.Fatal("expected BoundaryError writing undeclared key under whole-schema allow")
	} else {
		var be *BoundaryError
		if !errors.As(err, &be) {
			t.Fatalf("expected *BoundaryError, got %T: %v", err, err)
		}
	}
	after, err := os.ReadFile(path)
	if err != nil || string(after) != string(orig) {
		t.Fatalf("target file modified despite BoundaryError: %s", after)
	}
}
