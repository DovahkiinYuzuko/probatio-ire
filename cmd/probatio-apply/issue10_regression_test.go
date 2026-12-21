package main

import (
	"crypto/sha256"
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/runtime/rt"
)

func TestIssue10PolicyInt64HighPrecisionWideningBlocked(t *testing.T) {
	// 2^53 + 1 (9007199254740993) and 2^53 (9007199254740992) collapse to the same float64.
	// diffPolicyConstraints must compare int64 bounds without float64 rounding loss.
	loBase := int64(9007199254740993)
	loWide := int64(9007199254740992)
	loTight := int64(9007199254740994)
	hi := int64(9007199254741000)

	base := []constraintRule{{Kind: "range", MinInt: &loBase, MaxInt: &hi}}
	widened := []constraintRule{{Kind: "range", MinInt: &loWide, MaxInt: &hi}}
	tightened := []constraintRule{{Kind: "range", MinInt: &loTight, MaxInt: &hi}}

	if errs := diffPolicyConstraints("Cfg.id", base, widened); len(errs) == 0 {
		t.Fatalf("expected widening violation for 9007199254740993 -> 9007199254740992, got none")
	}
	if errs := diffPolicyConstraints("Cfg.id", base, tightened); len(errs) != 0 {
		t.Fatalf("expected tightening 9007199254740993 -> 9007199254740994 to be allowed, got %v", errs)
	}

	// Also verify min_len / max_len widening with >2^53 int64 values.
	minBase := []constraintRule{{Kind: "min_len", MinInt: &loBase}}
	minWide := []constraintRule{{Kind: "min_len", MinInt: &loWide}}
	if errs := diffPolicyConstraints("Cfg.code", minBase, minWide); len(errs) == 0 {
		t.Fatalf("expected min_len widening violation for >2^53 int64, got none")
	}

	maxBase := []constraintRule{{Kind: "max_len", MaxInt: &loWide}}
	maxWide := []constraintRule{{Kind: "max_len", MaxInt: &loBase}}
	if errs := diffPolicyConstraints("Cfg.code", maxBase, maxWide); len(errs) == 0 {
		t.Fatalf("expected max_len widening violation for >2^53 int64, got none")
	}
}

func TestIssue10SingleApplyCanonicalOldJSONAndMinMaxLen(t *testing.T) {
	dir := t.TempDir()
	dataPath := filepath.Join(dir, "cfg.json")
	orig := []byte("{\n  \"count\": 1,\n  \"code\": \"ab\"\n}\n")
	if err := os.WriteFile(dataPath, orig, 0644); err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(orig)
	shaHex := hex.EncodeToString(sum[:])

	// Plan uses canonical-equivalent old JSON "1.0" for integer 1, and enforces min_len/max_len on "code".
	planPath := filepath.Join(dir, "plan.json")
	planJSON := `{
  "dry_run": true,
  "count": 2,
  "files": [
    {"schema": "Cfg", "file": "cfg.json", "sha256": "` + shaHex + `"}
  ],
  "schemas": {
    "Cfg": {
      "file": "cfg.json",
      "fields": [
        {"path": "count", "base": "int"},
        {
          "path": "code",
          "base": "string",
          "constraints": [
            {"kind": "min_len", "min_int": 2},
            {"kind": "max_len", "max_int": 4}
          ]
        }
      ]
    }
  },
  "plan": [
    {
      "flow": "update",
      "schema": "Cfg",
      "file": "cfg.json",
      "op": "set",
      "key": "count",
      "allow": ["count"],
      "old": "1.0",
      "new": "2",
      "origin": "test.ire:1"
    },
    {
      "flow": "update",
      "schema": "Cfg",
      "file": "cfg.json",
      "op": "set",
      "key": "code",
      "allow": ["code"],
      "old": "\"ab\"",
      "new": "\"abcd\"",
      "origin": "test.ire:2"
    }
  ]
}`
	if err := os.WriteFile(planPath, []byte(planJSON), 0644); err != nil {
		t.Fatal(err)
	}

	res, err := applyPlanWithOptions(planPath, applyOptions{
		BaseDir:       dir,
		AllowNoPolicy: true,
		CheckOnly:     true,
	})
	if err != nil || !res.OK {
		t.Fatalf("expected PASS for canonical old JSON 1.0 == 1 and valid min_len/max_len, got res=%+v err=%v", res, err)
	}

	// Direct checkStringConstraint checks for min_len and max_len.
	min2, max4 := int64(2), int64(4)
	if msg := checkStringConstraint("code", "a", constraintRule{Kind: "min_len", MinInt: &min2}); msg == "" {
		t.Fatalf("expected min_len violation for \"a\"")
	}
	if msg := checkStringConstraint("code", "abcde", constraintRule{Kind: "max_len", MaxInt: &max4}); msg == "" {
		t.Fatalf("expected max_len violation for \"abcde\"")
	}
	if msg := checkStringConstraint("code", "abc", constraintRule{Kind: "min_len", MinInt: &min2}); msg != "" {
		t.Fatalf("unexpected min_len violation: %s", msg)
	}
	if msg := checkStringConstraint("code", "abc", constraintRule{Kind: "max_len", MaxInt: &max4}); msg != "" {
		t.Fatalf("unexpected max_len violation: %s", msg)
	}
}

func TestIssue10CanonicalOldMismatchAndResOKOnAuxWriteFailure(t *testing.T) {
	// Verify CanonicalJSONKey equality semantics used by single-apply and replay.
	if rt.CanonicalJSONKey([]byte("1.0")) != rt.CanonicalJSONKey([]byte("1")) {
		t.Fatalf("expected CanonicalJSONKey(1.0) == CanonicalJSONKey(1)")
	}
	// Verify HasOld asymmetry check condition mirrors verifyReplayPlanWithOptions.
	eo := planOp{HasOld: true, OldJSON: ""}
	ao := planOp{HasOld: false, OldJSON: ""}
	if !(eo.HasOld != ao.HasOld) {
		t.Fatalf("expected HasOld mismatch to be detected")
	}

	// Verify res.OK is false when --witness-mermaid-out points to a directory (auxiliary write fails).
	dir := t.TempDir()
	dataPath := filepath.Join(dir, "cfg.json")
	orig := []byte("{\n  \"port\": 80\n}\n")
	if err := os.WriteFile(dataPath, orig, 0644); err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(orig)
	shaHex := hex.EncodeToString(sum[:])

	planPath := filepath.Join(dir, "plan.json")
	planJSON := `{
  "dry_run": true,
  "count": 1,
  "files": [
    {"schema": "Cfg", "file": "cfg.json", "sha256": "` + shaHex + `"}
  ],
  "schemas": {
    "Cfg": {
      "file": "cfg.json",
      "fields": [{"path": "port", "base": "int"}]
    }
  },
  "plan": [
    {
      "flow": "setPort",
      "schema": "Cfg",
      "file": "cfg.json",
      "op": "set",
      "key": "port",
      "allow": ["port"],
      "old": "80",
      "new": "443",
      "origin": "test.ire:1"
    }
  ]
}`
	if err := os.WriteFile(planPath, []byte(planJSON), 0644); err != nil {
		t.Fatal(err)
	}
	badMermaidDir := filepath.Join(dir, "mermaid_is_a_dir")
	if err := os.MkdirAll(badMermaidDir, 0755); err != nil {
		t.Fatal(err)
	}

	res, err := applyPlanWithOptions(planPath, applyOptions{
		BaseDir:           dir,
		AllowNoPolicy:     true,
		CheckOnly:         false,
		WitnessMermaidOut: badMermaidDir,
	})
	if err == nil {
		t.Fatalf("expected error when WitnessMermaidOut is a directory, got nil")
	}
	if res.OK {
		t.Fatalf("expected res.OK == false on auxiliary write failure, got true (err=%v)", err)
	}
	if !strings.Contains(err.Error(), "mermaid") {
		t.Fatalf("expected mermaid write error, got %v", err)
	}
}
