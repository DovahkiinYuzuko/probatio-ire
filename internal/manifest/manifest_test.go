package manifest_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/parser"
)

func buildManifest(t *testing.T, src string) *manifest.Manifest {
	t.Helper()
	cp := checkProgram(t, src)
	return manifest.Build(cp)
}

func checkProgram(t *testing.T, src string) *checker.CheckedProgram {
	t.Helper()
	f, pds := parser.ParseSource("contract.ire", src)
	if len(pds) > 0 {
		t.Fatalf("parse errors: %v", pds)
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cds) > 0 {
		t.Fatalf("check errors: %v", cds)
	}
	return cp
}

func TestFormatTextAndLoadJSONRoundTrip(t *testing.T) {
	src := `
type Port = int where 1..65535 accept(80) reject(0)
struct User { id: int, name: string }
schema Cfg @ "cfg.json" {
  port: Port
  note: string?
}
tag Checked
extern pure fn strings.TrimSpace(s: string) -> string as trim
flow check() read Cfg.port produces Checked {
  let _ = Cfg.port.get()
}
`
	m := buildManifest(t, src)
	txt := manifest.FormatText(m)
	for _, want := range []string{"Types:", "type Port", "[accept:1 reject:1]", "Structs:", "struct User", "Schemas:", "schema Cfg (cfg.json)", "Tags: Checked", "Externs:", "extern [pure] trim", "Functions & Flows:", "flow check()"} {
		if !strings.Contains(txt, want) {
			t.Fatalf("FormatText missing %q:\n%s", want, txt)
		}
	}
	raw, err := manifest.FormatJSON(m)
	if err != nil {
		t.Fatal(err)
	}
	p := filepath.Join(t.TempDir(), "manifest.json")
	if err := os.WriteFile(p, raw, 0644); err != nil {
		t.Fatal(err)
	}
	loaded, err := manifest.LoadJSON(p)
	if err != nil {
		t.Fatalf("LoadJSON failed: %v", err)
	}
	if len(loaded.Types) != 1 || len(loaded.Structs) != 1 || len(loaded.Schemas) != 1 || len(loaded.Tags) != 1 || len(loaded.Externs) != 1 || len(loaded.Funcs) != 1 {
		t.Fatalf("round-trip mismatch: %+v", loaded)
	}
	if diff := manifest.Diff(loaded, m); len(diff) != 0 {
		t.Fatalf("expected empty diff after round-trip, got %+v", diff)
	}
}

func hasDiff(entries []manifest.DiffEntry, kind, symbol, risk string) bool {
	for _, e := range entries {
		if e.Kind == kind && e.Symbol == symbol && (risk == "" || e.Risk == risk) {
			return true
		}
	}
	return false
}

func TestDiffDetectsStructsSignaturesTagsOptionalTypeAndProduces(t *testing.T) {
	oldSrc := `
struct User { id: int, name: string }
schema S @ "s.json" {
  port: int?
  label: string
}
tag OldTag
tag Gate
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn parse(x: string) -> string { return x }
flow step(a: int) -> int { return a }
`
	newSrc := `
struct User { id: string, name: string, active: bool }
struct Extra { v: int }
schema S @ "s.json" {
  port: string
  label: int?
}
tag Gate
tag NewTag
extern pure fn strings.TrimSpace(s: string, cut: string) -> int as trim
fn parse(x: string) -> int { return 0 }
flow step(a: string) -> int produces Gate { return 0 }
flow newProducer() produces Gate {}
`
	oldM := buildManifest(t, oldSrc)
	newM := buildManifest(t, newSrc)
	diff := manifest.Diff(oldM, newM)

	checks := []struct {
		kind, symbol, risk string
	}{
		{"struct_field_changed", "User.id", "HIGH"},
		{"struct_field_added", "User.active", "MEDIUM"},
		{"struct_added", "Extra", "LOW"},
		{"schema_field_tightened", "S.port", "LOW"},
		{"schema_field_changed", "S.port", "HIGH"},
		{"schema_field_relaxed", "S.label", "HIGH"},
		{"schema_field_changed", "S.label", "HIGH"},
		{"tag_removed", "OldTag", "MEDIUM"},
		{"tag_added", "NewTag", "LOW"},
		{"extern_params_changed", "trim", "HIGH"},
		{"extern_return_changed", "trim", "HIGH"},
		{"func_return_changed", "parse", "HIGH"},
		{"func_params_changed", "step", "HIGH"},
		{"produces_added", "step", "HIGH"},
		{"flow_added", "newProducer", "HIGH"},
	}
	for _, c := range checks {
		if !hasDiff(diff, c.kind, c.symbol, c.risk) {
			t.Errorf("missing diff entry kind=%s symbol=%s risk=%s; got %+v", c.kind, c.symbol, c.risk, diff)
		}
	}
	if !manifest.HasExpansion(diff) {
		t.Fatalf("expected HasExpansion=true")
	}

	// Struct removed & field removed
	smaller := buildManifest(t, `
struct User { id: int }
`)
	diff2 := manifest.Diff(oldM, smaller)
	if !hasDiff(diff2, "struct_field_removed", "User.name", "HIGH") {
		t.Errorf("expected struct_field_removed for User.name, got %+v", diff2)
	}
	diff3 := manifest.Diff(oldM, buildManifest(t, `tag Gate`))
	if !hasDiff(diff3, "struct_removed", "User", "MEDIUM") {
		t.Errorf("expected struct_removed for User, got %+v", diff3)
	}

	// produces_added alone must trigger HasExpansion
	pOld := buildManifest(t, "tag Gate\nflow g() {}\n")
	pNew := buildManifest(t, "tag Gate\nflow g() produces Gate {}\n")
	pDiff := manifest.Diff(pOld, pNew)
	if !manifest.HasExpansion(pDiff) || !hasDiff(pDiff, "produces_added", "g", "HIGH") {
		t.Fatalf("produces_added must be HIGH and expand: %+v", pDiff)
	}
}

func TestDiffSimultaneousOptionalityOnlyDoesNotDuplicateTypeChange(t *testing.T) {
	oldM := buildManifest(t, `schema S @ "s.json" { port: int }`)
	newM := buildManifest(t, `schema S @ "s.json" { port: int? }`)
	diff := manifest.Diff(oldM, newM)
	if !hasDiff(diff, "schema_field_relaxed", "S.port", "HIGH") {
		t.Fatalf("expected schema_field_relaxed, got %+v", diff)
	}
	if hasDiff(diff, "schema_field_changed", "S.port", "") {
		t.Fatalf("did not expect schema_field_changed when only optionality changed: %+v", diff)
	}
}

func TestLoadJSONStrictRejections(t *testing.T) {
	dir := t.TempDir()
	cases := map[string]string{
		"duplicate_key":         `{"version": 1, "version": 2, "types": [], "structs": [], "schemas": [], "tags": [], "externs": [], "funcs": []}`,
		"duplicate_unicode_key": `{"version": 1, "\u0076ersion": 1}`,
		"trailing_garbage":      `{"version": 1} junk`,
		"non_object_root":       `[]`,
		"unknown_field":         `{"version": 1, "evil": true}`,
		"wrong_version_type":    `{"version": "1"}`,
		"wrong_funcs_type":      `{"version": 1, "funcs": {}}`,
	}
	for name, body := range cases {
		t.Run(name, func(t *testing.T) {
			p := filepath.Join(dir, name+".json")
			if err := os.WriteFile(p, []byte(body), 0644); err != nil {
				t.Fatal(err)
			}
			if _, err := manifest.LoadJSON(p); err == nil {
				t.Fatalf("case %s: expected strict LoadJSON rejection, got nil", name)
			}
		})
	}
}

func TestCheckTraceV2FlowScopedAndRejectsLegacy(t *testing.T) {
	cp := checkProgram(t, `
schema Service @ "service.json" {
  version: string
}
schema Flags @ "flags.json" {
  secret: string
}
fn pureHelper() -> int { return 1 }
flow flowA() read Service.version {
  let _ = Service.version.get()
}
flow flowB() read Flags.secret write Flags.secret {
  let _ = Flags.secret.get()
  emit Flags.secret.set("x")
}
`)
	dir := t.TempDir()
	writeFile := func(name, body string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(body), 0644); err != nil {
			t.Fatal(err)
		}
		return p
	}

	// Legacy v1 trace MUST be rejected with an error
	legacy := writeFile("legacy.json", `{"reads":{"service.json":["version"]},"writes":{}}`)
	if _, err := manifest.CheckTrace(cp, legacy); err == nil {
		t.Fatalf("expected legacy v1 trace to be rejected")
	}

	// Cross-flow privilege violation: flowA reading Flags.secret (even though flowB can read it!)
	crossFlow := writeFile("cross.json", `{
  "version": 2,
  "events": [
    {"sequence": 1, "flow": "flowA", "operation": "read", "schema": "Flags", "key": "secret", "origin": "x.ire:1", "result": "success"}
  ]
}`)
	rep, err := manifest.CheckTrace(cp, crossFlow)
	if err != nil {
		t.Fatalf("unexpected parse error for valid v2 cross-flow trace: %v", err)
	}
	if rep.OK || len(rep.UndeclaredReads) != 1 || !strings.Contains(rep.UndeclaredReads[0], "flowA") {
		t.Fatalf("expected cross-flow undeclared read for flowA, got %+v", rep)
	}

	// Valid v2 trace matching per-flow capabilities
	valid := writeFile("valid.json", `{
  "version": 2,
  "events": [
    {"sequence": 1, "flow": "flowA", "operation": "read", "schema": "Service", "key": "version", "origin": "a.ire:1", "result": "success"},
    {"sequence": 2, "flow": "flowB", "operation": "write", "schema": "Flags", "key": "secret", "origin": "b.ire:2", "result": "success"}
  ]
}`)
	rep, err = manifest.CheckTrace(cp, valid)
	if err != nil || !rep.OK {
		t.Fatalf("expected clean v2 trace, err=%v rep=%+v", err, rep)
	}

	// Event attributed to pure fn or unknown flow must fail rep.OK
	pureEvt := writeFile("pure.json", `{
  "version": 2,
  "events": [
    {"sequence": 1, "flow": "pureHelper", "operation": "read", "schema": "Service", "key": "version", "origin": "p.ire:1", "result": "success"}
  ]
}`)
	rep, err = manifest.CheckTrace(cp, pureEvt)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if rep.OK {
		t.Fatalf("expected event from pure fn to fail CheckTrace, got %+v", rep)
	}

	// Non-monotonic sequence, wrong version, bad operation rejected
	for name, body := range map[string]string{
		"wrong_version":   `{"version": 1, "events": []}`,
		"bad_sequence":    `{"version": 2, "events": [{"sequence": 2, "flow": "flowA", "operation": "read", "schema": "Service", "key": "version", "origin": "a:1", "result": "success"}, {"sequence": 1, "flow": "flowA", "operation": "read", "schema": "Service", "key": "version", "origin": "a:2", "result": "success"}]}`,
		"bad_operation":   `{"version": 2, "events": [{"sequence": 1, "flow": "flowA", "operation": "exec", "schema": "Service", "key": "version", "origin": "a:1", "result": "success"}]}`,
		"bad_result":      `{"version": 2, "events": [{"sequence": 1, "flow": "flowA", "operation": "read", "schema": "Service", "key": "version", "origin": "a:1", "result": "maybe"}]}`,
		"missing_events":  `{"version": 2}`,
		"unknown_field":   `{"version": 2, "events": [], "extra": 1}`,
	} {
		t.Run(name, func(t *testing.T) {
			p := writeFile(name+".json", body)
			if _, err := manifest.CheckTrace(cp, p); err == nil {
				t.Fatalf("case %s: expected error, got nil", name)
			}
		})
	}
}
