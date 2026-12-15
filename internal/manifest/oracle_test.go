package manifest_test

import (
	"os"
	"path/filepath"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/parser"
)

func loadManifestStr(t *testing.T, raw string) (*manifest.Manifest, error) {
	t.Helper()
	p := filepath.Join(t.TempDir(), "m.json")
	if err := os.WriteFile(p, []byte(raw), 0644); err != nil {
		t.Fatal(err)
	}
	return manifest.LoadJSON(p)
}

func TestOracleManifestDiffAndTraceV2(t *testing.T) {
	t.Run("MD-01_unicode_duplicate_nested", func(t *testing.T) {
		raw := `{"version":1,"types":[],"structs":[{"name":"S","fields":[{"name":"x","type":"int","\u0074ype":"string"}]}],"schemas":[],"tags":[],"externs":[],"funcs":[]}`
		if _, err := loadManifestStr(t, raw); err == nil {
			t.Fatalf("expected strict rejection of unicode-escaped duplicate nested key")
		}
	})

	t.Run("MD-02_non_integer_version_and_trailing_token", func(t *testing.T) {
		cases := []string{
			`{"version":1.0,"types":[],"structs":[],"schemas":[],"tags":[],"externs":[],"funcs":[]}`,
			`{"version":1e0,"types":[],"structs":[],"schemas":[],"tags":[],"externs":[],"funcs":[]}`,
			`{"version":"1","types":[],"structs":[],"schemas":[],"tags":[],"externs":[],"funcs":[]}`,
			`{"version":1,"types":[],"structs":[],"schemas":[],"tags":[],"externs":[],"funcs":[]} {}`,
			"{\"version\":1,\"types\":[],\"structs\":[],\"schemas\":[],\"tags\":[\"\xff\"],\"externs\":[],\"funcs\":[]}",
		}
		for i, c := range cases {
			if _, err := loadManifestStr(t, c); err == nil {
				t.Fatalf("case %d unexpectedly accepted: %s", i, c)
			}
		}
	})

	t.Run("MD-03_struct_and_schema_simultaneous_optional_and_type", func(t *testing.T) {
		oldM := &manifest.Manifest{
			Version: 1,
			Structs: []manifest.StructEntry{{Name: "Rec", Fields: []manifest.FieldEntry{{Name: "count", Type: "int", Optional: false}}}},
			Schemas: []manifest.SchemaEntry{{Name: "App", File: "app.json", Fields: []manifest.FieldEntry{
				{Name: "count", Type: "int", Optional: false},
				{Name: "label", Type: "string?", Optional: true},
			}}},
		}
		newM := &manifest.Manifest{
			Version: 1,
			Structs: []manifest.StructEntry{{Name: "Rec", Fields: []manifest.FieldEntry{{Name: "count", Type: "string?", Optional: true}}}},
			Schemas: []manifest.SchemaEntry{{Name: "App", File: "app.json", Fields: []manifest.FieldEntry{
				{Name: "count", Type: "string?", Optional: true},
				{Name: "label", Type: "bool", Optional: false},
			}}},
		}
		diffs := manifest.Diff(oldM, newM)
		seen := map[string]bool{}
		for _, d := range diffs {
			seen[d.Kind+":"+d.Symbol] = true
		}
		for _, want := range []string{
			"struct_field_relaxed:Rec.count",
			"struct_field_changed:Rec.count",
			"schema_field_relaxed:App.count",
			"schema_field_changed:App.count",
			"schema_field_tightened:App.label",
			"schema_field_changed:App.label",
		} {
			if !seen[want] {
				t.Fatalf("missing diff entry %q in %+v", want, diffs)
			}
		}
	})

	t.Run("MD-04_high_count_no_double_count", func(t *testing.T) {
		oldM := &manifest.Manifest{
			Version: 1,
			Tags:    []string{"AuditOk"},
			Funcs:   []manifest.FuncEntry{{Name: "deploy", Kind: "flow", Return: "Unit"}},
		}
		newM := &manifest.Manifest{
			Version: 1,
			Tags:    []string{"AuditOk(scope)"},
			Funcs: []manifest.FuncEntry{
				{Name: "deploy", Kind: "flow", Return: "Unit", Produces: []string{"VersionVerified(v)"}},
				{Name: "migrate", Kind: "flow", Return: "Unit", Produces: []string{"GateChecked"}},
				{Name: "inspect", Kind: "flow", Return: "Unit", Produces: []string{}},
			},
		}
		diffs := manifest.Diff(oldM, newM)
		// Expected HIGH entries: tag_changed (AuditOk), produces_added (deploy), flow_added (migrate, not double-counted with produces_added).
		if got := manifest.HighCount(diffs); got != 3 {
			t.Fatalf("expected high_count=3, got %d; diffs=%+v", got, diffs)
		}
		for _, d := range diffs {
			if d.Symbol == "migrate" && d.Kind != "flow_added" {
				t.Fatalf("unexpected duplicate diff for added flow migrate: %+v", diffs)
			}
			if d.Symbol == "inspect" && d.Risk != "MEDIUM" {
				t.Fatalf("expected inspect flow_added without produces to be MEDIUM, got %+v", d)
			}
		}
	})

	t.Run("MD-05_nested_null_unknown_field_rejected", func(t *testing.T) {
		raw := `{"version":1,"types":[],"structs":[],"schemas":[],"tags":[],"externs":[{"name":"e","pure":true,"go_pkg":"strings","go_symbol":"ToLower","params":["string"],"return":"string","extra":null}],"funcs":[]}`
		if _, err := loadManifestStr(t, raw); err == nil {
			t.Fatalf("expected unknown nested null field to be rejected")
		}
	})

	src := `
schema S @ "config/app.json" {
  user: string
  username: string
  a: string
  b: string
}
fn compute() -> string { return "x" }
flow flowA() -> Result<Unit, Error> read S.a, S.user {
  let _ = S.a.get()?
  let _ = S.user.get()?
  return Ok(unit())
}
flow flowB() -> Result<Unit, Error> read S.b write S.a {
  let _ = S.b.get()?
  emit S.a.set("ok")
  return Ok(unit())
}
`
	f, pds := parser.ParseSource("t.ire", src)
	if len(pds) > 0 {
		t.Fatal(pds)
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cds) > 0 {
		t.Fatal(cds)
	}
	writeTrace := func(body string) string {
		p := filepath.Join(t.TempDir(), "trace.json")
		_ = os.WriteFile(p, []byte(body), 0644)
		return p
	}

	t.Run("TC-01_per_flow_isolation_on_missing_and_error", func(t *testing.T) {
		tp := writeTrace(`{"version":2,"events":[
			{"sequence":1,"flow":"flowA","operation":"read","schema":"S","key":"b","origin":"x:1","result":"missing"},
			{"sequence":2,"flow":"flowA","operation":"delete","schema":"S","key":"a","origin":"x:2","result":"error"}
		]}`)
		rep, err := manifest.CheckTrace(cp, tp)
		if err != nil {
			t.Fatal(err)
		}
		if rep.OK || len(rep.UndeclaredReads) != 1 || len(rep.UndeclaredWrites) != 1 {
			t.Fatalf("expected 1 undeclared read + 1 undeclared write, got %+v", rep)
		}
	})

	t.Run("TC-02_int64_high_monotonic_sequence", func(t *testing.T) {
		tpOK := writeTrace(`{"version":2,"events":[
			{"sequence":9223372036854775806,"flow":"flowA","operation":"read","schema":"S","key":"a","origin":"x:1","result":"success"},
			{"sequence":9223372036854775807,"flow":"flowA","operation":"read","schema":"S","key":"user","origin":"x:2","result":"success"}
		]}`)
		rep, err := manifest.CheckTrace(cp, tpOK)
		if err != nil || !rep.OK {
			t.Fatalf("expected high int64 monotonic sequence to pass, err=%v rep=%+v", err, rep)
		}
		tpZero := writeTrace(`{"version":2,"events":[{"sequence":0,"flow":"flowA","operation":"read","schema":"S","key":"a","origin":"x:1","result":"success"}]}`)
		if _, err := manifest.CheckTrace(cp, tpZero); err == nil {
			t.Fatalf("expected sequence 0 to fail")
		}
	})

	t.Run("TC-03_hybrid_legacy_and_null_events", func(t *testing.T) {
		for _, body := range []string{
			`{"version":2,"events":[],"reads":{},"writes":{}}`,
			`{"version":2}`,
			`{"version":2,"events":null}`,
		} {
			if _, err := manifest.CheckTrace(cp, writeTrace(body)); err == nil {
				t.Fatalf("expected rejection for %s", body)
			}
		}
	})

	t.Run("TC-04_pure_fn_and_sibling_prefix", func(t *testing.T) {
		tp := writeTrace(`{"version":2,"events":[
			{"sequence":1,"flow":"compute","operation":"read","schema":"S","key":"a","origin":"x:1","result":"success"},
			{"sequence":2,"flow":"flowA","operation":"read","schema":"S","key":"username","origin":"x:2","result":"success"}
		]}`)
		rep, err := manifest.CheckTrace(cp, tp)
		if err != nil {
			t.Fatal(err)
		}
		if rep.OK || len(rep.UnknownFlows) != 1 || len(rep.UndeclaredReads) != 1 {
			t.Fatalf("expected unknown flow compute + undeclared read username, got %+v", rep)
		}
	})

	t.Run("TC-05_explicit_empty_file_rejected", func(t *testing.T) {
		tp := writeTrace(`{"version":2,"events":[
			{"sequence":1,"flow":"flowA","operation":"read","schema":"S","file":"","key":"a","origin":"x:1","result":"success"}
		]}`)
		rep, err := manifest.CheckTrace(cp, tp)
		if err != nil {
			t.Fatal(err)
		}
		if rep.OK || len(rep.UnknownFiles) != 1 {
			t.Fatalf("expected explicit empty file string to fail, got %+v", rep)
		}
	})
}
