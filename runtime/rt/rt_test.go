package rt

import (
	"bytes"
	"errors"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestParseStrictJSONRejections(t *testing.T) {
	bad := []struct {
		name string
		src  []byte
	}{
		{"duplicate_key", []byte(`{"a": 1, "a": 2}`)},
		{"duplicate_key_unicode_escape", []byte(`{"a": 1, "\u0061": 2}`)},
		{"duplicate_nested_key", []byte(`{"x": {"k": 1, "k": 2}}`)},
		{"leading_zero", []byte(`{"n": 01}`)},
		{"trailing_comma", []byte(`{"a": 1,}`)},
		{"trailing_garbage", []byte(`{"a": 1} extra`)},
		{"unescaped_control", []byte("{\"a\": \"hi\nthere\"}")},
		{"invalid_surrogate_lone_high", []byte(`{"a": "\uD800"}`)},
		{"invalid_surrogate_lone_low", []byte(`{"a": "\uDC00"}`)},
		{"invalid_utf8_byte", []byte{'{', '"', 'a', '"', ':', '"', 0xff, '"', '}'}},
		{"invalid_utf8_overlong", []byte{'"', 0xc0, 0xaf, '"'}},
		{"single_quotes", []byte(`{'a': 1}`)},
		{"empty_input", []byte(`   `)},
		{"depth_513_arrays", append(bytes.Repeat([]byte("["), maxJSONDepth+1), bytes.Repeat([]byte("]"), maxJSONDepth+1)...)},
		{"depth_513_objects", []byte(strings.Repeat(`{"a":`, maxJSONDepth+1) + "1" + strings.Repeat("}", maxJSONDepth+1))},
	}
	for _, tc := range bad {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseStrictJSON(tc.src); err == nil {
				t.Fatalf("expected error for %s, got nil", tc.name)
			}
		})
	}
}

func TestParseStrictJSONBoundaries(t *testing.T) {
	t.Run("depth_512_allowed", func(t *testing.T) {
		okArr := append(bytes.Repeat([]byte("["), maxJSONDepth), bytes.Repeat([]byte("]"), maxJSONDepth)...)
		if _, err := ParseStrictJSON(okArr); err != nil {
			t.Fatalf("expected depth %d array to parse, got: %v", maxJSONDepth, err)
		}
	})
	t.Run("negative_zero_and_int64_bounds", func(t *testing.T) {
		src := `{"neg_zero": -0, "min_i64": -9223372036854775808, "max_i64": 9223372036854775807}`
		root, err := ParseStrictJSON([]byte(src))
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		for k, wantRaw := range map[string]string{
			"neg_zero": "-0",
			"min_i64":  "-9223372036854775808",
			"max_i64":  "9223372036854775807",
		} {
			n, ok := root.GetPath(k)
			if !ok || n.Kind != JSONNumber || string(n.Raw) != wantRaw {
				t.Fatalf("key %s: got ok=%v raw=%q, want %q", k, ok, string(n.Raw), wantRaw)
			}
		}
	})
}

func TestEncodeJSONFloat(t *testing.T) {
	if got := string(EncodeJSONFloat(1.25)); got != "1.25" {
		t.Fatalf("got %q, want 1.25", got)
	}
	for _, tc := range []struct {
		name string
		val  float64
	}{
		{"nan", math.NaN()},
		{"pos_inf", math.Inf(1)},
		{"neg_inf", math.Inf(-1)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defer func() {
				r := recover()
				if r == nil {
					t.Fatalf("expected panic for %s", tc.name)
				}
			}()
			_ = EncodeJSONFloat(tc.val)
		})
	}
}

func TestParseStrictJSONSurrogatesAndRawPreservation(t *testing.T) {
	src := `{
  "emoji": "\uD83D\uDE80",
  "big_id": 9007199254740993,
  "exact_float": 1.5000,
  "ui": {"theme": "light"},
  "unmanaged": {"a":1,   "b": 999999999999999999999}
}`
	root, err := ParseStrictJSON([]byte(src))
	if err != nil {
		t.Fatalf("unexpected parse error: %v", err)
	}
	emoji, ok := root.GetPath("emoji")
	if !ok || emoji.Str != "🚀" {
		t.Fatalf("expected rocket emoji, got ok=%v str=%q", ok, emoji.Str)
	}
	// Case sensitivity: "Big_ID" must NOT match "big_id"
	if _, ok := root.GetPath("Big_ID"); ok {
		t.Fatalf("expected case-sensitive lookup to miss Big_ID")
	}
	newVal, err := ParseStrictJSON([]byte(`"dark"`))
	if err != nil {
		t.Fatal(err)
	}
	if err := root.SetPath("ui.theme", newVal); err != nil {
		t.Fatal(err)
	}
	out := string(root.FormatPretty())
	for _, want := range []string{
		`"big_id": 9007199254740993`,
		`"exact_float": 1.5000`,
		`"unmanaged": {"a":1,   "b": 999999999999999999999}`,
		`"theme": "dark"`,
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %s verbatim in output:\n%s", want, out)
		}
	}
}

func TestTxViewKeysAndDeleteDynamic(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "config.json")
	orig := "{\n  \"meta\": {\"note\": \"hello\", \"secret\": \"topsecret\"}\n}\n"
	if err := os.WriteFile(cfgPath, []byte(orig), 0644); err != nil {
		t.Fatal(err)
	}
	tx, err := NewTx([]*SchemaSpec{{Name: "Config", File: cfgPath}}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	viewRes := tx.ViewKeys("main", "Config", "test:view", "meta.note")
	if !viewRes.IsOk {
		t.Fatalf("ViewKeys failed: %s", viewRes.Err)
	}
	if got := viewRes.Val.GetString("meta.note"); !got.Some || got.Val != "hello" {
		t.Fatalf("expected Some(hello), got %+v", got)
	}
	if got := viewRes.Val.GetString("meta.secret"); got.Some {
		t.Fatalf("unprojected secret leaked into JsonView: %+v", got)
	}
	// Disallowed delete returns BoundaryError
	tx.StageDeleteDynamic("main", "Config", []string{"meta.note"}, "meta.secret", "test:del-bad")
	err = tx.Commit()
	var be *BoundaryError
	if !errors.As(err, &be) {
		t.Fatalf("expected BoundaryError on disallowed delete, got %T: %v", err, err)
	}
	// Allowed delete removes only meta.note
	tx.Discard()
	tx.StageDeleteDynamic("main", "Config", []string{"meta.note"}, "meta.note", "test:del-ok")
	if err := tx.Commit(); err != nil {
		t.Fatalf("allowed delete failed: %v", err)
	}
	updated, _ := os.ReadFile(cfgPath)
	if strings.Contains(string(updated), `"note"`) || !strings.Contains(string(updated), `"secret": "topsecret"`) {
		t.Fatalf("unexpected content after deleteDynamic:\n%s", updated)
	}
}

func TestTxMultiFileRollbackOnPartialFailure(t *testing.T) {
	dir := t.TempDir()
	aPath := filepath.Join(dir, "a.json")
	bPath := filepath.Join(dir, "b.json")
	aOrig := "{\n  \"v\": 1\n}\n"
	bOrig := "{\n  \"v\": \"ok\"\n}\n"
	_ = os.WriteFile(aPath, []byte(aOrig), 0644)
	_ = os.WriteFile(bPath, []byte(bOrig), 0644)

	valB := func(root *JsonNode) error {
		n, ok := root.GetPath("v")
		if !ok || n.Kind != JSONString || n.Str != "ok" {
			return errors.New("b.v must stay ok")
		}
		return nil
	}

	t.Run("schema_failure_on_second_file", func(t *testing.T) {
		tx, err := NewTx([]*SchemaSpec{
			{Name: "A", File: aPath},
			{Name: "B", File: bPath, Validate: valB},
		}, false, false)
		if err != nil {
			t.Fatal(err)
		}
		tx.StageSet("main", "A", "v", []byte("2"), "test:a")
		tx.StageSet("main", "B", "v", []byte(`"bad"`), "test:b")
		err = tx.Commit()
		var se *SchemaError
		if !errors.As(err, &se) {
			t.Fatalf("expected SchemaError, got %T: %v", err, err)
		}
		aGot, _ := os.ReadFile(aPath)
		bGot, _ := os.ReadFile(bPath)
		if string(aGot) != aOrig || string(bGot) != bOrig {
			t.Fatalf("partial write leaked: a=%q b=%q", aGot, bGot)
		}
	})

	t.Run("conflict_on_second_file", func(t *testing.T) {
		tx, err := NewTx([]*SchemaSpec{
			{Name: "A", File: aPath},
			{Name: "B", File: bPath},
		}, false, false)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := tx.ReadNode("main", "B", "v", "test:read-b"); err != nil {
			t.Fatal(err)
		}
		bExt := "{\n  \"v\": \"external\"\n}\n"
		_ = os.WriteFile(bPath, []byte(bExt), 0644)
		tx.StageSet("main", "A", "v", []byte("3"), "test:a")
		tx.StageSet("main", "B", "v", []byte(`"mine"`), "test:b")
		err = tx.Commit()
		var ce *ConflictError
		if !errors.As(err, &ce) {
			t.Fatalf("expected ConflictError, got %T: %v", err, err)
		}
		aGot, _ := os.ReadFile(aPath)
		bGot, _ := os.ReadFile(bPath)
		if string(aGot) != aOrig || string(bGot) != bExt {
			t.Fatalf("partial write leaked on conflict: a=%q b=%q", aGot, bGot)
		}
	})
}

func TestTxAllowlistSchemaConflictAndSymlink(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "config.json")
	orig := "{\n  \"theme\": \"light\",\n  \"secret\": \"keep\"\n}\n"
	if err := os.WriteFile(cfgPath, []byte(orig), 0644); err != nil {
		t.Fatal(err)
	}

	validate := func(root *JsonNode) error {
		n, ok := root.GetPath("theme")
		if !ok || n.Kind != JSONString || (n.Str != "light" && n.Str != "dark") {
			return errors.New("theme must be light or dark")
		}
		return nil
	}

	// 1. Disallowed dynamic key rolls back cleanly with BoundaryError
	tx, err := NewTx([]*SchemaSpec{{Name: "Config", File: cfgPath, Validate: validate}}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	tx.StageSet("main", "Config", "theme", []byte(`"dark"`), "test:1")
	tx.StageSetDynamic("main", "Config", []string{"theme"}, "secret", JsonStr("pwned"), "test:2")
	err = tx.Commit()
	var be *BoundaryError
	if !errors.As(err, &be) || be.Key != "secret" {
		t.Fatalf("expected BoundaryError for secret, got %T: %v", err, err)
	}
	after, _ := os.ReadFile(cfgPath)
	if string(after) != orig {
		t.Fatalf("file modified despite disallowed dynamic key:\n%s", after)
	}

	// 2. Schema violation on allowed dynamic key rolls back cleanly with SchemaError
	tx, err = NewTx([]*SchemaSpec{{Name: "Config", File: cfgPath, Validate: validate}}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	tx.StageSetDynamic("main", "Config", []string{"theme"}, "theme", JsonStr("blue"), "test:3")
	err = tx.Commit()
	var se *SchemaError
	if !errors.As(err, &se) {
		t.Fatalf("expected SchemaError for invalid dynamic value, got %T: %v", err, err)
	}
	after, _ = os.ReadFile(cfgPath)
	if string(after) != orig {
		t.Fatalf("file modified despite schema error:\n%s", after)
	}

	// 3. Concurrent external modification triggers ConflictError
	tx, err = NewTx([]*SchemaSpec{{Name: "Config", File: cfgPath, Validate: validate}}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := tx.ReadNode("main", "Config", "theme", "test:4"); err != nil {
		t.Fatal(err)
	}
	external := "{\n  \"theme\": \"light\",\n  \"secret\": \"changed_externally\"\n}\n"
	if err := os.WriteFile(cfgPath, []byte(external), 0644); err != nil {
		t.Fatal(err)
	}
	tx.StageSet("main", "Config", "theme", []byte(`"dark"`), "test:5")
	err = tx.Commit()
	var ce *ConflictError
	if !errors.As(err, &ce) {
		t.Fatalf("expected ConflictError, got %T: %v", err, err)
	}
	after, _ = os.ReadFile(cfgPath)
	if string(after) != external {
		t.Fatalf("external concurrent change was overwritten:\n%s", after)
	}

	// 4. Dry-run emits JSON plan without mutating file
	tx, err = NewTx([]*SchemaSpec{{Name: "Config", File: cfgPath, Validate: validate}}, true, false)
	if err != nil {
		t.Fatal(err)
	}
	var planBuf bytes.Buffer
	tx.SetDryRunWriter(&planBuf)
	tx.StageSet("main", "Config", "theme", []byte(`"dark"`), "test:6")
	if err := tx.Commit(); err != nil {
		t.Fatalf("unexpected dry-run error: %v", err)
	}
	if !strings.Contains(planBuf.String(), `"dry_run": true`) {
		t.Fatalf("expected dry_run JSON output, got:\n%s", planBuf.String())
	}
	after, _ = os.ReadFile(cfgPath)
	if string(after) != external {
		t.Fatalf("dry-run mutated file")
	}

	// 5. Symlink-aliased physical schema files rejected at NewTx
	linkPath := filepath.Join(dir, "alias.json")
	if err := os.Symlink(cfgPath, linkPath); err != nil {
		t.Skipf("symlink unavailable: %v", err)
	}
	_, err = NewTx([]*SchemaSpec{
		{Name: "A", File: cfgPath, Validate: validate},
		{Name: "B", File: linkPath, Validate: validate},
	}, false, false)
	if err == nil || !strings.Contains(err.Error(), "alias the same physical file") {
		t.Fatalf("expected symlink alias error, got: %v", err)
	}
}

func TestWritePlanDoesNotEscapeHTML(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "cfg.json")
	if err := os.WriteFile(cfgPath, []byte(`{"msg":"a -> b & c"}`+"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	tx, err := NewTx([]*SchemaSpec{{Name: "Cfg", File: cfgPath, Validate: func(*JsonNode) error { return nil }}}, true, false)
	if err != nil {
		t.Fatal(err)
	}
	tx.StageSet("main", "Cfg", "msg", EncodeJSONString("b -> c < d"), "test.ire:1")
	var buf bytes.Buffer
	tx.SetDryRunWriter(&buf)
	if err := tx.Commit(); err != nil {
		t.Fatal(err)
	}
	got := buf.String()
	if strings.Contains(got, `\u003e`) || strings.Contains(got, `\u003c`) || strings.Contains(got, `\u0026`) {
		t.Fatalf("expected unescaped HTML chars in plan JSON, got:\n%s", got)
	}
	if !strings.Contains(got, `a -> b & c`) || !strings.Contains(got, `b -> c < d`) {
		t.Fatalf("expected literal arrows and symbols in plan JSON, got:\n%s", got)
	}
}

func TestWriteTraceV2OrderedEvents(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "cfg.json")
	if err := os.WriteFile(cfgPath, []byte(`{"a": 1, "b": "x"}`+"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	tx, err := NewTx([]*SchemaSpec{{Name: "Cfg", File: cfgPath}}, false, true)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := tx.ReadNode("reader", "Cfg", "a", "t.ire:1"); err != nil {
		t.Fatal(err)
	}
	tx.StageSet("writer", "Cfg", "b", EncodeJSONString("y"), "t.ire:2")
	if err := tx.Commit(); err != nil {
		t.Fatal(err)
	}
	tracePath := filepath.Join(dir, "trace.json")
	if err := tx.WriteTrace(tracePath); err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile(tracePath)
	if err != nil {
		t.Fatal(err)
	}
	s := string(raw)
	for _, want := range []string{`"version": 2`, `"sequence": 1`, `"flow": "reader"`, `"operation": "read"`, `"sequence": 2`, `"flow": "writer"`, `"operation": "write"`, `"result": "success"`} {
		if !strings.Contains(s, want) {
			t.Fatalf("missing %s in trace v2 JSON:\n%s", want, s)
		}
	}
}
