package rt

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func TestDetectFormat(t *testing.T) {
	cases := []struct {
		path string
		want string
	}{
		{".env", "env"},
		{"/srv/app/.env", "env"},
		{".env.production", "env"},
		{`C:\app\.env.local`, "env"},
		{"config/app.env", "env"},
		{"settings.toml", "toml"},
		{`C:\cfg\Cargo.TOML`, "toml"},
		{"config.yaml", "yaml"},
		{"deploy/values.YML", "yaml"},
		{"config.json", "json"},
		{"noext", "json"},
	}
	for _, tc := range cases {
		if got := DetectFormat(tc.path); got != tc.want {
			t.Errorf("DetectFormat(%q) = %q, want %q", tc.path, got, tc.want)
		}
	}
}

func TestEnvLensVerbatimCRLFAndLF(t *testing.T) {
	for _, eol := range []string{"\n", "\r\n"} {
		name := "LF"
		if eol == "\r\n" {
			name = "CRLF"
		}
		t.Run(name, func(t *testing.T) {
			orig := strings.Join([]string{
				"# leading header comment",
				"",
				"APP_NAME=\"demo app\" # keep inline comment",
				"export PORT=8080 # service port",
				"DEBUG=false",
				"SINGLE='keep single'",
				"REMOVE_ME=bye",
				"",
			}, eol)

			doc, err := ParseDocument(".env.local", []byte(orig))
			if err != nil {
				t.Fatalf("ParseDocument: %v", err)
			}
			if doc.Format() != "env" {
				t.Fatalf("Format() = %q, want env", doc.Format())
			}

			gotPort, ok := doc.GetPath("PORT")
			if !ok || string(gotPort.Bytes()) != "8080" {
				t.Fatalf("GetPath(PORT) = (%v, %v), want 8080", gotPort, ok)
			}
			gotName, ok := doc.GetPath("APP_NAME")
			if !ok || gotName.Str != "demo app" {
				t.Fatalf("GetPath(APP_NAME) = (%v, %v), want demo app", gotName, ok)
			}

			if err := doc.SetPath("PORT", []byte("9090")); err != nil {
				t.Fatalf("SetPath(PORT): %v", err)
			}
			if err := doc.SetPath("APP_NAME", []byte(`"prod app"`)); err != nil {
				t.Fatalf("SetPath(APP_NAME): %v", err)
			}
			if err := doc.SetPath("DEBUG", []byte("true")); err != nil {
				t.Fatalf("SetPath(DEBUG): %v", err)
			}
			if err := doc.SetPath("SINGLE", []byte(`"updated"`)); err != nil {
				t.Fatalf("SetPath(SINGLE): %v", err)
			}
			if !doc.DeletePath("REMOVE_ME") {
				t.Fatal("DeletePath(REMOVE_ME) = false, want true")
			}
			if doc.DeletePath("NO_SUCH_KEY") {
				t.Fatal("DeletePath(NO_SUCH_KEY) = true, want false")
			}
			if err := doc.SetPath("NEW_KEY", []byte(`"hello world"`)); err != nil {
				t.Fatalf("SetPath(NEW_KEY): %v", err)
			}

			out := string(doc.Bytes())
			if eol == "\r\n" {
				stripped := strings.ReplaceAll(out, "\r\n", "")
				if strings.Contains(stripped, "\n") || strings.Contains(stripped, "\r") {
					t.Fatalf("mixed line endings in CRLF output: %q", out)
				}
			} else if strings.Contains(out, "\r") {
				t.Fatalf("unexpected CR in LF output: %q", out)
			}
			for _, want := range []string{
				"# leading header comment" + eol + eol,
				`APP_NAME="prod app" # keep inline comment` + eol,
				"export PORT=9090 # service port" + eol,
				"DEBUG=true" + eol,
				"SINGLE='updated'" + eol,
				`NEW_KEY="hello world"`,
			} {
				if !strings.Contains(out, want) {
					t.Errorf("output missing %q;\ngot:\n%q", want, out)
				}
			}
			if strings.Contains(out, "REMOVE_ME") {
				t.Errorf("REMOVE_ME still present in %q", out)
			}
		})
	}
}

func TestTomlLensVerbatimCRLFAndLF(t *testing.T) {
	for _, eol := range []string{"\n", "\r\n"} {
		name := "LF"
		if eol == "\r\n" {
			name = "CRLF"
		}
		t.Run(name, func(t *testing.T) {
			orig := strings.Join([]string{
				"# top banner",
				`title = "old" # app title`,
				"",
				"[server]",
				"host = '127.0.0.1' # loopback",
				"port = 8080 # http",
				"legacy = true",
				"",
				"[db.primary]",
				"pool.max = 10",
				"",
			}, eol)

			doc, err := ParseDocument("config.toml", []byte(orig))
			if err != nil {
				t.Fatalf("ParseDocument: %v", err)
			}
			if doc.Format() != "toml" {
				t.Fatalf("Format() = %q, want toml", doc.Format())
			}
			if n, ok := doc.GetPath("db.primary.pool.max"); !ok || string(n.Bytes()) != "10" {
				t.Fatalf("GetPath(db.primary.pool.max) = (%v, %v), want 10", n, ok)
			}

			if err := doc.SetPath("title", []byte(`"new"`)); err != nil {
				t.Fatalf("SetPath(title): %v", err)
			}
			if err := doc.SetPath("server.host", []byte(`"0.0.0.0"`)); err != nil {
				t.Fatalf("SetPath(server.host): %v", err)
			}
			if err := doc.SetPath("server.port", []byte("8443")); err != nil {
				t.Fatalf("SetPath(server.port): %v", err)
			}
			if err := doc.SetPath("server.tls", []byte("true")); err != nil {
				t.Fatalf("SetPath(server.tls): %v", err)
			}
			if err := doc.SetPath("db.primary.pool.max", []byte("32")); err != nil {
				t.Fatalf("SetPath(db.primary.pool.max): %v", err)
			}
			if !doc.DeletePath("server.legacy") {
				t.Fatal("DeletePath(server.legacy) = false, want true")
			}
			if err := doc.SetPath("metrics.enabled", []byte("false")); err != nil {
				t.Fatalf("SetPath(metrics.enabled): %v", err)
			}

			out := string(doc.Bytes())
			if eol == "\r\n" && strings.Contains(strings.ReplaceAll(out, "\r\n", ""), "\n") {
				t.Fatalf("mixed line endings in CRLF TOML output: %q", out)
			}
			for _, want := range []string{
				"# top banner" + eol,
				`title = "new" # app title` + eol,
				"host = '0.0.0.0' # loopback" + eol,
				"port = 8443 # http" + eol,
				"tls = true" + eol,
				"pool.max = 32" + eol,
				"[metrics]" + eol + "enabled = false",
			} {
				if !strings.Contains(out, want) {
					t.Errorf("TOML output missing %q;\ngot:\n%q", want, out)
				}
			}
			if strings.Contains(out, "legacy") {
				t.Errorf("deleted key legacy still present in %q", out)
			}
		})
	}
}

func TestYamlLensVerbatimCRLFAndLF(t *testing.T) {
	for _, eol := range []string{"\n", "\r\n"} {
		name := "LF"
		if eol == "\r\n" {
			name = "CRLF"
		}
		t.Run(name, func(t *testing.T) {
			orig := strings.Join([]string{
				"# yaml header",
				"theme: light # ui theme",
				"",
				"server:",
				"  # server comment",
				"  host: \"localhost\" # bind addr",
				"  port: 3000",
				"  obsolete: null",
				"",
			}, eol)

			doc, err := ParseDocument("settings.yaml", []byte(orig))
			if err != nil {
				t.Fatalf("ParseDocument: %v", err)
			}
			if doc.Format() != "yaml" {
				t.Fatalf("Format() = %q, want yaml", doc.Format())
			}
			if n, ok := doc.GetPath("server.port"); !ok || string(n.Bytes()) != "3000" {
				t.Fatalf("GetPath(server.port) = (%v, %v), want 3000", n, ok)
			}

			if err := doc.SetPath("theme", []byte(`"dark"`)); err != nil {
				t.Fatalf("SetPath(theme): %v", err)
			}
			if err := doc.SetPath("server.host", []byte(`"0.0.0.0"`)); err != nil {
				t.Fatalf("SetPath(server.host): %v", err)
			}
			if err := doc.SetPath("server.port", []byte("9000")); err != nil {
				t.Fatalf("SetPath(server.port): %v", err)
			}
			if err := doc.SetPath("server.workers", []byte("4")); err != nil {
				t.Fatalf("SetPath(server.workers): %v", err)
			}
			if !doc.DeletePath("server.obsolete") {
				t.Fatal("DeletePath(server.obsolete) = false, want true")
			}
			if err := doc.SetPath("feature.flags.beta", []byte("true")); err != nil {
				t.Fatalf("SetPath(feature.flags.beta): %v", err)
			}

			out := string(doc.Bytes())
			if eol == "\r\n" && strings.Contains(strings.ReplaceAll(out, "\r\n", ""), "\n") {
				t.Fatalf("mixed line endings in CRLF YAML output: %q", out)
			}
			for _, want := range []string{
				"# yaml header" + eol,
				"theme: dark # ui theme" + eol,
				"  # server comment" + eol,
				`  host: "0.0.0.0" # bind addr` + eol,
				"  port: 9000" + eol,
				"  workers: 4",
				"beta: true",
			} {
				if !strings.Contains(out, want) {
					t.Errorf("YAML output missing %q;\ngot:\n%q", want, out)
				}
			}
			if strings.Contains(out, "obsolete") {
				t.Errorf("deleted key obsolete still present in %q", out)
			}

			reparsed, err := ParseDocument("settings.yaml", doc.Bytes())
			if err != nil {
				t.Fatalf("reparse YAML: %v", err)
			}
			if n, ok := reparsed.GetPath("feature.flags.beta"); !ok || string(n.Bytes()) != "true" {
				t.Fatalf("reparsed feature.flags.beta = (%v, %v), want true", n, ok)
			}
		})
	}
}

func TestLensRejectsUnsupportedAndInvalidInputs(t *testing.T) {
	badCases := []struct {
		format string
		name   string
		input  []byte
	}{
		{"env", "invalid_utf8", []byte{0xff, 0xfe, '=', '1'}},
		{"env", "duplicate_key", []byte("A=1\nA=2\n")},
		{"env", "unclosed_quote", []byte("A=\"hello\n")},
		{"toml", "invalid_utf8", []byte{'a', '=', '"', 0xff, '"'}},
		{"toml", "duplicate_key", []byte("a = 1\na = 2\n")},
		{"toml", "duplicate_table", []byte("[s]\na = 1\n[s]\nb = 2\n")},
		{"toml", "unclosed_header", []byte("[s\na = 1\n")},
		{"toml", "multiline_string", []byte("s = \"\"\"\nhi\n\"\"\"\n")},
		{"toml", "array", []byte("arr = [1, 2, 3]\n")},
		{"toml", "inline_table", []byte("tbl = { a = 1 }\n")},
		{"yaml", "invalid_utf8", []byte{'a', ':', ' ', 0xff}},
		{"yaml", "duplicate_key", []byte("a: 1\na: 2\n")},
		{"yaml", "tab_indent", []byte("a:\n\tb: 1\n")},
		{"yaml", "anchor", []byte("a: &ref 1\n")},
		{"yaml", "alias", []byte("a: *ref\n")},
		{"yaml", "merge_key", []byte("<<: base\n")},
		{"yaml", "mid_file_doc_marker", []byte("a: 1\n---\nb: 2\n")},
		{"yaml", "block_scalar_pipe", []byte("a: |\n  hello\n")},
		{"yaml", "block_scalar_fold", []byte("a: >\n  hello\n")},
		{"yaml", "sequence", []byte("items:\n  - one\n")},
	}
	for _, tc := range badCases {
		t.Run(tc.format+"/"+tc.name, func(t *testing.T) {
			if _, err := ParseDocumentWithFormat(tc.format, tc.input); err == nil {
				t.Fatalf("expected error for %s/%s (%q), got nil", tc.format, tc.name, string(tc.input))
			}
		})
	}
}

func TestTxNonJSONLensRYOWCommitAndWitnessDryRun(t *testing.T) {
	dir := t.TempDir()
	tomlPath := filepath.Join(dir, "app.toml")
	orig := "# keep me\r\n[ui]\r\ntheme = \"light\" # inline\r\n"
	if err := os.WriteFile(tomlPath, []byte(orig), 0o600); err != nil {
		t.Fatal(err)
	}
	spec := &SchemaSpec{
		Name: "Config",
		File: tomlPath,
		Validate: func(root *JsonNode) error {
			n, ok := root.GetPath("ui.theme")
			if !ok || n.Kind != JSONString {
				return errors.New("ui.theme must be string")
			}
			return nil
		},
	}

	// Dry-run with witness serialization.
	dryTx, err := NewTx([]*SchemaSpec{spec}, true, false)
	if err != nil {
		t.Fatal(err)
	}
	var buf bytes.Buffer
	dryTx.SetDryRunWriter(&buf)
	dryTx.RecordWitness(PlanWitness{
		ID:     "w1",
		Tag:    "ThemeChecked",
		Flow:   "switch_theme",
		Reads:  map[string]string{"Config.ui.theme": `"light"`},
		Proves: `Config.ui.theme == "light"`,
	})
	dryTx.StageSet("switch_theme", "Config", "ui.theme", []byte(`"dark"`), "app.ire:5")
	if got, err := dryTx.ReadNode("switch_theme", "Config", "ui.theme", "app.ire:6"); err != nil || got.Str != "dark" {
		t.Fatalf("RYOW ReadNode = (%v, %v), want dark", got, err)
	}
	if err := dryTx.Commit(); err != nil {
		t.Fatalf("dry-run Commit: %v", err)
	}
	var plan PlanDoc
	if err := json.Unmarshal(buf.Bytes(), &plan); err != nil {
		t.Fatalf("unmarshal dry-run plan: %v\n%s", err, buf.String())
	}
	if len(plan.Witnesses) != 1 || plan.Witnesses[0].ID != "w1" || plan.Witnesses[0].Proves != `Config.ui.theme == "light"` {
		t.Fatalf("unexpected serialized witnesses: %+v", plan.Witnesses)
	}

	// Live commit preserves comment and CRLF.
	tx, err := NewTx([]*SchemaSpec{spec}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	tx.StageSet("switch_theme", "Config", "ui.theme", []byte(`"dark"`), "app.ire:5")
	if err := tx.Commit(); err != nil {
		t.Fatalf("live Commit: %v", err)
	}
	after, err := os.ReadFile(tomlPath)
	if err != nil {
		t.Fatal(err)
	}
	want := "# keep me\r\n[ui]\r\ntheme = \"dark\" # inline\r\n"
	if string(after) != want {
		t.Fatalf("after commit = %q, want %q", string(after), want)
	}
}

func TestFileLockSetContentionStaleAndReadOnly(t *testing.T) {
	dir := t.TempDir()
	a := filepath.Join(dir, "a.json")
	b := filepath.Join(dir, "b.json")
	if err := os.WriteFile(a, []byte("{}"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(b, []byte("{}"), 0o600); err != nil {
		t.Fatal(err)
	}

	// Deduplication and reverse order acquisition succeed without deadlock.
	ls, err := AcquireFileLocks([]string{b, a, b, a}, time.Second)
	if err != nil {
		t.Fatalf("AcquireFileLocks: %v", err)
	}
	// Contention fails within timeout.
	if _, err := AcquireFileLocks([]string{a}, 80*time.Millisecond); err == nil {
		ls.Release()
		t.Fatal("expected contention timeout error, got nil")
	}
	ls.Release()

	// Re-acquire succeeds after release.
	ls2, err := AcquireFileLocks([]string{a, b}, time.Second)
	if err != nil {
		t.Fatalf("re-acquire after Release: %v", err)
	}
	ls2.Release()

	// Stale lock reclamation.
	origTTL := staleLockTTL
	staleLockTTL = 25 * time.Millisecond
	t.Cleanup(func() { staleLockTTL = origTTL })

	canonA, err := canonicalPath(a)
	if err != nil {
		t.Fatal(err)
	}
	lockPath := filepath.Join(filepath.Dir(canonA), lockFilename(canonMapKey(canonA)))
	oldTS := time.Now().UTC().Add(-time.Hour).Format(time.RFC3339Nano)
	if err := os.WriteFile(lockPath, []byte("pid=999999\ntimestamp="+oldTS+"\ntoken=deadbeef\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	ls3, err := AcquireFileLocks([]string{a}, time.Second)
	if err != nil {
		t.Fatalf("expected stale lock reclaim, got: %v", err)
	}
	ls3.Release()

	// Read-only directory returns error for strict AcquireFileLocks (non-root Unix).
	if runtime.GOOS != "windows" && os.Geteuid() != 0 {
		roDir := filepath.Join(dir, "ro")
		if err := os.Mkdir(roDir, 0o700); err != nil {
			t.Fatal(err)
		}
		roFile := filepath.Join(roDir, "cfg.json")
		if err := os.WriteFile(roFile, []byte("{}"), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(roDir, 0o555); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = os.Chmod(roDir, 0o700) })

		if _, err := AcquireFileLocks([]string{roFile}, 100*time.Millisecond); err == nil {
			t.Fatal("expected error acquiring write lock in read-only directory")
		}
		roLocks, err := AcquireFileLocksReadOnly([]string{roFile}, 100*time.Millisecond)
		if err != nil {
			t.Fatalf("AcquireFileLocksReadOnly should skip read-only dir: %v", err)
		}
		roLocks.Release()
	}
}

func TestTxCommitResetsScopeAndRollsBackOnSecondWriteFailure(t *testing.T) {
	dir := t.TempDir()
	fa := filepath.Join(dir, "a.json")
	fb := filepath.Join(dir, "b.json")
	origA := `{"v":1}` + "\n"
	origB := `{"v":2}` + "\n"
	if err := os.WriteFile(fa, []byte(origA), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(fb, []byte(origB), 0o600); err != nil {
		t.Fatal(err)
	}
	sa := &SchemaSpec{Name: "A", File: fa}
	sb := &SchemaSpec{Name: "B", File: fb}

	// Inject failure on writing b.json and verify a.json is restored to origA.
	origHook := txWriteAtomicInRootFn
	txWriteAtomicInRootFn = func(root *os.Root, d, baseName, display string, data []byte, perm os.FileMode) error {
		if baseName == "b.json" {
			return errors.New("injected write failure")
		}
		return origHook(root, d, baseName, display, data, perm)
	}
	txFail, err := NewTx([]*SchemaSpec{sa, sb}, false, false)
	if err != nil {
		txWriteAtomicInRootFn = origHook
		t.Fatal(err)
	}
	txFail.StageSet("f", "A", "v", []byte("10"), "t:1")
	txFail.StageSet("f", "B", "v", []byte("20"), "t:2")
	err = txFail.Commit()
	txWriteAtomicInRootFn = origHook
	if err == nil || !strings.Contains(err.Error(), "injected write failure") {
		t.Fatalf("expected injected write failure, got %v", err)
	}
	gotA, _ := os.ReadFile(fa)
	gotB, _ := os.ReadFile(fb)
	if string(gotA) != origA || string(gotB) != origB {
		t.Fatalf("rollback failed: a=%q b=%q", string(gotA), string(gotB))
	}

	// Successful Commit advances discardGen/writeSeq and invalidates prior TagScope.
	tx, err := NewTx([]*SchemaSpec{sa}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	if tx.CheckTagScope("d=0|") {
		t.Fatal("CheckTagScope must reject trailing empty capability string 'd=0|'")
	}
	scope := tx.TagScope("A.v")
	if !tx.CheckTagScope(scope) {
		t.Fatalf("fresh TagScope %q should be valid", scope)
	}
	prevGen, prevSeq := tx.discardGen, tx.writeSeq
	tx.StageSet("f", "A", "v", []byte("42"), "t:3")
	if err := tx.Commit(); err != nil {
		t.Fatalf("Commit: %v", err)
	}
	if tx.discardGen <= prevGen || tx.writeSeq <= prevSeq || tx.mutSeqs != nil {
		t.Fatalf("post-Commit state not reset: discardGen=%d writeSeq=%d mutSeqs=%v", tx.discardGen, tx.writeSeq, tx.mutSeqs)
	}
	if tx.CheckTagScope(scope) {
		t.Fatalf("TagScope %q should be invalidated after Commit", scope)
	}
}

func TestTxRejectsSymlinkEscapeHardLinkAndSchemaMismatch(t *testing.T) {
	dir := t.TempDir()
	realFile := filepath.Join(dir, "real.json")
	if err := os.WriteFile(realFile, []byte(`{"x":1}`), 0o600); err != nil {
		t.Fatal(err)
	}

	// Relative ".." escape rejected.
	sub := filepath.Join(dir, "sub")
	if err := os.Mkdir(sub, 0o700); err != nil {
		t.Fatal(err)
	}
	origWD, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Chdir(sub); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.Chdir(origWD) })

	txEsc, err := NewTx([]*SchemaSpec{{Name: "Esc", File: filepath.Join("..", "real.json")}}, false, false)
	if err == nil {
		if _, rerr := txEsc.ReadNode("f", "Esc", "x", "t:1"); rerr == nil {
			t.Fatal("expected error for relative '..' schema path escape")
		}
	}

	// Leaf symlink rejected on single schema.
	linkFile := filepath.Join(dir, "link.json")
	if err := os.Symlink(realFile, linkFile); err == nil {
		txSym, err := NewTx([]*SchemaSpec{{Name: "Sym", File: linkFile}}, false, false)
		if err == nil {
			if _, rerr := txSym.ReadNode("f", "Sym", "x", "t:1"); rerr == nil {
				t.Fatal("expected error reading through leaf symlink schema path")
			}
		}
	}

	// Hard-link alias rejected in NewTx via os.SameFile.
	hardFile := filepath.Join(dir, "hard.json")
	if err := os.Link(realFile, hardFile); err == nil {
		if _, err := NewTx([]*SchemaSpec{
			{Name: "One", File: realFile},
			{Name: "Two", File: hardFile},
		}, false, false); err == nil {
			t.Fatal("expected NewTx to reject hard-link aliased schema files")
		}
	}

	// schemaName mismatch guard in snapshot().
	txMis, err := NewTx([]*SchemaSpec{{Name: "One", File: realFile}}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := txMis.snapshot(&SchemaSpec{Name: "One", File: realFile}); err != nil {
		t.Fatalf("initial snapshot: %v", err)
	}
	if _, err := txMis.snapshot(&SchemaSpec{Name: "Impostor", File: realFile}); err == nil {
		t.Fatal("expected snapshot to reject schemaName mismatch on cached fileSnap")
	}
}

type nilTagKeyStruct struct{}

func (n *nilTagKeyStruct) TagKey() string {
	// Deliberately dereference nil receiver to ensure safeCallTagKey guards it.
	if n == nil {
		var p *int
		return string(rune(*p))
	}
	return "ok"
}

func TestDeepCloneTagKeyAndJSONRawHardening(t *testing.T) {
	// DeepCloner interface implementations.
	raw := []byte("abc")
	l := NewList(raw)
	raw[0] = 'Z'
	if string(l.Items[0]) != "abc" {
		t.Fatalf("NewList did not deep-clone element bytes: %q", string(l.Items[0]))
	}
	clonedList := any(l).(DeepCloner).CloneAny().(List[[]byte])
	clonedList.Items[0][1] = 'Y'
	if string(l.Items[0]) != "abc" {
		t.Fatalf("List.CloneAny aliased inner byte slice: %q", string(l.Items[0]))
	}

	srcMap := map[string][]byte{"k": []byte("hi")}
	m := NewMap(srcMap)
	srcMap["k"][0] = 'X'
	if string(m.Entries["k"]) != "hi" {
		t.Fatalf("NewMap did not deep-clone value bytes: %q", string(m.Entries["k"]))
	}
	clonedMap := any(m).(DeepCloner).CloneAny().(Map[[]byte])
	clonedMap.Entries["k"][1] = 'Q'
	if string(m.Entries["k"]) != "hi" {
		t.Fatalf("Map.CloneAny aliased inner byte slice: %q", string(m.Entries["k"]))
	}

	jv := JsonVal{Raw: []byte(`{"a":1}`)}
	clonedJV := any(jv).(DeepCloner).CloneAny().(JsonVal)
	clonedJV.Raw[0] = '['
	if string(jv.Raw) != `{"a":1}` {
		t.Fatalf("JsonVal.CloneAny aliased Raw slice: %q", string(jv.Raw))
	}

	root, err := ParseStrictJSON([]byte(`{"b":2,"a":1}`))
	if err != nil {
		t.Fatal(err)
	}
	view1 := JsonView{root: root}
	clonedView := any(view1).(DeepCloner).CloneAny().(JsonView)
	if view1.TagKey() != clonedView.TagKey() {
		t.Fatalf("JsonView.TagKey mismatch after clone: %q vs %q", view1.TagKey(), clonedView.TagKey())
	}

	// SetProgramArgs copies input slice.
	argv := []string{"one", "two"}
	SetProgramArgs(argv)
	argv[0] = "mutated"
	if got := EnvArg(0); !got.Some || got.Val != "one" {
		t.Fatalf("SetProgramArgs aliased caller slice: %+v", got)
	}

	// Newly supported nested container types in deepCloneElem via CopySlice / CopyMap.
	nestedSliceMap := []map[string]string{{"k": "v"}}
	c1 := CopySlice(nestedSliceMap)
	c1[0]["k"] = "changed"
	if nestedSliceMap[0]["k"] != "v" {
		t.Fatal("CopySlice aliased []map[string]string")
	}
	nestedMapMap := map[string]map[string]string{"outer": {"in": "v"}}
	c2 := CopyMap(nestedMapMap)
	c2["outer"]["in"] = "changed"
	if nestedMapMap["outer"]["in"] != "v" {
		t.Fatal("CopyMap aliased map[string]map[string]string")
	}
	nestedMapBytes := map[string][][]byte{"b": {[]byte("xy")}}
	c3 := CopyMap(nestedMapBytes)
	c3["b"][0][0] = '!'
	if string(nestedMapBytes["b"][0]) != "xy" {
		t.Fatal("CopyMap aliased map[string][][]byte")
	}
	nestedJV := [][]JsonVal{{JsonStr("ok")}}
	c4 := CopySlice(nestedJV)
	c4[0][0].Raw[0] = 'X'
	if string(nestedJV[0][0].Raw) != `"ok"` {
		t.Fatal("CopySlice aliased [][]JsonVal")
	}

	// TagKey value equality across distinct allocations and key ordering.
	l1 := NewList([]byte("x"), []byte("y"))
	l2 := NewList([]byte("x"), []byte("y"))
	if l1.TagKey() != l2.TagKey() || strings.Contains(l1.TagKey(), "0x") {
		t.Fatalf("List.TagKey unstable or leaked address: %q vs %q", l1.TagKey(), l2.TagKey())
	}
	m1 := NewMap(map[string]int{"a": 1, "b": 2})
	m2 := NewMap(map[string]int{"b": 2, "a": 1})
	if m1.TagKey() != m2.TagKey() {
		t.Fatalf("Map.TagKey mismatch: %q vs %q", m1.TagKey(), m2.TagKey())
	}
	root2, _ := ParseStrictJSON([]byte(`{ "a" : 1 , "b" : 2 }`))
	view2 := JsonView{root: root2}
	if view1.TagKey() != view2.TagKey() {
		t.Fatalf("JsonView.TagKey not canonical: %q vs %q", view1.TagKey(), view2.TagKey())
	}
	if CanonicalTagKey([][]byte{[]byte("a")}) != CanonicalTagKey([][]byte{[]byte("a")}) {
		t.Fatal("CanonicalTagKey mismatch for [][]byte")
	}
	if CanonicalTagKey(map[string]int{"k": 7}) != CanonicalTagKey(map[string]int{"k": 7}) {
		t.Fatal("CanonicalTagKey mismatch for map[string]int")
	}
	if CanonicalTagKey(map[string][]byte{"k": []byte("v")}) != CanonicalTagKey(map[string][]byte{"k": []byte("v")}) {
		t.Fatal("CanonicalTagKey mismatch for map[string][]byte")
	}
	var typedNil *nilTagKeyStruct
	withPreGrownStack(func() {
		_ = CanonicalTagKey(typedNil) // must not panic
	})

	// JsonNode.SetPath failure leaves ancestor clean & unchanged.
	doc, err := ParseStrictJSON([]byte(`{"a":{"leaf":1}}`))
	if err != nil {
		t.Fatal(err)
	}
	before := string(doc.Bytes())
	if err := doc.SetPath("a.leaf.deeper", JsonInt(2).toNodeForTest()); err == nil {
		t.Fatal("expected SetPath into scalar leaf to fail")
	}
	if doc.Dirty || doc.Fields[0].Node.Dirty {
		t.Fatalf("failed SetPath left Dirty flag set: root=%v child=%v", doc.Dirty, doc.Fields[0].Node.Dirty)
	}
	if string(doc.Bytes()) != before {
		t.Fatalf("failed SetPath mutated document: got %q, want %q", string(doc.Bytes()), before)
	}
	if err := doc.SetPath("newbranch.leaf", nil); err == nil {
		t.Fatal("expected SetPath with nil val to fail")
	}
	if doc.Dirty || len(doc.Fields) != 1 {
		t.Fatalf("failed nil SetPath mutated document: dirty=%v fields=%d", doc.Dirty, len(doc.Fields))
	}

	// JsonNode.Bytes() returns a defensive copy.
	copied := doc.Bytes()
	copied[0] = '['
	if string(doc.Bytes()) != before {
		t.Fatalf("mutating Bytes() return mutated JsonNode.Raw: %q", string(doc.Bytes()))
	}
}

func (j JsonVal) toNodeForTest() *JsonNode {
	n, err := ParseStrictJSON(j.Raw)
	if err != nil {
		panic(err)
	}
	return n
}

func TestEvalSimpleProves(t *testing.T) {
	env := map[string][]byte{
		"Config.port":    []byte("8080"),
		"Config.zero":    []byte("0"),
		"Config.theme":   []byte(`"dark"`),
		"Config.enabled": []byte("true"),
		"Config.big":     []byte("9007199254740993"),
		"Config.bigf":    []byte("9007199254740992.0"),
		"Config.max":     []byte("9223372036854775807"),
		"Config.min":     []byte("-9223372036854775808"),
	}

	passCases := []string{
		`Config.port == 8080`,
		`Config.port > 1024 && Config.port < 65535`,
		`false || true && !false`,
		`Config.zero != 0 && 10 / Config.zero > 2 || true`,
		`Config.theme == "dark" && Config.theme != "light"`,
		`Config.enabled == true`,
		`Config.big > Config.bigf`,
		`(Config.port - 80) / 800 == 10`,
		`Config.min == -9223372036854775808`,
		`-(1 + 2) * 4 == -12`,
	}
	for _, expr := range passCases {
		pass, sup, err := EvalSimpleProves(expr, env)
		if err != nil || !sup || !pass {
			t.Errorf("EvalSimpleProves(%q) = (pass=%v, sup=%v, err=%v), want (true, true, nil)", expr, pass, sup, err)
		}
	}

	falseCases := []string{
		`Config.port == 9090`,
		`Config.zero != 0 && 10 / Config.zero > 2`,
		`Config.big == Config.bigf`,
	}
	for _, expr := range falseCases {
		pass, sup, err := EvalSimpleProves(expr, env)
		if err != nil || !sup || pass {
			t.Errorf("EvalSimpleProves(%q) = (pass=%v, sup=%v, err=%v), want (false, true, nil)", expr, pass, sup, err)
		}
	}

	unsupportedCases := []string{
		`len(Config.theme) > 0`,
		`forall x => x > 0`,
		`Config.theme matches "^d"`,
	}
	for _, expr := range unsupportedCases {
		pass, sup, err := EvalSimpleProves(expr, env)
		if err != nil || sup || pass {
			t.Errorf("EvalSimpleProves(%q) = (pass=%v, sup=%v, err=%v), want (false, false, nil)", expr, pass, sup, err)
		}
	}

	errCases := []string{
		`Config.max + 1 > 0`,
		`Config.min - 1 < 0`,
		`-Config.min > 0`,
		`10 / Config.zero == 1`,
		`Config.port ==`,
		`Config.missing == 1`,
		`Config.port`,
	}
	for _, expr := range errCases {
		pass, sup, err := EvalSimpleProves(expr, env)
		if err == nil || !sup || pass {
			t.Errorf("EvalSimpleProves(%q) = (pass=%v, sup=%v, err=%v), want (false, true, non-nil err)", expr, pass, sup, err)
		}
	}
}

func TestIssue4EnvTomlRejectNullExplicitly(t *testing.T) {
	envDoc, err := ParseDocumentWithFormat("env", []byte("PORT=8080\n"))
	if err != nil {
		t.Fatal(err)
	}
	if err := envDoc.SetPath("PORT", []byte("null")); err == nil || !strings.Contains(err.Error(), "delete the key instead") {
		t.Fatalf("expected explicit null error for env SetPath, got: %v", err)
	}

	tomlDoc, err := ParseDocumentWithFormat("toml", []byte("port = 8080\n"))
	if err != nil {
		t.Fatal(err)
	}
	if err := tomlDoc.SetPath("port", []byte("null")); err == nil || !strings.Contains(err.Error(), "delete the key instead") {
		t.Fatalf("expected explicit null error for toml SetPath, got: %v", err)
	}
}

type failingDeleteDoc struct {
	inner VerbatimDoc
}

func (f *failingDeleteDoc) Format() string                      { return f.inner.Format() }
func (f *failingDeleteDoc) GetPath(dotPath string) (*JsonNode, bool) { return f.inner.GetPath(dotPath) }
func (f *failingDeleteDoc) SetPath(dotPath string, rawJSON []byte) error {
	return f.inner.SetPath(dotPath, rawJSON)
}
func (f *failingDeleteDoc) DeletePath(dotPath string) bool { return false }
func (f *failingDeleteDoc) Bytes() []byte                  { return f.inner.Bytes() }

func TestIssue4YamlNullEmptyParentTomlImplicitAndEnvDotKeys(t *testing.T) {
	// 1. YAML key: (null scalar) vs empty mapping, SetPath, and DeletePath empty-parent cleanup.
	yamlSrc := "# hdr\nempty_null:\ncommented_null: # keep\nnested:\n  only_leaf: 1\nkeep_group:\n  a: 1\n  b: 2\n"
	ydoc, err := ParseDocumentWithFormat("yaml", []byte(yamlSrc))
	if err != nil {
		t.Fatalf("parse yaml: %v", err)
	}
	if n, ok := ydoc.GetPath("empty_null"); !ok || n.Kind != JSONNull {
		t.Fatalf("empty_null = (%v, %v), want null", n, ok)
	}
	if n, ok := ydoc.GetPath("commented_null"); !ok || n.Kind != JSONNull {
		t.Fatalf("commented_null = (%v, %v), want null", n, ok)
	}
	if err := ydoc.SetPath("empty_null", []byte(`"filled"`)); err != nil {
		t.Fatalf("SetPath empty_null: %v", err)
	}
	if err := ydoc.SetPath("commented_null", []byte("42")); err != nil {
		t.Fatalf("SetPath commented_null: %v", err)
	}
	if !ydoc.DeletePath("nested.only_leaf") {
		t.Fatal("DeletePath nested.only_leaf = false, want true")
	}
	if !ydoc.DeletePath("keep_group.a") {
		t.Fatal("DeletePath keep_group.a = false, want true")
	}
	yOut := string(ydoc.Bytes())
	if strings.Contains(yOut, "nested:") {
		t.Fatalf("empty parent nested: was left behind:\n%s", yOut)
	}
	if !strings.Contains(yOut, "empty_null: filled\n") {
		t.Fatalf("expected empty_null: filled in:\n%s", yOut)
	}
	if !strings.Contains(yOut, "commented_null: 42 # keep\n") {
		t.Fatalf("expected commented_null: 42 # keep in:\n%s", yOut)
	}
	if !strings.Contains(yOut, "keep_group:\n  b: 2\n") {
		t.Fatalf("sibling keep_group.b damaged:\n%s", yOut)
	}

	// Multi-level empty parent cleanup.
	deepYaml, err := ParseDocumentWithFormat("yaml", []byte("a:\n  b:\n    c: 1\nstay: true\n"))
	if err != nil {
		t.Fatal(err)
	}
	if !deepYaml.DeletePath("a.b.c") {
		t.Fatal("DeletePath a.b.c = false")
	}
	if string(deepYaml.Bytes()) != "stay: true\n" {
		t.Fatalf("multi-level empty parent cleanup = %q, want %q", string(deepYaml.Bytes()), "stay: true\n")
	}

	// 2. TOML implicit super-table insertion in all orderings.
	tomlCases := []struct {
		name string
		src  string
		key  string
		val  string
	}{
		{"sub_then_super", "[a.b.c]\nx = 1\n[a]\ny = 2\n", "a.b.d", "3"},
		{"super_then_sub", "[a]\ny = 2\n[a.b.c]\nx = 1\n", "a.b.d", "3"},
		{"sub_only", "[a.b.c]\nx = 1\n", "a.b.d", "3"},
		{"sub_then_super_deeper", "[a.b.c]\nx = 1\n[a]\ny = 2\n", "a.b.d.e", "3"},
	}
	for _, tc := range tomlCases {
		t.Run("toml_"+tc.name, func(t *testing.T) {
			td, err := ParseDocumentWithFormat("toml", []byte(tc.src))
			if err != nil {
				t.Fatalf("parse: %v", err)
			}
			if err := td.SetPath(tc.key, []byte(tc.val)); err != nil {
				t.Fatalf("SetPath(%s): %v", tc.key, err)
			}
			reparsed, err := ParseDocumentWithFormat("toml", td.Bytes())
			if err != nil {
				t.Fatalf("reparse: %v\n%s", err, string(td.Bytes()))
			}
			if n, ok := reparsed.GetPath(tc.key); !ok || string(n.Bytes()) != tc.val {
				t.Fatalf("GetPath(%s) = (%v, %v), want %s", tc.key, n, ok, tc.val)
			}
		})
	}

	// 3. .env invalid dotted keys & prefix collisions.
	for _, badEnv := range []string{
		".=1\n",
		"..=1\n",
		".FOO=1\n",
		"FOO.=1\n",
		"FOO..BAR=1\n",
		"A=1\nA.B=2\n",
		"A.B=2\nA=1\n",
	} {
		if _, err := ParseDocumentWithFormat("env", []byte(badEnv)); err == nil {
			t.Errorf("env accepted invalid input %q", badEnv)
		}
	}
	ed, err := ParseDocumentWithFormat("env", []byte("APP.PORT=8080\n"))
	if err != nil {
		t.Fatalf("valid dotted env key failed: %v", err)
	}
	for _, badKey := range []string{".", "..", ".FOO", "FOO.", "FOO..BAR", "APP", "APP.PORT.EXTRA"} {
		if err := ed.SetPath(badKey, []byte("1")); err == nil {
			t.Errorf("env SetPath accepted invalid/colliding key %q", badKey)
		}
	}

	// 4. Tx fails closed when DeletePath returns false on an existing key.
	dir := t.TempDir()
	envPath := filepath.Join(dir, ".env")
	if err := os.WriteFile(envPath, []byte("K=1\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	tx, err := NewTx([]*SchemaSpec{{Name: "Cfg", File: envPath}}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	snap, err := tx.snapshot(tx.schemas["Cfg"])
	if err != nil {
		t.Fatal(err)
	}
	snap.cachedOverlayDoc = &failingDeleteDoc{inner: snap.doc}
	snap.cachedOpCount = 0
	tx.StageDelete("f", "Cfg", "K", "t:1")
	if _, err := tx.effectiveDoc(tx.schemas["Cfg"], snap); err == nil {
		t.Fatal("expected effectiveDoc to fail when DeletePath returns false")
	}
}
