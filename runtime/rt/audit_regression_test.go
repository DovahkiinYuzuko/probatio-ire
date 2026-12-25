package rt

import (
	"bytes"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func TestAuditR2EnvQuotingCommentAndNull(t *testing.T) {
	// Empty .env value followed by inline comment gets separating space for unquoted replacement.
	doc, err := ParseDocumentWithFormat("env", []byte("PORT= #default\n"))
	if err != nil {
		t.Fatalf("ParseDocumentWithFormat: %v", err)
	}
	if err := doc.SetPath("PORT", []byte("8080")); err != nil {
		t.Fatalf("SetPath PORT: %v", err)
	}
	if got, want := string(doc.Bytes()), "PORT= 8080 #default\n"; got != want {
		t.Fatalf("got %q, want %q", got, want)
	}

	docNoSpace, err := ParseDocumentWithFormat("env", []byte("PORT=#default\n"))
	if err != nil {
		t.Fatalf("ParseDocumentWithFormat no-space: %v", err)
	}
	if err := docNoSpace.SetPath("PORT", []byte("8080")); err != nil {
		t.Fatalf("SetPath PORT no-space: %v", err)
	}
	if got, want := string(docNoSpace.Bytes()), "PORT=8080 #default\n"; got != want {
		t.Fatalf("got %q, want %q", got, want)
	}
	if n, ok := docNoSpace.GetPath("PORT"); !ok || string(n.Bytes()) != "8080" {
		t.Fatalf("reparsed PORT = (%v, %v), want 8080", n, ok)
	}

	// needsEnvDoubleQuote coverage.
	mustQuote := []string{
		"a\x00b", "a\x07b", "a\x1fb", "a\x7fb",
		"$HOME", "a`id`", "a'b", `a"b`, `a\b`, "a#b",
		"a b", "a\tb", "a\u00a0b",
		"a;b", "a&b", "a|b", "a<b", "a>b", "a(b", "a)b",
	}
	for _, s := range mustQuote {
		if !needsEnvDoubleQuote(s) {
			t.Errorf("needsEnvDoubleQuote(%q) = false, want true", s)
		}
	}

	// Single-quoted value falls back to double-quoted on control bytes < 0x20 or 0x7f,
	// encoding control bytes and 0x7f as \uXXXX.
	sdoc, err := ParseDocumentWithFormat("env", []byte("SECRET='plain'\n"))
	if err != nil {
		t.Fatalf("parse single-quoted env: %v", err)
	}
	if err := sdoc.SetPath("SECRET", []byte(`"a\u0000b\u001bc\u007fd"`)); err != nil {
		t.Fatalf("SetPath control bytes: %v", err)
	}
	out := string(sdoc.Bytes())
	wantOut := "SECRET=\"a\\u0000b\\u001bc\\u007fd\"\n"
	if out != wantOut {
		t.Fatalf("single->double fallback output = %q, want %q", out, wantOut)
	}
	if n, ok := sdoc.GetPath("SECRET"); !ok || n.Str != "a\x00b\x1bc\x7fd" {
		t.Fatalf("round-trip SECRET = (%q, %v)", n.Str, ok)
	}

	// Tab (0x09 < 0x20) also falls back from single-quoted to double-quoted.
	tdoc, err := ParseDocumentWithFormat("env", []byte("TAB='plain'\n"))
	if err != nil {
		t.Fatal(err)
	}
	if err := tdoc.SetPath("TAB", []byte(`"a\tb"`)); err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(string(tdoc.Bytes()), `TAB="`) {
		t.Fatalf("expected double-quoted fallback for tab, got %q", string(tdoc.Bytes()))
	}

	// Raw NUL rejected on .env parse.
	for _, raw := range [][]byte{
		[]byte("A=foo\x00bar\n"),
		[]byte("A='foo\x00bar'\n"),
		[]byte("A=\"foo\x00bar\"\n"),
		[]byte("# comment \x00\nA=1\n"),
	} {
		if _, err := ParseDocumentWithFormat("env", raw); err == nil {
			t.Errorf("expected raw NUL rejection for %q", raw)
		}
	}
}

func TestAuditR2LiteralDotAndYamlCollisions(t *testing.T) {
	badToml := []string{
		"\"a.b\" = 1\n",
		"'a.b' = 1\n",
		"[\"a.b\"]\nc = 1\n",
		"['a.b']\nc = 1\n",
		"[s]\n\"x.y\" = 1\n",
	}
	for _, src := range badToml {
		if _, err := ParseDocumentWithFormat("toml", []byte(src)); err == nil {
			t.Errorf("expected TOML literal-dot segment rejection for %q", src)
		}
	}

	badYaml := []string{
		"a.b: 1\n",
		"\"a.b\": 1\n",
		"'a.b': 1\n",
		"outer:\n  \"x.y\": 1\n",
		"a: 1\na:\n  b: 2\n",
		"a:\n  b: 2\na: 1\n",
		"a.b: 1\na:\n  c: 2\n",
		"a:\n  b: 1\na.b: 2\n",
	}
	for _, src := range badYaml {
		if _, err := ParseDocumentWithFormat("yaml", []byte(src)); err == nil {
			t.Errorf("expected YAML rejection for %q", src)
		}
	}
}

func TestAuditR3TomlDottedTables(t *testing.T) {
	// Reject [table] redefinition of dotted-key-defined table.
	badCases := []string{
		"a.b.c = 1\n[a]\nd = 2\n",
		"a.b.c = 1\n[a.b]\nd = 2\n",
		"[s]\na.b = 1\n[s.a]\nc = 2\n",
		"[a.b]\nc = 1\n[a]\nb.d = 2\n",
	}
	for _, src := range badCases {
		if _, err := ParseDocumentWithFormat("toml", []byte(src)); err == nil {
			t.Errorf("expected TOML dotted-table redefinition error for:\n%s", src)
		}
	}

	// Explicit super-table after implicit table header remains valid.
	if _, err := ParseDocumentWithFormat("toml", []byte("[a.b]\nc = 1\n[a]\nd = 2\n")); err != nil {
		t.Fatalf("expected implicit super-table definition to succeed: %v", err)
	}
	// Sub-table header beneath dotted-key-defined table remains valid.
	if _, err := ParseDocumentWithFormat("toml", []byte("[fruit]\napple.color = \"red\"\n[fruit.apple.texture]\nsmooth = true\n")); err != nil {
		t.Fatalf("expected sub-table below dotted-key table to succeed: %v", err)
	}

	// Inserting sibling key under root dotted-key table emits dotted key in root scope.
	rootDoc, err := ParseDocumentWithFormat("toml", []byte("a.b.c = 1\n\n[other]\nx = 9\n"))
	if err != nil {
		t.Fatalf("parse root dotted TOML: %v", err)
	}
	if err := rootDoc.SetPath("a.b.d", []byte("2")); err != nil {
		t.Fatalf("SetPath a.b.d: %v", err)
	}
	gotRoot := string(rootDoc.Bytes())
	if strings.Contains(gotRoot, "[a.b]") {
		t.Fatalf("unexpected [a.b] header emitted:\n%s", gotRoot)
	}
	wantRoot := "a.b.c = 1\na.b.d = 2\n\n[other]\nx = 9\n"
	if gotRoot != wantRoot {
		t.Fatalf("root dotted insert = %q, want %q", gotRoot, wantRoot)
	}

	// Inserting sibling key under section-scoped dotted-key table emits dotted key inside that section.
	secDoc, err := ParseDocumentWithFormat("toml", []byte("[s]\na.b = 1\n\n[other]\nx = 9\n"))
	if err != nil {
		t.Fatalf("parse scoped dotted TOML: %v", err)
	}
	if err := secDoc.SetPath("s.a.d", []byte("2")); err != nil {
		t.Fatalf("SetPath s.a.d: %v", err)
	}
	gotSec := string(secDoc.Bytes())
	if strings.Contains(gotSec, "[s.a]") {
		t.Fatalf("unexpected [s.a] header emitted:\n%s", gotSec)
	}
	wantSec := "[s]\na.b = 1\na.d = 2\n\n[other]\nx = 9\n"
	if gotSec != wantSec {
		t.Fatalf("scoped dotted insert = %q, want %q", gotSec, wantSec)
	}
}

func TestAuditR3DoubleSignBOMBareCRYamlMarkersAndEscapes(t *testing.T) {
	// Double-signed bare numbers rejected in TOML and YAML.
	for _, num := range []string{"+-1", "+-0", "+-3.14", "+-1e2", "-+1", "++1", "--1"} {
		if _, err := ParseDocumentWithFormat("toml", []byte("n = "+num+"\n")); err == nil {
			t.Errorf("TOML accepted double-signed number %q", num)
		}
		if _, err := ParseDocumentWithFormat("yaml", []byte("n: "+num+"\n")); err == nil {
			t.Errorf("YAML accepted double-signed number %q", num)
		}
	}
	// Single-signed numbers remain accepted.
	if d, err := ParseDocumentWithFormat("toml", []byte("a = +42\nb = -7\n")); err != nil {
		t.Fatalf("TOML single-signed failed: %v", err)
	} else if n, ok := d.GetPath("a"); !ok || string(n.Bytes()) != "42" {
		t.Fatalf("TOML +42 = (%v, %v)", n, ok)
	}
	if d, err := ParseDocumentWithFormat("yaml", []byte("a: +42\nb: -7\n")); err != nil {
		t.Fatalf("YAML single-signed failed: %v", err)
	} else if n, ok := d.GetPath("a"); !ok || string(n.Bytes()) != "42" {
		t.Fatalf("YAML +42 = (%v, %v)", n, ok)
	}

	// Leading UTF-8 BOM and bare CR rejected across env, toml, yaml.
	bom := []byte{0xEF, 0xBB, 0xBF}
	for _, tc := range []struct {
		format string
		valid  []byte
		bareCR []byte
	}{
		{"env", []byte("A=1\n"), []byte("A=1\rB=2\n")},
		{"toml", []byte("a = 1\n"), []byte("a = 1\rb = 2\n")},
		{"yaml", []byte("a: 1\n"), []byte("a: 1\rb: 2\n")},
	} {
		withBOM := append(append([]byte(nil), bom...), tc.valid...)
		if _, err := ParseDocumentWithFormat(tc.format, withBOM); err == nil {
			t.Errorf("%s accepted leading UTF-8 BOM", tc.format)
		}
		if _, err := ParseDocumentWithFormat(tc.format, tc.bareCR); err == nil {
			t.Errorf("%s accepted bare CR", tc.format)
		}
		trailingCR := append(bytes.TrimSuffix(tc.valid, []byte("\n")), '\r')
		if _, err := ParseDocumentWithFormat(tc.format, trailingCR); err == nil {
			t.Errorf("%s accepted trailing bare CR", tc.format)
		}
		doubleCR := bytes.ReplaceAll(tc.valid, []byte("\n"), []byte("\r\r\n"))
		if _, err := ParseDocumentWithFormat(tc.format, doubleCR); err == nil {
			t.Errorf("%s accepted \\r\\r\\n", tc.format)
		}
	}

	// YAML "<<" in needsYamlQuoting and round-trip.
	if !needsYamlQuoting("<<") {
		t.Fatal("needsYamlQuoting(\"<<\") = false, want true")
	}
	yd, err := ParseDocumentWithFormat("yaml", []byte("a: 1\n"))
	if err != nil {
		t.Fatal(err)
	}
	if err := yd.SetPath("<<", []byte(`"<<"`)); err != nil {
		t.Fatalf("YAML SetPath <<: %v", err)
	}
	if !strings.Contains(string(yd.Bytes()), `"<<": "<<"`) {
		t.Fatalf("expected quoted << key and value, got %q", string(yd.Bytes()))
	}

	// YAML doc marker trailing content validation.
	for _, bad := range []string{
		"--- foo: bar\n",
		"--- 123\n",
		"---#nospace\na: 1\n",
		"a: 1\n... trailing\n",
		"a: 1\n...#nospace\n",
	} {
		if _, err := ParseDocumentWithFormat("yaml", []byte(bad)); err == nil {
			t.Errorf("YAML accepted trailing content on doc marker: %q", bad)
		}
	}
	if _, err := ParseDocumentWithFormat("yaml", []byte("--- # header comment\na: 1\n... # end comment\n")); err != nil {
		t.Fatalf("YAML valid marker comments failed: %v", err)
	}

	// YAML root entry inserted before "...".
	for _, src := range []string{"...\n", "# hdr\n...\n", "---\n...\n", "a: 1\n...\n"} {
		d, err := ParseDocumentWithFormat("yaml", []byte(src))
		if err != nil {
			t.Fatalf("parse %q: %v", src, err)
		}
		if err := d.SetPath("k", []byte("2")); err != nil {
			t.Fatalf("SetPath before '...' on %q: %v", src, err)
		}
		out := string(d.Bytes())
		if strings.Index(out, "k: 2") > strings.Index(out, "...") {
			t.Fatalf("inserted k: 2 after '...' for %q: got %q", src, out)
		}
	}

	// Unescaped 0x7f rejected in double-quoted strings across env, toml, yaml, and witness_eval.
	if _, err := ParseDocumentWithFormat("env", []byte("A=\"x\x7fy\"\n")); err == nil {
		t.Error("env accepted unescaped 0x7f in double-quoted string")
	}
	if _, err := ParseDocumentWithFormat("toml", []byte("a = \"x\x7fy\"\n")); err == nil {
		t.Error("toml accepted unescaped 0x7f in double-quoted string")
	}
	if _, err := ParseDocumentWithFormat("yaml", []byte("a: \"x\x7fy\"\n")); err == nil {
		t.Error("yaml accepted unescaped 0x7f in double-quoted string")
	}
	if _, _, err := EvalSimpleProves("a == \"x\x7fy\"", map[string][]byte{"a": []byte(`"x"`)}); err == nil {
		t.Error("EvalSimpleProves accepted unescaped 0x7f in double-quoted string")
	}

	// TOML and YAML escape 0x7f as \u007f on double-quoted serialization and round-trip.
	td, err := ParseDocumentWithFormat("toml", []byte("a = \"ok\"\n"))
	if err != nil {
		t.Fatal(err)
	}
	if err := td.SetPath("a", []byte(`"x\u007fy"`)); err != nil {
		t.Fatalf("TOML SetPath 0x7f: %v", err)
	}
	if !strings.Contains(string(td.Bytes()), `\u007f`) || bytes.IndexByte(td.Bytes(), 0x7f) >= 0 {
		t.Fatalf("TOML did not escape 0x7f as \\u007f: %q", string(td.Bytes()))
	}

	yd2, err := ParseDocumentWithFormat("yaml", []byte("a: \"ok\"\n"))
	if err != nil {
		t.Fatal(err)
	}
	if err := yd2.SetPath("a", []byte(`"x\u007fy"`)); err != nil {
		t.Fatalf("YAML SetPath 0x7f: %v", err)
	}
	if !strings.Contains(string(yd2.Bytes()), `\u007f`) || bytes.IndexByte(yd2.Bytes(), 0x7f) >= 0 {
		t.Fatalf("YAML did not escape 0x7f as \\u007f: %q", string(yd2.Bytes()))
	}

	// allowSlashEscape: false for TOML, true for witness_eval (and None remains unaliased).
	if _, err := ParseDocumentWithFormat("toml", []byte(`a = "x\/y"`+"\n")); err == nil {
		t.Error("TOML accepted invalid \\/ escape sequence in value")
	}
	if _, err := ParseDocumentWithFormat("toml", []byte(`"x\/y" = 1`+"\n")); err == nil {
		t.Error("TOML accepted invalid \\/ escape sequence in key")
	}
	pass, sup, err := EvalSimpleProves(`a == "x\/y"`, map[string][]byte{"a": []byte(`"x/y"`)})
	if err != nil || !sup || !pass {
		t.Fatalf("EvalSimpleProves \\/ escape = (%v, %v, %v), want (true, true, nil)", pass, sup, err)
	}
	if pass, _, err := EvalSimpleProves(`a == None`, map[string][]byte{"a": []byte("null")}); err == nil || pass {
		t.Fatalf("expected None to fail closed as unaliased identifier, got pass=%v err=%v", pass, err)
	}
}

func TestAuditR4CheckTagScopeOverflowSafe(t *testing.T) {
	tx := &Tx{}
	for _, scope := range []string{
		"d=0|9223372036854775807:A.x=0;",
		"d=0|9223372036854775806:A.x=0;",
		"d=0|9223372036854775800:A.x=0;",
		"d=0|2147483647:A.x=0;",
	} {
		if tx.CheckTagScope(scope) {
			t.Errorf("CheckTagScope(%q) = true, want false", scope)
		}
	}
}

func TestAuditR5JsonRawValidationNilGuardsAndDepth(t *testing.T) {
	if _, err := ValidateDotPath("a.\xff.b"); err == nil {
		t.Fatal("ValidateDotPath accepted invalid UTF-8")
	}

	var nilNode *JsonNode
	if deleted, err := nilNode.DeletePath("a.b"); err != nil || deleted {
		t.Fatalf("nil.DeletePath = (%v, %v), want (false, nil)", deleted, err)
	}
	if got := nilNode.FormatPretty(); got != nil {
		t.Fatalf("nil.FormatPretty = %q, want nil", got)
	}

	brokenObj := &JsonNode{
		Kind:   JSONObject,
		Dirty:  true,
		Fields: []JSONField{{Key: "child", Node: nil}},
		Index:  map[string]int{"child": 0},
	}
	if deleted, err := brokenObj.DeletePath("child.leaf"); err != nil || deleted {
		t.Fatalf("DeletePath through nil child = (%v, %v), want (false, nil)", deleted, err)
	}
	if got := string(brokenObj.Bytes()); got != `{"child":null}` {
		t.Fatalf("brokenObj.Bytes() = %q, want {\"child\":null}", got)
	}
	if got := string(brokenObj.FormatPretty()); !strings.Contains(got, `"child": null`) {
		t.Fatalf("brokenObj.FormatPretty() = %q", got)
	}

	brokenArr := &JsonNode{
		Kind:  JSONArray,
		Dirty: true,
		Elems: []*JsonNode{nil},
	}
	if got := string(brokenArr.Bytes()); got != `[null]` {
		t.Fatalf("brokenArr.Bytes() = %q, want [null]", got)
	}

	// Enforce maxJSONDepth (512) in SetPath.
	segs512 := strings.Repeat("a.", maxJSONDepth-1) + "a"
	segs513 := segs512 + ".a"
	one, err := ParseStrictJSON([]byte("1"))
	if err != nil {
		t.Fatal(err)
	}
	r512 := NewEmptyObject()
	if err := r512.SetPath(segs512, one); err != nil {
		t.Fatalf("SetPath depth %d unexpectedly failed: %v", maxJSONDepth, err)
	}
	if _, err := ParseStrictJSON(r512.Bytes()); err != nil {
		t.Fatalf("ParseStrictJSON on depth-%d tree failed: %v", maxJSONDepth, err)
	}

	r513, err := ParseStrictJSON([]byte("{}"))
	if err != nil {
		t.Fatal(err)
	}
	if err := r513.SetPath(segs513, one); err == nil {
		t.Fatalf("SetPath depth %d succeeded, want depth error", maxJSONDepth+1)
	}
	if r513.Dirty || len(r513.Fields) != 0 {
		t.Fatalf("failed deep SetPath mutated root: dirty=%v fields=%d", r513.Dirty, len(r513.Fields))
	}

	r512Obj, err := ParseStrictJSON([]byte("{}"))
	if err != nil {
		t.Fatal(err)
	}
	if err := r512Obj.SetPath(segs512, NewEmptyObject()); err == nil {
		t.Fatalf("SetPath depth %d with empty object value succeeded, want depth error", maxJSONDepth)
	}
}

func TestAuditP4TxCommitReadLockAndLockHardening(t *testing.T) {
	dir := t.TempDir()
	roSnapFile := filepath.Join(dir, "read.json")
	if err := os.WriteFile(roSnapFile, []byte(`{"x":1}`), 0o600); err != nil {
		t.Fatal(err)
	}
	spec := &SchemaSpec{Name: "ReadOnly", File: roSnapFile}
	tx, err := NewTx([]*SchemaSpec{spec}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := tx.ReadNode("f", "ReadOnly", "x", "t:1"); err != nil {
		t.Fatal(err)
	}

	// Hold advisory lock on the read-only snapshotted file and ensure Tx.Commit waits for release.
	held, err := AcquireFileLocks([]string{roSnapFile}, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	var released atomic.Bool
	go func() {
		time.Sleep(150 * time.Millisecond)
		released.Store(true)
		held.Release()
	}()
	start := time.Now()
	if err := tx.Commit(); err != nil {
		t.Fatalf("Tx.Commit on read-only snapshot failed: %v", err)
	}
	if !released.Load() || time.Since(start) < 100*time.Millisecond {
		t.Fatalf("Tx.Commit did not wait for advisory lock on read-only snapshotted file (elapsed=%v released=%v)", time.Since(start), released.Load())
	}

	// Sibling .reclaim lock blocks stale lock reclamation until ttl elapses.
	origTTL := staleLockTTL
	staleLockTTL = 80 * time.Millisecond
	t.Cleanup(func() { staleLockTTL = origTTL })

	target := filepath.Join(dir, "locktarget.json")
	if err := os.WriteFile(target, []byte("{}"), 0o600); err != nil {
		t.Fatal(err)
	}
	canonTarget, err := canonicalPath(target)
	if err != nil {
		t.Fatal(err)
	}
	lockPath := filepath.Join(filepath.Dir(canonTarget), lockFilename(canonTarget))
	reclaimPath := lockPath + ".reclaim"
	oldTime := time.Now().UTC().Add(-time.Hour)
	if err := os.WriteFile(lockPath, nil, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(lockPath, oldTime, oldTime); err != nil {
		t.Fatal(err)
	}
	freshPayload := "pid=1\nts=" + time.Now().UTC().Add(time.Minute).Format(time.RFC3339Nano) + "\ntoken=reclaimer\n"
	if err := os.WriteFile(reclaimPath, []byte(freshPayload), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := AcquireFileLocks([]string{target}, 120*time.Millisecond); err == nil {
		t.Fatal("expected fresh .reclaim lock to serialize/block stale lock reclamation")
	}
	// Make .reclaim stale -> empty stale lockfile should now be reclaimed.
	staleReclaim := "pid=1\nts=" + oldTime.Format(time.RFC3339Nano) + "\ntoken=reclaimer\n"
	if err := os.WriteFile(reclaimPath, []byte(staleReclaim), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(reclaimPath, oldTime, oldTime); err != nil {
		t.Fatal(err)
	}
	reclaimedSet, err := AcquireFileLocks([]string{target}, time.Second)
	if err != nil {
		t.Fatalf("expected stale lock + stale .reclaim reclamation to succeed: %v", err)
	}
	reclaimedSet.Release()

	// Concurrent stale-lock reclamation guarantees mutual exclusion.
	staleLockTTL = 20 * time.Millisecond
	if err := os.WriteFile(lockPath, []byte("pid=1\nts="+oldTime.Format(time.RFC3339Nano)+"\ntoken=old\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	var active int32
	var overlap atomic.Bool
	var wg sync.WaitGroup
	for i := 0; i < 4; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			s, err := AcquireFileLocks([]string{target}, 2*time.Second)
			if err != nil {
				t.Errorf("concurrent AcquireFileLocks: %v", err)
				return
			}
			if atomic.AddInt32(&active, 1) > 1 {
				overlap.Store(true)
			}
			time.Sleep(5 * time.Millisecond)
			atomic.AddInt32(&active, -1)
			s.Release()
		}()
	}
	wg.Wait()
	if overlap.Load() {
		t.Fatal("detected overlapping advisory lock holders during stale reclamation")
	}

	if runtime.GOOS != "windows" && os.Geteuid() != 0 {
		// Read-only dir allowed for read-only snapshot in Tx.Commit, rejected for writes.
		roDir := filepath.Join(dir, "ro_tx")
		if err := os.Mkdir(roDir, 0o700); err != nil {
			t.Fatal(err)
		}
		roFile := filepath.Join(roDir, "cfg.json")
		if err := os.WriteFile(roFile, []byte(`{"x":1}`), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(roDir, 0o555); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = os.Chmod(roDir, 0o700) })

		roSpec := &SchemaSpec{Name: "RO", File: roFile}
		roTx, err := NewTx([]*SchemaSpec{roSpec}, false, false)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := roTx.ReadNode("f", "RO", "x", "t:1"); err != nil {
			t.Fatal(err)
		}
		if err := roTx.Commit(); err != nil {
			t.Fatalf("read-only Tx.Commit in read-only dir failed: %v", err)
		}

		// Symlink fallback dir rejected.
		realFB := filepath.Join(dir, "real_fb")
		if err := os.Mkdir(realFB, 0o700); err != nil {
			t.Fatal(err)
		}
		symFB := filepath.Join(dir, "sym_fb")
		if err := os.Symlink(realFB, symFB); err == nil {
			if _, err := AcquireFileLocksWithFallbackDir([]string{roFile}, symFB, 100*time.Millisecond); err == nil {
				t.Fatal("expected symlink fallback lock dir to be rejected")
			}
		}

		// removeFileForce must not chmod symlink target.
		victim := filepath.Join(dir, "victim_mode")
		if err := os.WriteFile(victim, []byte("x"), 0o400); err != nil {
			t.Fatal(err)
		}
		symDir := filepath.Join(dir, "sym_ro")
		if err := os.Mkdir(symDir, 0o700); err != nil {
			t.Fatal(err)
		}
		symPath := filepath.Join(symDir, "link")
		if err := os.Symlink(victim, symPath); err == nil {
			if err := os.Chmod(symDir, 0o555); err != nil {
				t.Fatal(err)
			}
			t.Cleanup(func() { _ = os.Chmod(symDir, 0o700) })
			removeFileForce(symPath)
			fi, err := os.Stat(victim)
			if err != nil {
				t.Fatal(err)
			}
			if fi.Mode().Perm() != 0o400 {
				t.Fatalf("removeFileForce altered symlink target mode to %o, want 0400", fi.Mode().Perm())
			}
		}
	}
}

type valRecvKeyer struct{ x int }

func (v valRecvKeyer) TagKey() string { return "val" }

type nonNilDerefKeyer struct{ x int }

func (n *nonNilDerefKeyer) TagKey() string {
	var p *int
	return string(rune(*p))
}

type stringPanicNilKeyer struct{}

func (n *stringPanicNilKeyer) TagKey() string {
	panic("unexpected bug")
}

type indexPanicNilKeyer struct{}

func (n *indexPanicNilKeyer) TagKey() string {
	s := []int{}
	return string(rune(s[1]))
}

func assertPanics(t *testing.T, name string, fn func()) {
	t.Helper()
	defer func() {
		if r := recover(); r == nil {
			t.Fatalf("%s: expected panic to propagate, but recovered nothing", name)
		}
	}()
	fn()
}

func TestAuditP5SafeCallTagKeyAndReadNodeClone(t *testing.T) {
	// Typed-nil value-method wrapper panic recovers to nil_keyer.
	var nilVal *valRecvKeyer
	got := CanonicalTagKey(nilVal)
	if !strings.Contains(got, "nil_keyer#") {
		t.Fatalf("expected nil_keyer for typed-nil value-receiver TagKeyer, got %q", got)
	}

	// Non-nil pointer deref panic, arbitrary panic on typed-nil, and bounds panic must propagate.
	withPreGrownStack(func() {
		assertPanics(t, "non-nil ptr nil deref", func() {
			_ = CanonicalTagKey(&nonNilDerefKeyer{})
		})
	})
	assertPanics(t, "typed-nil string panic", func() {
		var p *stringPanicNilKeyer
		_ = CanonicalTagKey(p)
	})
	assertPanics(t, "typed-nil index panic", func() {
		var p *indexPanicNilKeyer
		_ = CanonicalTagKey(p)
	})

	// ReadNode returns a deep clone isolated from snapshot and overlay.
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "cfg.json")
	if err := os.WriteFile(cfgPath, []byte(`{"nested":{"k":"orig"}}`), 0o600); err != nil {
		t.Fatal(err)
	}
	tx, err := NewTx([]*SchemaSpec{{Name: "Cfg", File: cfgPath}}, false, false)
	if err != nil {
		t.Fatal(err)
	}
	node, err := tx.ReadNode("f", "Cfg", "nested", "t:1")
	if err != nil {
		t.Fatal(err)
	}
	node.Raw[0] = '['
	node.Fields[0].Node.Str = "tampered"
	node.Fields[0].Node.Raw = []byte(`"tampered"`)

	again, err := tx.ReadNode("f", "Cfg", "nested", "t:2")
	if err != nil {
		t.Fatal(err)
	}
	if string(again.Bytes()) != `{"k":"orig"}` || again.Fields[0].Node.Str != "orig" {
		t.Fatalf("ReadNode leaked aliased JsonNode: raw=%q str=%q", string(again.Bytes()), again.Fields[0].Node.Str)
	}
}
