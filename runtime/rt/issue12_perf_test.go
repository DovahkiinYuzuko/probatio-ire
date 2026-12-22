package rt

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"sync"
	"testing"
)

func TestJsonRawSingleCopyThreeIndexSliceAndCloneIsolation(t *testing.T) {
	input := []byte(`{"a":{"b":{"c":"hello","n":42}},"d":[1,2,3],"flag":true,"nil":null}`)
	orig := append([]byte(nil), input...)
	root, err := ParseStrictJSON(input)
	if err != nil {
		t.Fatalf("ParseStrictJSON failed: %v", err)
	}
	// Mutate caller input buffer after parse: parsed tree must remain unaffected.
	for i := range input {
		input[i] = 'X'
	}
	if !bytes.Equal(root.Bytes(), orig) {
		t.Fatalf("input mutation leaked into JsonNode: got %q, want %q", root.Bytes(), orig)
	}
	// Verify 3-index slice cap == len prevents append from corrupting adjacent bytes.
	cNode, ok := root.GetPath("a.b.c")
	if !ok {
		t.Fatalf("missing a.b.c")
	}
	if cap(cNode.Raw) != len(cNode.Raw) {
		t.Fatalf("expected 3-index slice cap==len, got len=%d cap=%d", len(cNode.Raw), cap(cNode.Raw))
	}
	_ = append(cNode.Raw, []byte("CORRUPT")...)
	if !bytes.Equal(root.Bytes(), orig) {
		t.Fatalf("append on child Raw corrupted parent: got %q", root.Bytes())
	}
	// Clone of subtree must have compact buffer and stay independent from root.
	sub, ok := root.GetPath("a.b")
	if !ok {
		t.Fatalf("missing a.b")
	}
	cloned := sub.Clone()
	if cloned.rawSrc == root.rawSrc {
		t.Fatalf("cloned subtree must not pin root backing buffer")
	}
	if err := cloned.SetPath("c", &JsonNode{Kind: JSONString, Str: "world", Raw: EncodeJSONString("world")}); err != nil {
		t.Fatalf("SetPath on clone failed: %v", err)
	}
	if got, _ := root.GetPath("a.b.c"); got.Str != "hello" {
		t.Fatalf("clone mutation leaked into original root: got %q", got.Str)
	}
}

func TestEncodeJSONStringExactParityWithStdlib(t *testing.T) {
	cases := []string{
		"",
		"plain ascii 123",
		"<script>&amp;</script>",
		"\"quotes\" and \\backslashes\\",
		"ctrl:\x00\x01\x07\x08\x09\x0a\x0b\x0c\x0d\x1f",
		"unicode: 日本語 🚀 \u2028 line-sep \u2029 para-sep",
		"invalid utf8: \xff\xfe\x80 end",
	}
	for _, s := range cases {
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		if err := enc.Encode(s); err != nil {
			t.Fatalf("stdlib Encode(%q): %v", s, err)
		}
		want := bytes.TrimSuffix(buf.Bytes(), []byte("\n"))
		got := EncodeJSONString(s)
		if !bytes.Equal(got, want) {
			t.Fatalf("EncodeJSONString(%q) = %q, want %q", s, got, want)
		}
		var wb bytes.Buffer
		writeJSONString(&wb, s)
		if !bytes.Equal(wb.Bytes(), want) {
			t.Fatalf("writeJSONString(%q) = %q, want %q", s, wb.Bytes(), want)
		}
	}
}

func TestParseInt64BytesBoundaries(t *testing.T) {
	valid := []struct {
		raw  string
		want int64
	}{
		{"0", 0},
		{"-0", 0},
		{"42", 42},
		{"-42", -42},
		{fmt.Sprintf("%d", math.MaxInt64), math.MaxInt64},
		{fmt.Sprintf("%d", math.MinInt64), math.MinInt64},
	}
	for _, tc := range valid {
		got, ok := parseInt64Bytes([]byte(tc.raw))
		if !ok || got != tc.want {
			t.Fatalf("parseInt64Bytes(%q) = (%d, %v), want (%d, true)", tc.raw, got, ok, tc.want)
		}
	}
	invalid := []string{"", "-", "9223372036854775808", "-9223372036854775809", "1.0", "1e3", "abc"}
	for _, raw := range invalid {
		if got, ok := parseInt64Bytes([]byte(raw)); ok {
			t.Fatalf("parseInt64Bytes(%q) unexpectedly succeeded with %d", raw, got)
		}
	}
}

func TestFileLocksRefCountNoLeakUnderContention(t *testing.T) {
	dir := t.TempDir()
	paths := make([]string, 4)
	for i := range paths {
		paths[i] = filepath.Join(dir, fmt.Sprintf("f%d.json", i))
		if err := os.WriteFile(paths[i], []byte("{}"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	var wg sync.WaitGroup
	var active [4]int
	var checkMu sync.Mutex
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for iter := 0; iter < 50; iter++ {
				slot := (id + iter) % len(paths)
				k, entry := acquireInProcessLock(paths[slot])
				checkMu.Lock()
				if active[slot] != 0 {
					checkMu.Unlock()
					releaseInProcessLock(k, entry)
					t.Errorf("mutual exclusion violated on slot %d", slot)
					return
				}
				active[slot] = 1
				checkMu.Unlock()

				checkMu.Lock()
				active[slot] = 0
				checkMu.Unlock()
				releaseInProcessLock(k, entry)
			}
		}(g)
	}
	wg.Wait()

	fileLocksMu.Lock()
	defer fileLocksMu.Unlock()
	for _, p := range paths {
		if _, exists := fileLocks[canonMapKey(p)]; exists {
			t.Fatalf("fileLocks leaked entry for %s", p)
		}
	}
}

func naiveCheckPlanDisjoint(priorWrites, subsequentReads, subsequentWrites []KeyRef) []KeyConflict {
	seen := make(map[string]bool)
	var conflicts []KeyConflict
	add := func(kind string, prior, sub KeyRef) {
		sig := kind + "\x00" + prior.Schema + "\x00" + normPlanPath(prior.File) + "\x00" + prior.Key + "\x00" +
			sub.Schema + "\x00" + normPlanPath(sub.File) + "\x00" + sub.Key + "\x00" + sub.Source
		if seen[sig] {
			return
		}
		seen[sig] = true
		conflicts = append(conflicts, KeyConflict{Kind: kind, Prior: prior, Subsequent: sub})
	}
	for _, pw := range priorWrites {
		for _, sw := range subsequentWrites {
			if KeyRefOverlaps(pw, sw) {
				add("write-write", pw, sw)
			}
		}
		for _, sr := range subsequentReads {
			if KeyRefOverlaps(pw, sr) {
				add(conflictKindForRead(sr.Source), pw, sr)
			}
		}
	}
	sort.Slice(conflicts, func(i, j int) bool {
		return conflicts[i].String() < conflicts[j].String()
	})
	return conflicts
}

func TestCheckPlanDisjointDifferentialParity(t *testing.T) {
	priors := []KeyRef{
		{Schema: "Flags", File: "cfg\\flags.json", Key: "rollout", Source: "write"},
		{Schema: "Flags", File: "cfg/flags.json", Key: "a.b.c", Source: "write"},
		{Schema: "Other", File: "cfg/other.json", Key: "*", Source: "write"},
		{Schema: "", File: "./cfg/opaque.json", Key: "k", Source: "write"},
		{Schema: "Case", File: "cfg/Case.json", Key: "Foo.Bar", Source: "write"},
		{Schema: "DotEdge", File: "cfg/d.json", Key: "a..b", Source: "write"},
	}
	subReads := []KeyRef{
		{Schema: "Flags", File: "", Key: "rollout2", Source: "read"},
		{Schema: "Flags", File: "", Key: "rollout.pct", Source: "witness_read"},
		{Schema: "Flags", File: "cfg/flags.json", Key: "a.b", Source: "witness_scope"},
		{Schema: "", File: "cfg/flags.json", Key: "*", Source: "witness_file"},
		{Schema: "AltName", File: "cfg/opaque.json", Key: "k.sub", Source: "read"},
		{Schema: "Case", File: "cfg/case.json", Key: "foo.bar", Source: "read"},
		{Schema: "DotEdge", File: "cfg/d.json", Key: "a", Source: "read"},
	}
	subWrites := []KeyRef{
		{Schema: "Flags", File: "cfg/flags.json", Key: "a.b.c.d", Source: "write"},
		{Schema: "Other", File: "cfg/other.json", Key: "x.y", Source: "write"},
		{Schema: "Unrelated", File: "cfg/u.json", Key: "z", Source: "write"},
	}
	want := naiveCheckPlanDisjoint(priors, subReads, subWrites)
	got := CheckPlanDisjoint(priors, subReads, subWrites)
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("CheckPlanDisjoint mismatch:\ngot:  %#v\nwant: %#v", got, want)
	}
	// Also verify incremental PlanDisjointIndex produces identical output.
	idx := NewPlanDisjointIndex(priors[:3])
	idx.AddPriorWrites(priors[3:])
	gotInc := idx.Check(subReads, subWrites)
	if !reflect.DeepEqual(gotInc, want) {
		t.Fatalf("incremental PlanDisjointIndex mismatch:\ngot:  %#v\nwant: %#v", gotInc, want)
	}
}

func BenchmarkParseStrictJSONNested(b *testing.B) {
	var sb strings.Builder
	const depth = 64
	for i := 0; i < depth; i++ {
		sb.WriteString(`{"k":"value_with_plain_ascii_text","n":123456,"next":`)
	}
	sb.WriteString(`{"leaf":true}`)
	for i := 0; i < depth; i++ {
		sb.WriteByte('}')
	}
	data := []byte(sb.String())
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		n, err := ParseStrictJSON(data)
		if err != nil || n == nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkEncodeJSONString(b *testing.B) {
	s := `hello "world" <tag> & 日本語 \path\to\file`
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = EncodeJSONString(s)
	}
}

func BenchmarkCheckPlanDisjoint200(b *testing.B) {
	priors := make([]KeyRef, 200)
	subs := make([]KeyRef, 200)
	for i := 0; i < 200; i++ {
		priors[i] = KeyRef{Schema: fmt.Sprintf("S%d", i%5), File: fmt.Sprintf("f%d.json", i%5), Key: fmt.Sprintf("section%d.key%d", i%20, i), Source: "write"}
		subs[i] = KeyRef{Schema: fmt.Sprintf("S%d", i%5), File: fmt.Sprintf("f%d.json", i%5), Key: fmt.Sprintf("section%d.other%d", i%20, i), Source: "read"}
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_ = CheckPlanDisjoint(priors, subs, subs)
	}
}
