package rt

import (
	"os"
	"path/filepath"
	"testing"
)

func TestCanonicalJSONKeyExactDecimalsAndOrder(t *testing.T) {
	eqPairs := [][2]string{
		{`{"b": 1, "a": [2, 3]}`, `{"a":[2,3],"b":1}`},
		{`{"k":"\u0041"}`, `{"k":"A"}`},
		{`0`, `-0`},
		{`0.00`, `-0e99`},
		{`1`, `1.00`},
		{`1e0`, `0.1e1`},
		{`10e-1`, `1.0`},
		{`100`, `1e2`},
		{`{"nested":{"y":true,"x":null}}`, "{\n  \"nested\": { \"x\": null, \"y\": true }\n}"},
		{`9007199254740993`, `9007199254740993.00`},
	}
	for _, pair := range eqPairs {
		k1 := CanonicalTagKey(JsonVal{Raw: []byte(pair[0])})
		k2 := CanonicalTagKey(JsonVal{Raw: []byte(pair[1])})
		if k1 != k2 {
			t.Fatalf("expected equal canonical keys for %s vs %s: %q != %q", pair[0], pair[1], k1, k2)
		}
	}

	neqPairs := [][2]string{
		{`9007199254740992`, `9007199254740993`},
		{`1234567890123456789012345678901234567890`, `1234567890123456789012345678901234567891`},
		{`1e999999999999999999`, `1e999999999999999998`},
		{`-1`, `1`},
		{`[1,2]`, `[2,1]`},
		{`"1"`, `1`},
		{`null`, `"null"`},
		{`{invalid`, `"{invalid"`},
	}
	for _, pair := range neqPairs {
		k1 := CanonicalTagKey(JsonVal{Raw: []byte(pair[0])})
		k2 := CanonicalTagKey(JsonVal{Raw: []byte(pair[1])})
		if k1 == k2 {
			t.Fatalf("expected distinct canonical keys for %s vs %s: both %q", pair[0], pair[1], k1)
		}
	}
}

func TestDeepCopyNestedContainers(t *testing.T) {
	origList := NewList(NewList(int64(1), int64(2)), NewList(int64(3)))
	copiedSlice := CopyListToSlice(origList)
	copiedSlice[0].Items[0] = 999
	if origList.Items[0].Items[0] != 1 {
		t.Fatalf("CopyListToSlice leaked inner List backing slice: got %d", origList.Items[0].Items[0])
	}

	origBytes := []byte("secret")
	origNested := NewList(NewMap(map[string][]byte{"k": origBytes}))
	copiedNested := CopyListToSlice(origNested)
	copiedNested[0].Entries["k"][0] = 'X'
	copiedNested[0].Entries["extra"] = []byte("y")
	if string(origNested.Items[0].Entries["k"]) != "secret" {
		t.Fatalf("CopyListToSlice leaked inner Map []byte: got %q", origNested.Items[0].Entries["k"])
	}
	if _, leaked := origNested.Items[0].Entries["extra"]; leaked {
		t.Fatalf("CopyListToSlice leaked inner Map entry map")
	}

	origMap := NewMap(map[string]List[string]{"tags": NewList("a", "b")})
	copiedMap := CopyMapToGo(origMap)
	copiedMap["tags"].Items[1] = "mutated"
	if origMap.Entries["tags"].Items[1] != "b" {
		t.Fatalf("CopyMapToGo leaked inner List backing slice: got %q", origMap.Entries["tags"].Items[1])
	}

	origNative := [][]int{{10, 20}}
	copiedNative := CopySlice(origNative)
	copiedNative[0][0] = 42
	if origNative[0][0] != 10 {
		t.Fatalf("CopySlice leaked nested native slice: got %d", origNative[0][0])
	}

	origJSON := []JsonVal{{Raw: []byte(`{"a":1}`)}}
	copiedJSON := CopySlice(origJSON)
	copiedJSON[0].Raw[5] = '9'
	if string(origJSON[0].Raw) != `{"a":1}` {
		t.Fatalf("CopySlice leaked JsonVal.Raw bytes: got %q", origJSON[0].Raw)
	}
}

func TestEffectiveTreeOverlayCacheAndTagScope(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "cfg.json")
	if err := os.WriteFile(cfgPath, []byte(`{"a": 1, "b": 2, "nested": {"x": "old"}}`), 0o644); err != nil {
		t.Fatal(err)
	}
	sc := &SchemaSpec{Name: "Cfg", File: cfgPath}
	tx, err := NewTx([]*SchemaSpec{sc}, false, false)
	if err != nil {
		t.Fatal(err)
	}

	scopeA := tx.TagScope("Cfg.a")
	scopeWild := tx.TagScope("Cfg.*")
	scopeNested := tx.TagScope("Cfg.nested")

	// Disjoint write must not invalidate Cfg.a or Cfg.nested, but must invalidate Cfg.*.
	tx.StageSet("f", "Cfg", "b", []byte("20"), "test:1")
	if !tx.CheckTagScope(scopeA) {
		t.Fatalf("disjoint write to Cfg.b invalidated Cfg.a scope")
	}
	if !tx.CheckTagScope(scopeNested) {
		t.Fatalf("disjoint write to Cfg.b invalidated Cfg.nested scope")
	}
	if tx.CheckTagScope(scopeWild) {
		t.Fatalf("write to Cfg.b failed to invalidate Cfg.* scope")
	}

	// Read twice to exercise incremental cache reuse.
	n1, err := tx.ReadNode("f", "Cfg", "b", "test:2")
	if err != nil || string(n1.Raw) != "20" {
		t.Fatalf("expected b=20, got node=%v err=%v", n1, err)
	}
	snap := tx.snaps[tx.snapsKeyForTest(cfgPath)]
	firstOverlay := snap.cachedOverlay
	if firstOverlay == nil || snap.cachedOpCount != 1 {
		t.Fatalf("expected cachedOverlay at opCount=1, got overlay=%v count=%d", firstOverlay, snap.cachedOpCount)
	}
	n2, err := tx.ReadNode("f", "Cfg", "a", "test:3")
	if err != nil || string(n2.Raw) != "1" {
		t.Fatalf("expected a=1, got node=%v err=%v", n2, err)
	}
	if snap.cachedOverlay != firstOverlay {
		t.Fatalf("expected second ReadNode to reuse cached overlay pointer")
	}

	// Incremental update for nested child write invalidates parent prefix scope.
	tx.StageSet("f", "Cfg", "nested.x", []byte(`"new"`), "test:4")
	if tx.CheckTagScope(scopeNested) {
		t.Fatalf("write to Cfg.nested.x failed to invalidate Cfg.nested scope")
	}
	n3, err := tx.ReadNode("f", "Cfg", "nested.x", "test:5")
	if err != nil || n3.Str != "new" {
		t.Fatalf("expected nested.x=new, got node=%v err=%v", n3, err)
	}

	// Discard invalidates remaining non-empty scopes and drops overlay cache.
	tx.Discard()
	if tx.CheckTagScope(scopeA) {
		t.Fatalf("Discard failed to invalidate Cfg.a scope")
	}
	n4, err := tx.ReadNode("f", "Cfg", "b", "test:6")
	if err != nil || string(n4.Raw) != "2" {
		t.Fatalf("expected b=2 after Discard, got node=%v err=%v", n4, err)
	}

	// Fail-closed on malformed scope and nil tx.
	if tx.CheckTagScope("bogus") {
		t.Fatalf("malformed scope must return false")
	}
	var nilTx *Tx
	if nilTx.CheckTagScope(scopeA) {
		t.Fatalf("nil tx must reject non-empty scope")
	}
	if !nilTx.CheckTagScope("") {
		t.Fatalf("empty scope should be accepted")
	}
}

func (tx *Tx) snapsKeyForTest(p string) string {
	c, _ := canonicalPath(p)
	return c
}
