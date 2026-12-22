package checker

import (
	"reflect"
	"testing"
)

func TestIntersectStringsOrderAndDuplicates(t *testing.T) {
	if got := intersectStrings(nil); got != nil {
		t.Fatalf("expected nil for nil input, got %v", got)
	}
	if got := intersectStrings([][]string{{"a", "b"}, {}}); got != nil {
		t.Fatalf("expected nil for empty intersection, got %v", got)
	}
	// Preserves lists[0] order and duplicates in lists[0], ignores duplicates in lists[1:]
	lists := [][]string{
		{"b", "a", "c", "b", "d"},
		{"d", "b", "b", "x", "a"},
		{"a", "a", "b", "z"},
	}
	got := intersectStrings(lists)
	want := []string{"b", "a", "b"}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("intersectStrings got %v, want %v", got, want)
	}
}

func TestIntersectTagFactsMergesFirstMatchDeterministically(t *testing.T) {
	lists := [][]tagFact{
		{
			{factKey: "k1", base: "T1", readDeps: []string{"b"}, originDeps: []string{"o2"}, borrowed: false},
			{factKey: "k2", base: "T2", readDeps: []string{"x"}},
		},
		{
			{factKey: "k1", base: "T1", readDeps: []string{"a"}, originDeps: []string{"o1"}, borrowed: true},
			{factKey: "k1", base: "T1", readDeps: []string{"ignored"}, originDeps: []string{"ignored"}, borrowed: false},
		},
	}
	got := intersectTagFacts(lists)
	if len(got) != 1 || got[0].factKey != "k1" {
		t.Fatalf("unexpected tag facts: %+v", got)
	}
	if !got[0].borrowed || !reflect.DeepEqual(got[0].readDeps, []string{"a", "b"}) || !reflect.DeepEqual(got[0].originDeps, []string{"o1", "o2"}) {
		t.Fatalf("unexpected merged tagFact: %+v", got[0])
	}
}
