package rt

import (
	"math"
	"testing"
)

func TestFFICopyIsolation(t *testing.T) {
	origB := make([]byte, 3, 8)
	copy(origB, "abc")
	cpB := CopyBytes(origB)
	if cap(cpB) != len(cpB) {
		t.Fatalf("expected CopyBytes cap==len, got cap=%d len=%d", cap(cpB), len(cpB))
	}
	cpB[0] = 'Z'
	_ = append(cpB, '!')
	if string(origB[:4]) == "Zbc!" || origB[0] != 'a' {
		t.Fatalf("CopyBytes aliased original slice: %q", origB[:4])
	}

	origL := List[string]{Items: append(make([]string, 0, 6), "x", "y")}
	cpL := CopyListToSlice(origL)
	if cap(cpL) != 2 {
		t.Fatalf("expected cap=2, got %d", cap(cpL))
	}
	cpL[0] = "MUT"
	if origL.Items[0] != "x" {
		t.Fatalf("CopyListToSlice aliased original list: %+v", origL.Items)
	}

	origM := NewMap(map[string]int64{"k": 1})
	cpM := CopyMapToGo(origM)
	cpM["k"] = 99
	cpM["extra"] = 2
	if v := origM.Get("k"); !v.Some || v.Val != 1 || origM.Has("extra") {
		t.Fatalf("CopyMapToGo aliased original map: %+v", origM.Entries)
	}

	if IntToUint64(42) != 42 || Uint64ToInt(42) != 42 {
		t.Fatalf("unexpected uint64 roundtrip")
	}
	assertPanics := func(name string, fn func()) {
		t.Helper()
		defer func() {
			if recover() == nil {
				t.Fatalf("expected panic for %s", name)
			}
		}()
		fn()
	}
	assertPanics("IntToUint64(-1)", func() { _ = IntToUint64(-1) })
	assertPanics("Uint64ToInt(MaxUint64)", func() { _ = Uint64ToInt(math.MaxUint64) })
}
