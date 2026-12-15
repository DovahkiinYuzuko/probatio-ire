package rt

import (
	"math"
	"strings"
	"testing"
)

func assertPanicsWith(t *testing.T, substr string, fn func()) {
	t.Helper()
	defer func() {
		r := recover()
		if r == nil {
			t.Fatalf("expected panic containing %q, got no panic", substr)
		}
		msg, _ := r.(string)
		if !strings.Contains(msg, substr) {
			t.Fatalf("expected panic containing %q, got %v", substr, r)
		}
	}()
	fn()
}

func TestSafeInt64Arithmetic(t *testing.T) {
	// Valid boundary operations
	if got := SafeAdd(math.MaxInt64-1, 1); got != math.MaxInt64 {
		t.Fatalf("SafeAdd max edge = %d", got)
	}
	if got := SafeAdd(math.MinInt64+1, -1); got != math.MinInt64 {
		t.Fatalf("SafeAdd min edge = %d", got)
	}
	if got := SafeAdd(math.MaxInt64, math.MinInt64); got != -1 {
		t.Fatalf("SafeAdd max+min = %d", got)
	}
	if got := SafeSub(-1, math.MinInt64); got != math.MaxInt64 {
		t.Fatalf("SafeSub -1-min = %d", got)
	}
	if got := SafeSub(math.MinInt64, math.MinInt64); got != 0 {
		t.Fatalf("SafeSub min-min = %d", got)
	}
	if got := SafeSub(math.MinInt64, -1); got != math.MinInt64+1 {
		t.Fatalf("SafeSub min-(-1) = %d", got)
	}
	if got := SafeMul(math.MinInt64, 0); got != 0 {
		t.Fatalf("SafeMul min*0 = %d", got)
	}
	if got := SafeMul(math.MinInt64, 1); got != math.MinInt64 {
		t.Fatalf("SafeMul min*1 = %d", got)
	}
	if got := SafeMul(math.MaxInt64, -1); got != math.MinInt64+1 {
		t.Fatalf("SafeMul max*-1 = %d", got)
	}
	if got := SafeNeg(math.MaxInt64); got != math.MinInt64+1 {
		t.Fatalf("SafeNeg max = %d", got)
	}
	if got := SafeNeg(0); got != 0 {
		t.Fatalf("SafeNeg 0 = %d", got)
	}
	if got := SafeDiv(math.MinInt64, 1); got != math.MinInt64 {
		t.Fatalf("SafeDiv min/1 = %d", got)
	}
	if got := SafeDiv(math.MinInt64+1, -1); got != math.MaxInt64 {
		t.Fatalf("SafeDiv (min+1)/-1 = %d", got)
	}
	if got := SafeMod(math.MinInt64+1, -1); got != 0 {
		t.Fatalf("SafeMod (min+1)%%-1 = %d", got)
	}

	// Overflow and divide-by-zero traps
	assertPanicsWith(t, "overflow", func() { _ = SafeAdd(math.MaxInt64, 1) })
	assertPanicsWith(t, "overflow", func() { _ = SafeAdd(math.MinInt64, -1) })
	assertPanicsWith(t, "overflow", func() { _ = SafeSub(math.MinInt64, 1) })
	assertPanicsWith(t, "overflow", func() { _ = SafeSub(math.MaxInt64, -1) })
	assertPanicsWith(t, "overflow", func() { _ = SafeSub(0, math.MinInt64) })
	assertPanicsWith(t, "overflow", func() { _ = SafeMul(math.MinInt64, -1) })
	assertPanicsWith(t, "overflow", func() { _ = SafeMul(-1, math.MinInt64) })
	assertPanicsWith(t, "overflow", func() { _ = SafeMul(math.MaxInt64, 2) })
	assertPanicsWith(t, "overflow", func() { _ = SafeMul(1<<32, 1<<31) })
	assertPanicsWith(t, "overflow", func() { _ = SafeNeg(math.MinInt64) })
	assertPanicsWith(t, "overflow", func() { _ = SafeDiv(math.MinInt64, -1) })
	assertPanicsWith(t, "overflow", func() { _ = SafeMod(math.MinInt64, -1) })
	assertPanicsWith(t, "division by zero", func() { _ = SafeDiv(42, 0) })
	assertPanicsWith(t, "modulo by zero", func() { _ = SafeMod(42, 0) })
}
