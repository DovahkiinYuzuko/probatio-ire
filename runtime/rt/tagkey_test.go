package rt

import (
	"math"
	"testing"
)

func TestCanonicalTagKeyInjectivity(t *testing.T) {
	distinct := []struct {
		name string
		key  string
	}{
		{"str_1", CanonicalTagKey("1")},
		{"i64_1", CanonicalTagKey(int64(1))},
		{"u64_1", CanonicalTagKey(uint64(1))},
		{"f64_1", CanonicalTagKey(float64(1))},
		{"bytes_1", CanonicalTagKey([]byte("1"))},
		{"bool_true", CanonicalTagKey(true)},
		{"str_true", CanonicalTagKey("true")},
		{"tuple_ab_c", CanonicalTagKey("ab", "c")},
		{"tuple_a_bc", CanonicalTagKey("a", "bc")},
		{"tuple_comma_left", CanonicalTagKey("a, b", "c")},
		{"tuple_comma_right", CanonicalTagKey("a", "b, c")},
		{"struct_split_left", CanonicalStructKey("Pair", "x, b: y", "z")},
		{"struct_split_right", CanonicalStructKey("Pair", "x", "y, b: z")},
		{"struct_other_name", CanonicalStructKey("Pair2", "x", "y, b: z")},
		{"named_user_1", CanonicalNamedKey("UserId", "1")},
		{"named_order_1", CanonicalNamedKey("OrderId", "1")},
		{"opt_none_str", CanonicalTagKey(None[string]())},
		{"opt_some_empty_str", CanonicalTagKey(Some(""))},
		{"res_ok_x", CanonicalTagKey(Ok("x"))},
		{"res_err_x", CanonicalTagKey(Err[string]("x"))},
		{"f64_pos_zero", CanonicalTagKey(float64(0.0))},
		{"f64_neg_zero", CanonicalTagKey(math.Copysign(0.0, -1))},
		{"f64_nan", CanonicalTagKey(math.NaN())},
		{"nul_split_1", CanonicalTagKey("a\x00b", "c")},
		{"nul_split_2", CanonicalTagKey("a", "b\x00c")},
		{"single_vs_tuple", CanonicalTagKey("tuple:1(5:str#1:a;)")},
		{"single_a", CanonicalTagKey("a")},
		{"unit", CanonicalTagKey(Unit{})},
		{"str_unit", CanonicalTagKey("()")},
		{"nil", CanonicalTagKey(nil)},
	}

	seen := make(map[string]string, len(distinct))
	for _, tc := range distinct {
		if prev, dup := seen[tc.key]; dup {
			t.Fatalf("collision between %s and %s: key=%q", prev, tc.name, tc.key)
		}
		seen[tc.key] = tc.name
	}

	// Deterministic map ordering
	m1 := map[string]int64{"a": 1, "b": 2, "c": 3}
	m2 := map[string]int64{"c": 3, "a": 1, "b": 2}
	if CanonicalTagKey(m1) != CanonicalTagKey(m2) {
		t.Fatalf("map key encoding not deterministic")
	}
}
