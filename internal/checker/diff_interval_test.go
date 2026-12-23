package checker_test

import (
	"context"
	"fmt"
	"os/exec"
	"strings"
	"testing"
	"time"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/testutil"
)

func subStatusFor(t *testing.T, src string) string {
	t.Helper()
	f, pdiags := parser.ParseSource("diff.ire", src)
	prog := &ast.Program{Files: []*ast.File{f}}
	if len(pdiags) > 0 {
		t.Fatalf("parse error: %v", pdiags)
	}
	cp, cdiags := checker.Check(prog)
	if len(cdiags) > 0 {
		t.Fatalf("check error: %v", cdiags)
	}
	for _, rec := range cp.CheckedOps {
		if rec.Op == "-" {
			return rec.Status
		}
	}
	t.Fatalf("no '-' arithmetic op found in CheckedOps: %+v", cp.CheckedOps)
	return ""
}

func TestTwoVarDifferenceConstraintsSoundness(t *testing.T) {
	cases := []struct {
		name   string
		src    string
		want   string
		z3Cond string // condition on a, b, c under which b-a (or expr) must not overflow when want=="PROVED"
		z3Expr string
	}{
		{
			name:   "self_sub",
			src:    `fn f(a: int) -> int { return a - a }`,
			want:   "PROVED",
			z3Cond: "true",
			z3Expr: "(sub_ok a a)",
		},
		{
			name:   "ordered_then_nonneg",
			src:    `fn f(a: int, b: int) -> int { if a <= b && a >= 0 { return b - a } return 0 }`,
			want:   "PROVED",
			z3Cond: "(and (bvsle a b) (bvsge a #x0000000000000000))",
			z3Expr: "(sub_ok b a)",
		},
		{
			name:   "nonneg_then_ordered",
			src:    `fn f(a: int, b: int) -> int { if a >= 0 && a <= b { return b - a } return 0 }`,
			want:   "PROVED",
			z3Cond: "(and (bvsge a #x0000000000000000) (bvsle a b))",
			z3Expr: "(sub_ok b a)",
		},
		{
			name:   "ordered_and_strictly_negative_upper",
			src:    `fn f(a: int, b: int) -> int { if a <= b && b <= -1 { return b - a } return 0 }`,
			want:   "PROVED",
			z3Cond: "(and (bvsle a b) (bvsle b #xffffffffffffffff))",
			z3Expr: "(sub_ok b a)",
		},
		{
			name: "ordered_and_zero_upper_can_overflow_minint64",
			src:  `fn f(a: int, b: int) -> int { if a <= b && b <= 0 { return b - a } return 0 }`,
			want: "RUNTIME_CHECKED",
		},
		{
			name: "unconstrained_ordered_can_overflow",
			src:  `fn f(a: int, b: int) -> int { if a <= b { return b - a } return 0 }`,
			want: "RUNTIME_CHECKED",
		},
		{
			name: "else_branch_negated_gt_with_nonneg",
			src:  `fn f(a: int, b: int) -> int { if a > b { return 0 } else { if a >= 0 { return b - a } } return 0 }`,
			want: "PROVED",
			z3Cond: "(and (not (bvsgt a b)) (bvsge a #x0000000000000000))",
			z3Expr: "(sub_ok b a)",
		},
		{
			name: "kill_on_reassign",
			src: `fn f(a: int, b: int, c: int) -> int {
  var x = a
  if x <= b && x >= 0 {
    x = c
    return b - x
  }
  return 0
}`,
			want: "RUNTIME_CHECKED",
		},
		{
			name: "kill_on_inner_block_reassign",
			src: `fn f(a: int, b: int, c: int) -> int {
  var y = b
  if a <= y && a >= 0 {
    {
      y = c
    }
    return y - a
  }
  return 0
}`,
			want: "RUNTIME_CHECKED",
		},
		{
			name:   "one_hop_transitivity",
			src:    `fn f(a: int, b: int, c: int) -> int { if a <= b && b <= c && a >= 0 { return c - a } return 0 }`,
			want:   "PROVED",
			z3Cond: "(and (bvsle a b) (bvsle b c) (bvsge a #x0000000000000000))",
			z3Expr: "(sub_ok c a)",
		},
		{
			name:   "alias_let_zero_diff",
			src:    `fn f(a: int) -> int { let b = a
  return a - b }`,
			want:   "PROVED",
			z3Cond: "true",
			z3Expr: "(sub_ok a a)",
		},
		{
			name:   "alias_copy_preserves_order",
			src:    `fn f(a: int, b: int) -> int { if a <= b && a >= 0 { let t = a
    return b - t } return 0 }`,
			want:   "PROVED",
			z3Cond: "(and (bvsle a b) (bvsge a #x0000000000000000))",
			z3Expr: "(sub_ok b a)",
		},
		{
			name: "while_loop_mutation_stays_sound",
			src: `fn f(a: int, b: int, c: int, n: int) -> int {
  var x = a
  var i = 0
  if x <= b && x >= 0 {
    while i < n {
      x = c
      i = i + 1
    }
    return b - x
  }
  return 0
}`,
			want: "RUNTIME_CHECKED",
		},
	}

	z3Bin := testutil.OptionalZ3(t)
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := subStatusFor(t, tc.src)
			if got != tc.want {
				t.Fatalf("got status %s, want %s", got, tc.want)
			}
			if got == "PROVED" && z3Bin != "" && tc.z3Expr != "" {
				script := fmt.Sprintf(`(set-logic QF_BV)
(define-fun min_i64_128 () (_ BitVec 128) #xffffffffffffffff8000000000000000)
(define-fun max_i64_128 () (_ BitVec 128) #x00000000000000007fffffffffffffff)
(define-fun in_i64 ((x (_ BitVec 128))) Bool (and (bvsge x min_i64_128) (bvsle x max_i64_128)))
(define-fun sext64 ((x (_ BitVec 64))) (_ BitVec 128) ((_ sign_extend 64) x))
(define-fun sub_ok ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool (in_i64 (bvsub (sext64 a) (sext64 b))))
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const c (_ BitVec 64))
(assert %s)
(assert (not %s))
(check-sat)
`, tc.z3Cond, tc.z3Expr)
				ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
				defer cancel()
				cmd := exec.CommandContext(ctx, z3Bin, "-in")
				cmd.Stdin = strings.NewReader(script)
				out, err := cmd.CombinedOutput()
				if err != nil {
					t.Fatalf("z3 failed: %v (%s)", err, string(out))
				}
				if strings.TrimSpace(string(out)) != "unsat" {
					t.Fatalf("SOUNDNESS BUG: checker returned PROVED but Z3 returned %s", strings.TrimSpace(string(out)))
				}
			}
		})
	}
}
