package checker_test

import (
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func checkWidenSrc(t *testing.T, src string) (*checker.CheckedProgram, []string) {
	t.Helper()
	f, pdiags := parser.ParseSource("widen.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	codes := make([]string, 0, len(cdiags))
	for _, d := range cdiags {
		codes = append(codes, d.Code+":"+d.Message)
	}
	return cp, codes
}

func TestIssue26ExplicitWidenAllowedAndIntervalPreserved(t *testing.T) {
	src := `
type Meter = int where 0..100
type HP = int where 0..999
type StatVal = int where 0..999
type SmallLevel = 1 | 2 | 3
type RoleSmall = "viewer" | "editor"
type RoleAll = "viewer" | "editor" | "admin"
type NarrowRatio = float64 where 0.2..0.8
type UnitRatio = float64 where 0.0..1.0

fn addStats(a: StatVal, b: StatVal) -> int {
  return a + b
}

fn useWiden(m: Meter, hp: HP, lvl: SmallLevel, r: RoleSmall, nr: NarrowRatio) -> int {
  let s1: StatVal = StatVal.widen(m)
  let s2: StatVal = StatVal.widen(hp)
  let s3: StatVal = StatVal.widen(lvl)
  let s4: StatVal = StatVal.widen(s1)
  let _r: RoleAll = RoleAll.widen(r)
  let _u: UnitRatio = UnitRatio.widen(nr)
  let sum = s1 + s2 + s3 + s4
  let _called = addStats(s1, s2)
  return sum
}
`
	cp, codes := checkWidenSrc(t, src)
	if len(codes) > 0 {
		t.Fatalf("expected valid explicit widen to pass checking, got %v", codes)
	}
	if len(cp.TypeWidens) != 6 {
		t.Fatalf("expected 6 recorded TypeWidens, got %d", len(cp.TypeWidens))
	}
	for _, op := range cp.CheckedOps {
		if op.Status != "PROVED" {
			t.Fatalf("expected all arithmetic ops with widened constrained types to stay PROVED (no runtime_checked increase), got %+v", op)
		}
	}
}

func TestIssue26ExplicitWidenRejectsUnsafeConversions(t *testing.T) {
	cases := []struct {
		name string
		src  string
	}{
		{
			name: "narrowing_int_range",
			src: `
type Meter = int where 0..100
type StatVal = int where 0..999
fn bad(s: StatVal) -> Meter { return Meter.widen(s) }
`,
		},
		{
			name: "overlapping_but_not_subset_int_range",
			src: `
type A = int where 0..100
type B = int where 50..200
fn bad(a: A) -> B { return B.widen(a) }
`,
		},
		{
			name: "raw_primitive_int",
			src: `
type StatVal = int where 0..999
fn bad(x: int) -> StatVal { return StatVal.widen(x) }
`,
		},
		{
			name: "different_base_type",
			src: `
type Role = "a" | "b"
type StatVal = int where 0..999
fn bad(r: Role) -> StatVal { return StatVal.widen(r) }
`,
		},
		{
			name: "non_subset_string_union",
			src: `
type A = "viewer" | "guest"
type B = "viewer" | "editor"
fn bad(a: A) -> B { return B.widen(a) }
`,
		},
		{
			name: "overlapping_float_range",
			src: `
type A = float64 where -1.0..0.5
type B = float64 where 0.0..1.0
fn bad(a: A) -> B { return B.widen(a) }
`,
		},
		{
			name: "general_string_constraint_rejected_conservatively",
			src: `
type ShortName = string where nonempty, len(1..10)
type LongName = string where nonempty, len(1..20)
fn bad(s: ShortName) -> LongName { return LongName.widen(s) }
`,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, codes := checkWidenSrc(t, tc.src)
			var sawUnsafe bool
			for _, c := range codes {
				if strings.HasPrefix(c, "E_WIDEN_UNSAFE:") {
					sawUnsafe = true
					break
				}
			}
			if !sawUnsafe {
				t.Fatalf("expected E_WIDEN_UNSAFE for %s, got %v", tc.name, codes)
			}
		})
	}
}
