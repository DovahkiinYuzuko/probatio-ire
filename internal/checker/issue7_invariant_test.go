package checker_test

import (
	"reflect"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func checkInlineSrc(t *testing.T, src string) (*checker.CheckedProgram, []string) {
	t.Helper()
	f, pds := parser.ParseSource("test.ire", src)
	var errs []string
	for _, d := range pds {
		errs = append(errs, d.Code+": "+d.Message)
	}
	if len(errs) > 0 {
		return nil, errs
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	for _, d := range cds {
		errs = append(errs, d.Code+": "+d.Message)
	}
	return cp, errs
}

func TestIssue7TwoStateInvariantParseAndCheck(t *testing.T) {
	validSrc := `
const MAX_STEP = 25
const ENV_PROD = "prod"
const RATIO_LIMIT = 0.5
const ALLOW_ZERO = true

schema Flags @ "flags.json" {
  killswitch.payments: bool
  rollout.new_checkout: int
  ratio: float64
  note: string?
}

schema Service @ "service.json" {
  env: string
}

invariant KillSwitchStopsRollout (
  new(Flags.killswitch.payments) => new(Flags.rollout.new_checkout) == 0
)

invariant ProdBoundedStep (
  (new(Service.env) == ENV_PROD) => (new(Flags.rollout.new_checkout) <= old(Flags.rollout.new_checkout) + MAX_STEP)
)

invariant NoteOptionalCheck (
  old(Flags.note) == None || new(Flags.note) != null
)

invariant ArithAndUnaryCheck (
  (!old(Flags.killswitch.payments) && ALLOW_ZERO) =>
    (((new(Flags.rollout.new_checkout) + 1) % 1 == 0) &&
     (-old(Flags.rollout.new_checkout) <= 0) &&
     (new(Flags.rollout.new_checkout) - old(Flags.rollout.new_checkout) >= -10) &&
     (new(Flags.ratio) * 2.0 / 2.0 <= RATIO_LIMIT + 1.0))
)

invariant ImpliesParens (
  (old(Flags.killswitch.payments) => new(Flags.killswitch.payments)) => (new(Flags.rollout.new_checkout) == 0)
)

flow main() -> Result<Unit, Error> {
  return Ok(unit())
}
`
	cp, errs := checkInlineSrc(t, validSrc)
	if len(errs) > 0 {
		t.Fatalf("expected valid invariants to check cleanly, got errors:\n%s", strings.Join(errs, "\n"))
	}
	if len(cp.InvariantOrder) != 5 {
		t.Fatalf("InvariantOrder = %v, want 5 invariants", cp.InvariantOrder)
	}
	if invP := cp.Invariants["ImpliesParens"]; invP == nil || !strings.HasPrefix(invP.ExprText, "(old(Flags.killswitch.payments) => new(Flags.killswitch.payments)) =>") {
		t.Fatalf("expected left-nested implication parentheses preserved, got %+v", invP)
	}
	inv1 := cp.Invariants["KillSwitchStopsRollout"]
	if inv1 == nil || !reflect.DeepEqual(inv1.Schemas, []string{"Flags"}) {
		t.Fatalf("unexpected KillSwitchStopsRollout info: %+v", inv1)
	}
	inv2 := cp.Invariants["ProdBoundedStep"]
	if inv2 == nil || !strings.Contains(inv2.ExprText, "+ 25") || !reflect.DeepEqual(inv2.Schemas, []string{"Flags", "Service"}) {
		t.Fatalf("expected MAX_STEP inlined to 25 and schemas [Flags Service], got %+v", inv2)
	}
	inv3 := cp.Invariants["NoteOptionalCheck"]
	if inv3 == nil || strings.Contains(inv3.ExprText, "None") || !strings.Contains(inv3.ExprText, "null") {
		t.Fatalf("expected None normalized to null in ExprText, got %+v", inv3)
	}

	invalidCases := []struct {
		name     string
		wantCode string
		src      string
	}{
		{
			name:     "bare_schema_field_without_old_new",
			wantCode: "E_INVARIANT_EXPR",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (Flags.freeze == false)
`,
		},
		{
			name:     "non_bool_invariant",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { rollout: int }
invariant Bad (new(Flags.rollout) + 1)
`,
		},
		{
			name:     "unknown_schema_field",
			wantCode: "E_UNKNOWN_FIELD",
			src: `
schema Flags @ "flags.json" { rollout: int }
invariant Bad (new(Flags.nope) == 0)
`,
		},
		{
			name:     "duplicate_invariant_name",
			wantCode: "E_REDECL",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Dup (new(Flags.freeze) == false)
invariant Dup (old(Flags.freeze) == false)
`,
		},
		{
			name:     "old_wrong_arity",
			wantCode: "E_INVARIANT_EXPR",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (old(Flags.freeze, Flags.freeze) == false)
`,
		},
		{
			name:     "old_non_field_arg",
			wantCode: "E_INVARIANT_EXPR",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (old(1) == 1)
`,
		},
		{
			name:     "unknown_schema",
			wantCode: "E_UNKNOWN_SCHEMA",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (new(NoSuch.freeze) == false)
`,
		},
		{
			name:     "arbitrary_call_disallowed",
			wantCode: "E_INVARIANT_EXPR",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (foo(Flags.freeze) == false)
`,
		},
		{
			name:     "unknown_ident_disallowed",
			wantCode: "E_INVARIANT_EXPR",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (new(Flags.freeze) == UNKNOWN_CONST)
`,
		},
		{
			name:     "unary_not_non_bool",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { rollout: int }
invariant Bad (!new(Flags.rollout))
`,
		},
		{
			name:     "unary_neg_non_numeric",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (-new(Flags.freeze) == 0)
`,
		},
		{
			name:     "logical_non_bool",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { rollout: int }
invariant Bad (new(Flags.rollout) => true)
`,
		},
		{
			name:     "arith_non_numeric",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { freeze: bool }
invariant Bad (new(Flags.freeze) + 1 == 1)
`,
		},
		{
			name:     "mod_on_float",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { ratio: float64 }
invariant Bad (new(Flags.ratio) % 2 == 0)
`,
		},
		{
			name:     "order_type_mismatch",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { rollout: int; env: string }
invariant Bad (new(Flags.rollout) < new(Flags.env))
`,
		},
		{
			name:     "eq_type_mismatch",
			wantCode: "E_INVARIANT_TYPE",
			src: `
schema Flags @ "flags.json" { rollout: int; freeze: bool }
invariant Bad (new(Flags.rollout) == new(Flags.freeze))
`,
		},
	}
	for _, tc := range invalidCases {
		t.Run(tc.name, func(t *testing.T) {
			_, errs := checkInlineSrc(t, tc.src)
			if len(errs) == 0 {
				t.Fatalf("expected error %s, got none", tc.wantCode)
			}
			joined := strings.Join(errs, "\n")
			if !strings.Contains(joined, tc.wantCode) {
				t.Fatalf("expected diagnostic %s, got:\n%s", tc.wantCode, joined)
			}
		})
	}
}
