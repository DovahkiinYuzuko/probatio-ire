package prove_test

import (
	"context"
	"encoding/json"
	"strings"
	"testing"

	"probatio-ire/internal/prove"
	"probatio-ire/internal/testutil"
)

func TestProveReportIncludesCheckedAndNotCheckedScope(t *testing.T) {
	t.Run("always_err_flow_pass_clearly_states_runtime_ok_not_checked", func(t *testing.T) {
		src := `
tag Ready

flow impossible() -> Result<Unit, Error> produces Ready {
  return Err(error("always fails"))
}

flow useReady() -> Result<Unit, Error> requires Ready {
  return Ok(unit())
}
`
		cp, diags := parseAndCheck(t, src)
		if len(diags) > 0 {
			t.Fatalf("unexpected check diagnostics: %v", diags)
		}
		rep := prove.Run(context.Background(), "always_err.ire", cp, prove.Options{})
		if rep.Verdict != "PASS" {
			t.Fatalf("expected PASS for declared tag order, got %q (%+v)", rep.Verdict, rep.Findings)
		}
		if len(rep.Scope.Checked) == 0 || len(rep.Scope.NotChecked) == 0 {
			t.Fatalf("expected non-empty Scope checked/not_checked, got %+v", rep.Scope)
		}

		txt := prove.FormatText(rep)
		if !strings.Contains(txt, "  checked: declared tag order, affine consumption, and reachability (model-check); int64 interval arithmetic\n") {
			t.Fatalf("missing expected checked line in FormatText:\n%s", txt)
		}
		if !strings.Contains(txt, "  not-checked: whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok); external SMT solver checks (--solver not set)\n") {
			t.Fatalf("missing expected not-checked line in FormatText:\n%s", txt)
		}

		raw, err := json.Marshal(rep)
		if err != nil {
			t.Fatalf("json.Marshal(rep) failed: %v", err)
		}
		var decoded struct {
			Scope struct {
				Checked    []string `json:"checked"`
				NotChecked []string `json:"not_checked"`
			} `json:"scope"`
		}
		if err := json.Unmarshal(raw, &decoded); err != nil {
			t.Fatalf("json.Unmarshal failed: %v", err)
		}
		if len(decoded.Scope.Checked) != len(rep.Scope.Checked) || len(decoded.Scope.NotChecked) != len(rep.Scope.NotChecked) {
			t.Fatalf("JSON scope mismatch: got %+v, want %+v", decoded.Scope, rep.Scope)
		}
	})

	t.Run("tag_proves_and_optional_solver_reflected_in_scope", func(t *testing.T) {
		src := `
type Pct = int where 0..100
schema Flags @ "flags.json" {
  freeze: bool
}
tag Unfrozen proves (Flags.freeze == false)

fn addPct(a: Pct, b: Pct) -> int {
  return a + b
}

flow checkFreeze() -> Result<Unit, Error>
  read Flags.freeze
  produces Unfrozen
{
  if Flags.freeze.get()? {
    return Err(error("frozen"))
  }
  return Ok(unit())
}
`
		cp, diags := parseAndCheck(t, src)
		if len(diags) > 0 {
			t.Fatalf("unexpected check diagnostics: %v", diags)
		}

		repNoSolver := prove.Run(context.Background(), "tag_proves.ire", cp, prove.Options{})
		txtNoSolver := prove.FormatText(repNoSolver)
		if !strings.Contains(txtNoSolver, "tag proves predicates") {
			t.Fatalf("expected tag proves predicates in checked scope:\n%s", txtNoSolver)
		}
		if !strings.Contains(txtNoSolver, "external SMT solver checks (--solver not set)") {
			t.Fatalf("expected external SMT not-checked notice without solver:\n%s", txtNoSolver)
		}

		z3 := testutil.OptionalZ3(t)
		if z3 != "" {
			repZ3 := prove.Run(context.Background(), "tag_proves.ire", cp, prove.Options{Solver: z3})
			txtZ3 := prove.FormatText(repZ3)
			if !strings.Contains(txtZ3, "SMT pure-function VCs (") {
				t.Fatalf("expected SMT pure-function VCs in checked scope when solver set:\n%s", txtZ3)
			}
			if strings.Contains(txtZ3, "--solver not set") {
				t.Fatalf("did not expect --solver not set when solver is set:\n%s", txtZ3)
			}
			if !strings.Contains(txtZ3, "whether each flow can succeed with Ok at runtime") {
				t.Fatalf("expected runtime Ok caveat to remain in not-checked even with solver:\n%s", txtZ3)
			}
		}
	})
}
