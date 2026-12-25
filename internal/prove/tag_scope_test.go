package prove_test

import (
	"context"
	"strings"
	"testing"

	"probatio-ire/internal/prove"
)

func TestTagScopeGlobalBFSAndDeadlockElimination(t *testing.T) {
	t.Run("unscoped_multi_axis_leaves_phantom_sleeping_snack_deadlock", func(t *testing.T) {
		src := `
tag Ready
tag Awake
tag Sleeping
tag HasSnack
terminal Sleeping

flow initApp() produces Ready {}
flow wake() consumes Ready produces Awake {}
flow grabSnack() requires Awake produces HasSnack {}
flow sleep() consumes Awake produces Sleeping {}
`
		cp := parseAndCheckForProve(t, src)
		rep := prove.Run(context.Background(), "unscoped_axis.ire", cp, prove.Options{})
		if rep.ModelCheck.DeadlockStateCount == 0 {
			t.Fatalf("expected phantom DEADLOCK_STATE for {HasSnack,Sleeping} without scoped under, got %+v", rep)
		}
		var dl *prove.Finding
		for i := range rep.Findings {
			if rep.Findings[i].Code == "DEADLOCK_STATE" {
				dl = &rep.Findings[i]
				break
			}
		}
		if dl == nil || dl.Subject != "{HasSnack,Sleeping}" {
			t.Fatalf("expected DEADLOCK_STATE on {HasSnack,Sleeping}, got %+v", rep.Findings)
		}
		if !strings.Contains(dl.Hint, "scoped under") {
			t.Fatalf("expected multi-tag DEADLOCK_STATE hint to suggest `scoped under`, got %q", dl.Hint)
		}
	})

	t.Run("scoped_under_eliminates_phantom_deadlock_while_keeping_independent_audit_and_true_deadlock", func(t *testing.T) {
		gatedSrc := `
tag Fresh
tag Awake
tag Sleeping
tag HasSnack scoped under Awake
tag SnackWarm scoped under HasSnack
tag AuditLogged
terminal Sleeping
terminal AuditLogged, Sleeping

flow boot() produces Fresh {}
flow wake() consumes Fresh produces Awake {}
flow grabSnack() requires Awake produces HasSnack {}
flow warmSnack() requires HasSnack produces SnackWarm {}
flow writeAudit() requires Awake produces AuditLogged {}
flow sleep() consumes Awake produces Sleeping {}
`
		cp := parseAndCheckForProve(t, gatedSrc)
		rep := prove.Run(context.Background(), "scoped_axis.ire", cp, prove.Options{})
		if rep.ModelCheck.DeadlockStateCount != 0 || rep.TerminalStates != 2 {
			t.Fatalf("expected deadlocks=0 terminal_states=2 ({Sleeping} and {AuditLogged,Sleeping}), got deadlocks=%d terminal=%d findings=%+v",
				rep.ModelCheck.DeadlockStateCount, rep.TerminalStates, rep.Findings)
		}

		// Without `terminal`, true deadlock on {Sleeping} MUST still be detected!
		noTermSrc := strings.ReplaceAll(gatedSrc, "terminal Sleeping\nterminal AuditLogged, Sleeping\n", "")
		cpNoTerm := parseAndCheckForProve(t, noTermSrc)
		repNoTerm := prove.Run(context.Background(), "scoped_no_term.ire", cpNoTerm, prove.Options{})
		if repNoTerm.ModelCheck.DeadlockStateCount == 0 {
			t.Fatalf("expected true DEADLOCK_STATE when terminal is omitted, got %+v", repNoTerm)
		}
		var sawSingleHint bool
		for _, f := range repNoTerm.Findings {
			if f.Code == "DEADLOCK_STATE" && f.Subject == "{Sleeping}" {
				sawSingleHint = true
				if strings.Contains(f.Hint, "scoped under") {
					t.Fatalf("single-tag deadlock hint should not suggest `scoped under`, got %q", f.Hint)
				}
			}
		}
		if !sawSingleHint {
			t.Fatalf("expected DEADLOCK_STATE on {Sleeping}, got %+v", repNoTerm.Findings)
		}
	})

	t.Run("synthesize_respects_scoped_under_cascade", func(t *testing.T) {
		src := `
tag Awake
tag Sleeping
tag HasSnack scoped under Awake

flow wake() produces Awake {}
flow grab() requires Awake produces HasSnack {}
flow sleep() consumes Awake produces Sleeping {}
flow eat() requires Awake consumes HasSnack {}
`
		cp := parseAndCheckForProve(t, src)
		res := prove.Synthesize(cp, "eat", []string{"Awake", "HasSnack"}, prove.Options{})
		if !res.Reachable || len(res.Steps) != 1 || res.Steps[0].Flow != "eat" {
			t.Fatalf("expected direct eat() plan from {Awake,HasSnack}, got %+v", res)
		}
		resForbid := prove.Synthesize(cp, "HasSnack", []string{"Awake", "HasSnack"}, prove.Options{})
		if !resForbid.Reachable || !resForbid.AlreadySatisfied {
			t.Fatalf("expected already satisfied HasSnack, got %+v", resForbid)
		}
		resAfterSleep := prove.Synthesize(cp, "eat", nil, prove.Options{
			Forbid: [][]string{{"Sleeping", "HasSnack"}},
		})
		if !resAfterSleep.Reachable {
			t.Fatalf("expected reachable eat() plan without ever forming {Sleeping,HasSnack}, got %+v", resAfterSleep)
		}
	})

	t.Run("bfs_intra_catches_deferred_reissue_and_consume_cascade", func(t *testing.T) {
		src := `
tag Awake
tag HasSnack scoped under Awake

flow wakeAsync() -> Result<Unit, Error> produces Awake {
  return Ok(unit())
}
flow grab() requires Awake produces HasSnack {}
flow useSnack() requires HasSnack {}
flow run() -> Result<Unit, Error> {
  wakeAsync()?
  grab()
  let r = wakeAsync()
  r?
  useSnack()
  return Ok(unit())
}
`
		cp := parseAndCheckForProve(t, src)
		rep := prove.Run(context.Background(), "intra_reissue.ire", cp, prove.Options{})
		if !hasFinding(rep, "GATE_BYPASS") {
			t.Fatalf("expected intraprocedural GATE_BYPASS after deferred re-issue invalidated HasSnack, got %+v", rep.Findings)
		}
	})

	t.Run("write_invalidation_cascades_in_global_bfs", func(t *testing.T) {
		src := `
schema Flags @ "flags.json" {
  awake: bool
}
tag Ready
tag Awake
tag HasSnack scoped under Awake
terminal Ready

flow boot() produces Ready {}
flow wake() -> Result<Unit, Error> consumes Ready read Flags.awake produces Awake {
  let _ = Flags.awake.get()?
  return Ok(unit())
}
flow grab() requires Awake produces HasSnack {}
flow flip() -> Result<Unit, Error> write Flags.awake {
  emit Flags.awake.set(false)
  return Ok(unit())
}
`
		cp := parseAndCheckForProve(t, src)
		rep := prove.Run(context.Background(), "write_cascade.ire", cp, prove.Options{})
		for _, f := range rep.Findings {
			if f.Code == "DEADLOCK_STATE" && f.Subject == "{HasSnack}" {
				t.Fatalf("unexpected phantom {HasSnack} deadlock after write invalidated Awake: %+v", rep.Findings)
			}
		}
	})
}
