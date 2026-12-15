package prove_test

import (
	"context"
	"testing"

	"probatio-ire/internal/prove"
)

func TestIssue3GlobalBFSDepth1DeadlockAndTerminal(t *testing.T) {
	baseSrc := `
tag Start
tag Done

flow begin() -> Result<Unit, Error> produces Start {
  return Ok(unit())
}

flow finish() -> Result<Unit, Error> consumes Start produces Done {
  return Ok(unit())
}
`
	cp := parseAndCheckForProve(t, baseSrc)
	rep := prove.Run(context.Background(), "dead_depth2.ire", cp, prove.Options{})
	if rep.ModelCheck.DeadlockStateCount != 1 || rep.TerminalStates != 0 {
		t.Fatalf("expected deadlocks=1 terminal=0, got deadlocks=%d terminal=%d (findings=%+v)",
			rep.ModelCheck.DeadlockStateCount, rep.TerminalStates, rep.Findings)
	}
	var dl *prove.Finding
	for i := range rep.Findings {
		if rep.Findings[i].Code == "DEADLOCK_STATE" {
			dl = &rep.Findings[i]
			break
		}
	}
	if dl == nil || dl.Subject != "{Done}" || len(dl.Trace) != 2 {
		t.Fatalf("expected DEADLOCK_STATE on {Done} with 2-step trace, got %+v", dl)
	}

	termSrc := "terminal Done\n" + baseSrc
	cpTerm := parseAndCheckForProve(t, termSrc)
	repTerm := prove.Run(context.Background(), "term_depth2.ire", cpTerm, prove.Options{})
	if repTerm.Verdict != "PASS" || repTerm.ModelCheck.DeadlockStateCount != 0 || repTerm.TerminalStates != 1 {
		t.Fatalf("expected PASS with terminal_states=1 deadlocks=0, got verdict=%s deadlocks=%d terminal=%d findings=%+v",
			repTerm.Verdict, repTerm.ModelCheck.DeadlockStateCount, repTerm.TerminalStates, repTerm.Findings)
	}
}

func TestIssue3DelayedTagsAndWriteInvalidation(t *testing.T) {
	header := `
schema Flags @ "flags.json" {
  freeze: bool
}
tag GateChecked

flow checkGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateChecked
{
  let _ = Flags.freeze.get()?
  return Ok(unit())
}

flow useGate() -> Result<Unit, Error>
  requires GateChecked
{
  return Ok(unit())
}

flow flipFreeze() -> Result<Unit, Error>
  write Flags.freeze
{
  emit Flags.freeze.set(true)
  return Ok(unit())
}
`
	validFlows := []struct {
		name string
		body string
	}{
		{
			name: "match_direct_call_ok",
			body: `
flow run() -> Result<Unit, Error> read Flags.freeze {
  match checkGate() {
    Ok(_) => {
      useGate()?
    }
    Err(e) => {
      return Err(e)
    }
  }
  return Ok(unit())
}
`,
		},
		{
			name: "let_then_try",
			body: `
flow run() -> Result<Unit, Error> read Flags.freeze {
  let r = checkGate()
  r?
  useGate()?
  return Ok(unit())
}
`,
		},
		{
			name: "let_then_match_ok",
			body: `
flow run() -> Result<Unit, Error> read Flags.freeze {
  let r = checkGate()
  match r {
    Ok(_) => {
      useGate()?
    }
    Err(e) => {
      return Err(e)
    }
  }
  return Ok(unit())
}
`,
		},
	}

	for _, tc := range validFlows {
		t.Run(tc.name, func(t *testing.T) {
			cp := parseAndCheckForProve(t, header+tc.body)
			rep := prove.Run(context.Background(), tc.name+".ire", cp, prove.Options{})
			if hasFinding(rep, "GATE_BYPASS") || hasFinding(rep, "DOUBLE_CONSUME") {
				t.Fatalf("unexpected false GATE_BYPASS/DOUBLE_CONSUME in %s: %+v", tc.name, rep.Findings)
			}
		})
	}

	// Intervening write invalidates pending tag before `r?`.
	staleSrc := header + `
flow runStale() -> Result<Unit, Error> read Flags.freeze write Flags.freeze {
  let r = checkGate()
  flipFreeze()?
  r?
  useGate()?
  return Ok(unit())
}
`
	cpStale := parseAndCheckForProve(t, staleSrc)
	repStale := prove.Run(context.Background(), "stale_pending.ire", cpStale, prove.Options{})
	if !hasFinding(repStale, "GATE_BYPASS") {
		t.Fatalf("expected GATE_BYPASS after intervening write invalidated pending tag, got %+v", repStale.Findings)
	}
}

func TestIssue3LoopMatchBindingKilledAcrossIterations(t *testing.T) {
	src := `
tag Verified(id: int)

fn nextItem(i: int) -> int? {
  if i < 2 {
    return Some(i)
  }
  return None
}

flow verify(id: int) -> Result<Unit, Error> produces Verified(id) {
  return Ok(unit())
}

flow useVerified(id: int) -> Result<Unit, Error> requires Verified(id) {
  return Ok(unit())
}

flow run() -> Result<Unit, Error> {
  var i: int = 0
  while i < 2 {
    match nextItem(i) {
      Some(id) => {
        if i == 0 {
          verify(id)?
        }
        useVerified(id)?
      }
      None => {
      }
    }
    i = i + 1
  }
  return Ok(unit())
}
`
	cp := parseAndCheckForProve(t, src)
	rep := prove.Run(context.Background(), "loop_match_kill.ire", cp, prove.Options{})
	if !hasFinding(rep, "GATE_BYPASS") {
		t.Fatalf("expected GATE_BYPASS when loop match binding is not re-verified on 2nd iteration, got %+v", rep.Findings)
	}
}
