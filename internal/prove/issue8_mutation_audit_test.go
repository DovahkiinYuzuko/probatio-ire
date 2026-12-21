package prove

import (
	"context"
	"testing"

	"probatio-ire/internal/driver"
)

func TestIssue8DummyIfAndDeadErrEmptyGate(t *testing.T) {
	src := `
tag Approved

flow dummyIf(x: int) -> Result<Unit, Error> produces Approved {
  if x > 0 {
    let _ = 1
  }
  return Ok(unit())
}

flow bothOk(x: int) -> Result<Unit, Error> produces Approved {
  if x > 0 {
    return Ok(unit())
  }
  return Ok(unit())
}

flow deadErrFalse(x: int) -> Result<Unit, Error> produces Approved {
  if false {
    return Err(error("never"))
  }
  return Ok(unit())
}

flow deadErrSelfNe(x: int) -> Result<Unit, Error> produces Approved {
  if x != x {
    return Err(error("never"))
  }
  return Ok(unit())
}
`
	cp := checkProveSource(t, src, true)
	rep := RunAuditGaps(context.Background(), "dummy_gates.ire", cp, AuditGapsOptions{})

	for _, sym := range []string{"dummyIf", "bothOk", "deadErrFalse", "deadErrSelfNe"} {
		found := false
		for _, f := range rep.Findings {
			if f.Code == "EMPTY_GATE" && f.Symbol == sym {
				found = true
				if f.Severity != "HIGH" {
					t.Errorf("%s: expected EMPTY_GATE severity HIGH, got %s (%s)", sym, f.Severity, f.Message)
				}
			}
		}
		if !found {
			t.Errorf("%s: expected HIGH EMPTY_GATE, got findings=%+v", sym, rep.Findings)
		}
	}
}

func TestIssue8ProvesMutationSurvivedGateAndRitualTag(t *testing.T) {
	src := `
tag Pos(x: int) proves (x > 0)
tag UnboundRitual(x: int)

flow gateWithUselessIf(x: int) -> Result<Unit, Error> produces Pos(x) {
  if x == 42 {
    let _ = 1
  }
  if x <= 0 {
    return Err(error("must be positive"))
  }
  return Ok(unit())
}

flow ritualOnly(x: int) -> Result<Unit, Error> produces UnboundRitual(x) {
  if x <= 0 {
    return Err(error("must be positive"))
  }
  return Ok(unit())
}
`
	cp := checkProveSource(t, src, true)
	rep := RunAuditGaps(context.Background(), "mutation.ire", cp, AuditGapsOptions{})

	// Useless `if x == 42` inside proves-bearing gate must be caught as HIGH MUTATION_SURVIVED_GATE.
	foundMut := false
	for _, f := range rep.Findings {
		if f.Code == "MUTATION_SURVIVED_GATE" && f.Symbol == "gateWithUselessIf" {
			foundMut = true
			if f.Severity != "HIGH" {
				t.Errorf("expected MUTATION_SURVIVED_GATE severity HIGH, got %s", f.Severity)
			}
		}
	}
	if !foundMut {
		t.Fatalf("expected HIGH MUTATION_SURVIVED_GATE for gateWithUselessIf, got findings=%+v", rep.Findings)
	}

	// Real rejection gate with no `proves` predicate must be MEDIUM RITUAL_TAG (NOT EMPTY_GATE).
	foundRitual := false
	for _, f := range rep.Findings {
		if f.Code == "EMPTY_GATE" && f.Symbol == "ritualOnly" {
			t.Errorf("ritualOnly has real Err branch; should not be EMPTY_GATE: %+v", f)
		}
		if f.Code == "RITUAL_TAG" && f.Symbol == "ritualOnly" {
			foundRitual = true
			if f.Severity != "MEDIUM" {
				t.Errorf("expected RITUAL_TAG severity MEDIUM, got %s", f.Severity)
			}
		}
	}
	if !foundRitual {
		t.Fatalf("expected MEDIUM RITUAL_TAG for ritualOnly, got findings=%+v", rep.Findings)
	}
}

func TestIssue8UnprotectedEffectfulExternCalls(t *testing.T) {
	src := `
tag Approved

extern fn os.Remove(path: string) -> Result<Unit, Error> as removeFile
extern pure fn strings.TrimSpace(s: string) -> string as trim

flow approve() -> Result<Unit, Error> produces Approved {
  if true {
    return Ok(unit())
  }
  return Err(error("unused"))
}

flow directUnsafe(p: string) -> Result<Unit, Error> {
  removeFile(p)?
  return Ok(unit())
}

flow transitiveUnsafe(p: string) -> Result<Unit, Error> {
  directUnsafe(p)?
  return Ok(unit())
}

flow guardedSafe(p: string) -> Result<Unit, Error> requires Approved {
  removeFile(p)?
  return Ok(unit())
}

flow pureOnly(s: string) -> string {
  return trim(s)
}

flow main(p: string) -> Result<Unit, Error> {
  approve()?
  guardedSafe(p)?
  return Ok(unit())
}
`
	cp := checkProveSource(t, src, true)
	rep := RunAuditGaps(context.Background(), "extern.ire", cp, AuditGapsOptions{})

	var directSev, transSev string
	for _, f := range rep.Findings {
		if f.Code == "UNPROTECTED_EXTERN_CALL" {
			switch f.Symbol {
			case "directUnsafe":
				directSev = f.Severity
			case "transitiveUnsafe":
				transSev = f.Severity
			case "guardedSafe", "pureOnly", "main":
				t.Errorf("unexpected UNPROTECTED_EXTERN_CALL on %s: %+v", f.Symbol, f)
			}
		}
	}
	if directSev != "HIGH" {
		t.Fatalf("expected directUnsafe UNPROTECTED_EXTERN_CALL=HIGH, got %q (findings=%+v)", directSev, rep.Findings)
	}
	if transSev != "MEDIUM" {
		t.Fatalf("expected transitiveUnsafe UNPROTECTED_EXTERN_CALL=MEDIUM, got %q (findings=%+v)", transSev, rep.Findings)
	}
}

func TestIssue8ReleaseGateHasNoFalseEmptyGateOrMutation(t *testing.T) {
	cp, ds := driver.Check("../../examples/release_gate")
	if len(ds) > 0 {
		t.Fatalf("release_gate check failed: %v", ds)
	}
	rep := RunAuditGaps(context.Background(), "examples/release_gate", cp, AuditGapsOptions{})
	for _, f := range rep.Findings {
		if f.Code == "EMPTY_GATE" || f.Code == "MUTATION_SURVIVED_GATE" {
			t.Fatalf("unexpected %s on examples/release_gate: %+v", f.Code, f)
		}
	}
}
