package prove_test

import (
	"context"
	"encoding/json"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/prove"
)

func parseAndCheckForProve(t *testing.T, src string) *checker.CheckedProgram {
	t.Helper()
	f, pdiags := parser.ParseSource("test.ire", src)
	prog := &ast.Program{Files: []*ast.File{f}}
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(prog)
	for _, d := range cdiags {
		switch d.Code {
		case "E_FLOW_ORDER", "E_TAG_CONSUMED", "E_TAG_CONSUMED_IN_LOOP", "E_OVERFLOW", "E_DIV_ZERO", "E_UNREACHABLE":
		default:
			t.Fatalf("unexpected check error: %v", d)
		}
	}
	if cp == nil {
		t.Fatal("checker returned nil CheckedProgram")
	}
	return cp
}

func hasFinding(rep prove.Report, code string) bool {
	for _, f := range rep.Findings {
		if f.Code == code {
			return true
		}
	}
	return false
}

func TestCFGMatchExprDetectsBypassAndDoubleConsume(t *testing.T) {
	// 1. GATE_BYPASS hidden inside a match block arm.
	bypassSrc := `
tag Ready
type Mode = "a" | "b"

flow prep() -> Result<Unit, Error> produces Ready {
  return Ok(Unit)
}

flow act() -> Result<Unit, Error> requires Ready {
  return Ok(Unit)
}

flow run(m: Mode) -> Result<Unit, Error> {
  match m {
    "a" => {
      prep()?
      act()?
    }
    "b" => {
      act()?
    }
  }
  return Ok(Unit)
}
`
	cp := parseAndCheckForProve(t, bypassSrc)
	rep := prove.Run(context.Background(), "bypass.ire", cp, prove.Options{})
	if !hasFinding(rep, "GATE_BYPASS") {
		t.Fatalf("expected GATE_BYPASS inside match arm, got: %+v", rep.Findings)
	}

	// 2. GATE_BYPASS hidden inside a match expression arm.
	exprBypassSrc := `
tag Ready
type Mode = "a" | "b"

flow prep() -> Result<Unit, Error> produces Ready {
  return Ok(Unit)
}

flow act() -> Result<Unit, Error> requires Ready {
  return Ok(Unit)
}

flow run(m: Mode) -> Result<Unit, Error> {
  let _r = match m {
    "a" => prep(),
    "b" => act(),
  }
  return Ok(Unit)
}
`
	cpExpr := parseAndCheckForProve(t, exprBypassSrc)
	repExpr := prove.Run(context.Background(), "expr_bypass.ire", cpExpr, prove.Options{})
	if !hasFinding(repExpr, "GATE_BYPASS") {
		t.Fatalf("expected GATE_BYPASS inside match expr arm, got: %+v", repExpr.Findings)
	}

	// 3. DOUBLE_CONSUME when one match arm consumes a tag and code after match consumes it again.
	dblSrc := `
tag Ticket
type Mode = "a" | "b"

flow mint() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() -> Result<Unit, Error> consumes Ticket {
  return Ok(Unit)
}

flow run(m: Mode) -> Result<Unit, Error> {
  mint()?
  match m {
    "a" => {
      spend()?
    }
    "b" => {
    }
  }
  spend()?
  return Ok(Unit)
}
`
	cpDbl := parseAndCheckForProve(t, dblSrc)
	repDbl := prove.Run(context.Background(), "dbl.ire", cpDbl, prove.Options{})
	if !hasFinding(repDbl, "DOUBLE_CONSUME") {
		t.Fatalf("expected DOUBLE_CONSUME across match exit join, got: %+v", repDbl.Findings)
	}

	// 4. Exhaustive returning match leaves no live tail (no spurious DOUBLE_CONSUME).
	retAllSrc := `
tag Ticket
type Mode = "a" | "b"

flow mint() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() -> Result<Unit, Error> consumes Ticket {
  return Ok(Unit)
}

flow run(m: Mode) -> Result<Unit, Error> {
  mint()?
  match m {
    "a" => {
      spend()?
      return Ok(Unit)
    }
    "b" => {
      spend()?
      return Ok(Unit)
    }
  }
  spend()?
  return Ok(Unit)
}
`
	cpRet := parseAndCheckForProve(t, retAllSrc)
	repRet := prove.Run(context.Background(), "retall.ire", cpRet, prove.Options{})
	if hasFinding(repRet, "DOUBLE_CONSUME") || hasFinding(repRet, "GATE_BYPASS") {
		t.Fatalf("unexpected finding after all-returning match: %+v", repRet.Findings)
	}
}

func TestCFGBranchStmtContinueAndBreak(t *testing.T) {
	// continue skips mint(), causing DOUBLE_CONSUME on the next loop iteration.
	contSrc := `
tag Ticket

flow mint() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() -> Result<Unit, Error> consumes Ticket {
  return Ok(Unit)
}

flow run(skip: bool) -> Result<Unit, Error> {
  mint()?
  var i = 0
  while i < 3 {
    i = i + 1
    spend()?
    if skip {
      continue
    }
    mint()?
  }
  return Ok(Unit)
}
`
	cpCont := parseAndCheckForProve(t, contSrc)
	repCont := prove.Run(context.Background(), "cont.ire", cpCont, prove.Options{})
	if !hasFinding(repCont, "DOUBLE_CONSUME") {
		t.Fatalf("expected DOUBLE_CONSUME via continue back-edge, got: %+v", repCont.Findings)
	}

	// break exits loop after spend(), skipping mint(), before post-loop spend().
	brkSrc := `
tag Ticket

flow mint() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() -> Result<Unit, Error> consumes Ticket {
  return Ok(Unit)
}

flow run(stop: bool) -> Result<Unit, Error> {
  mint()?
  var i = 0
  while i < 3 {
    i = i + 1
    spend()?
    if stop {
      break
    }
    mint()?
  }
  spend()?
  return Ok(Unit)
}
`
	cpBrk := parseAndCheckForProve(t, brkSrc)
	repBrk := prove.Run(context.Background(), "brk.ire", cpBrk, prove.Options{})
	if !hasFinding(repBrk, "DOUBLE_CONSUME") {
		t.Fatalf("expected DOUBLE_CONSUME via break exit-edge, got: %+v", repBrk.Findings)
	}
}

func TestSynthesizeShortestPlanAndFormats(t *testing.T) {
	// Writing Config.v in stepB invalidates CheckedA, so shortest plan to deploy
	// must run stepB first, then checkA, then deploy (3 steps instead of checkA->stepB->checkA->deploy).
	src := `
schema Config @ "cfg.json" {
  v: int
  ok: bool
}

tag CheckedA
tag UpdatedB
tag Deployed

flow checkA() -> Result<Unit, Error> read Config.v produces CheckedA {
  let _v = Config.v.get()?
  return Ok(Unit)
}

flow stepB() -> Result<Unit, Error> write Config.v produces UpdatedB {
  emit Config.v.set(1)
  return Ok(Unit)
}

flow deploy() -> Result<Unit, Error> requires CheckedA consumes UpdatedB produces Deployed {
  return Ok(Unit)
}
`
	cp := parseAndCheckForProve(t, src)
	res := prove.Synthesize(cp, "deploy", nil, prove.Options{})
	if !res.Reachable || res.GoalKind != "flow" {
		t.Fatalf("expected reachable flow goal, got: %+v", res)
	}
	if len(res.Steps) != 3 {
		t.Fatalf("expected shortest 3-step plan, got %d: %+v", len(res.Steps), res.Steps)
	}
	gotOrder := []string{res.Steps[0].Flow, res.Steps[1].Flow, res.Steps[2].Flow}
	wantOrder := []string{"stepB", "checkA", "deploy"}
	for i := range wantOrder {
		if gotOrder[i] != wantOrder[i] {
			t.Fatalf("step[%d]: got %s, want %s (full: %v)", i, gotOrder[i], wantOrder[i], gotOrder)
		}
	}

	// Goal by tag starting from UpdatedB needs only checkA -> deploy (2 steps).
	tagRes := prove.Synthesize(cp, "Deployed", []string{"UpdatedB"}, prove.Options{})
	if !tagRes.Reachable || tagRes.GoalKind != "tag" || len(tagRes.Steps) != 2 {
		t.Fatalf("expected 2-step tag synthesis from UpdatedB, got: %+v", tagRes)
	}

	// Already satisfied tag goal.
	already := prove.Synthesize(cp, "CheckedA", []string{"CheckedA"}, prove.Options{})
	if !already.Reachable || !already.AlreadySatisfied || len(already.Steps) != 0 {
		t.Fatalf("expected already_satisfied, got: %+v", already)
	}

	// Unknown goal and unknown initial tag must report errors.
	if unk := prove.Synthesize(cp, "NoSuchGoal", nil, prove.Options{}); unk.Reachable || unk.Error == "" {
		t.Fatalf("expected error for unknown goal, got: %+v", unk)
	}
	if badFrom := prove.Synthesize(cp, "deploy", []string{"GhostTag"}, prove.Options{}); badFrom.Reachable || badFrom.Error == "" {
		t.Fatalf("expected error for unknown --from tag, got: %+v", badFrom)
	}

	// Verify all four output formats.
	for _, f := range []string{"text", "json", "ire", "mermaid"} {
		out, err := prove.FormatSynth(cp, res, f)
		if err != nil {
			t.Fatalf("FormatSynth(%s) error: %v", f, err)
		}
		switch f {
		case "text":
			if !strings.Contains(out, "REACHABLE") || !strings.Contains(out, "stepB") {
				t.Fatalf("unexpected text output: %s", out)
			}
		case "json":
			var parsed prove.SynthResult
			if err := json.Unmarshal([]byte(out), &parsed); err != nil || !parsed.Reachable {
				t.Fatalf("invalid json output: err=%v out=%s", err, out)
			}
		case "ire":
			if !strings.Contains(out, "flow plan_deploy()") || !strings.Contains(out, "stepB()?") {
				t.Fatalf("unexpected ire output: %s", out)
			}
		case "mermaid":
			if !strings.HasPrefix(out, "flowchart LR") || !strings.Contains(out, "deploy()") {
				t.Fatalf("unexpected mermaid output: %s", out)
			}
		}
	}
}

func TestProveForbidAndGoalOption(t *testing.T) {
	src := `
tag A
tag B
tag C

flow makeA() -> Result<Unit, Error> produces A {
  return Ok(Unit)
}

flow moveAToB() -> Result<Unit, Error> consumes A produces B {
  return Ok(Unit)
}

flow makeC() -> Result<Unit, Error> produces C {
  return Ok(Unit)
}
`
	cp := parseAndCheckForProve(t, src)

	// A and B CAN co-exist (makeA -> moveAToB -> makeA).
	repFail := prove.Run(context.Background(), "forbid.ire", cp, prove.Options{
		Forbid: [][]string{{"A", "B"}},
		Goal:   "moveAToB",
	})
	if repFail.Verdict != "FAIL" || !hasFinding(repFail, "FORBIDDEN_STATE") {
		t.Fatalf("expected FAIL/FORBIDDEN_STATE for (A,B), got verdict=%s findings=%+v", repFail.Verdict, repFail.Findings)
	}
	if repFail.GoalPlan == nil || !repFail.GoalPlan.Reachable || len(repFail.GoalPlan.Steps) != 2 {
		t.Fatalf("expected 2-step goal plan for moveAToB, got: %+v", repFail.GoalPlan)
	}

	// Mutually exclusive tags via write invalidation: A and B cannot hold simultaneously
	// when makeA requires nothing and writes S while makeB writes S.
	mutexSrc := `
schema Lock @ "lock.json" {
  owner: string
}

tag HeldA
tag HeldB

flow takeA() -> Result<Unit, Error> read Lock.owner write Lock.owner produces HeldA {
  let _o = Lock.owner.get()?
  emit Lock.owner.set("a")
  return Ok(Unit)
}

flow takeB() -> Result<Unit, Error> read Lock.owner write Lock.owner produces HeldB {
  let _o = Lock.owner.get()?
  emit Lock.owner.set("b")
  return Ok(Unit)
}
`
	cpMutex := parseAndCheckForProve(t, mutexSrc)
	repPass := prove.Run(context.Background(), "mutex.ire", cpMutex, prove.Options{
		Forbid: [][]string{{"HeldA", "HeldB"}},
	})
	if repPass.Verdict != "PASS" {
		t.Fatalf("expected PASS for mutually exclusive (HeldA,HeldB), got %s: %+v", repPass.Verdict, repPass.Findings)
	}

	// Undeclared tag in --forbid must FAIL instead of silently passing.
	repUnk := prove.Run(context.Background(), "mutex.ire", cpMutex, prove.Options{
		Forbid: [][]string{{"HeldA", "TypoTag"}},
	})
	if repUnk.Verdict != "FAIL" || !hasFinding(repUnk, "UNKNOWN_FORBID_TAG") {
		t.Fatalf("expected FAIL/UNKNOWN_FORBID_TAG, got %s: %+v", repUnk.Verdict, repUnk.Findings)
	}
}

func TestFormatSynthIREIncludesCapsAndUnit(t *testing.T) {
	src := `
schema Flags @ "flags.json" {
  freeze: bool
  note: string
}
tag Checked

flow checkGate() -> Result<Unit, Error>
  read Flags.freeze
  produces Checked
{
  return Ok(unit())
}

flow finish() -> Result<Unit, Error>
  write Flags.note
  requires Checked
{
  emit Flags.note.set("done")
  return Ok(unit())
}
`
	cp := parseAndCheckForProve(t, src)
	res := prove.Synthesize(cp, "finish", nil, prove.Options{})
	out, err := prove.FormatSynth(cp, res, "ire")
	if err != nil {
		t.Fatalf("FormatSynth(ire) failed: %v", err)
	}
	for _, want := range []string{"read Flags.freeze", "write Flags.note", "return Ok(unit())"} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected synthesized ire to contain %q, got:\n%s", want, out)
		}
	}
}
