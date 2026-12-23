package prove

import (
	"context"
	"encoding/json"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/testutil"
)

func checkProveSource(t *testing.T, src string, allowCheckErrs bool) *checker.CheckedProgram {
	t.Helper()
	f, pds := parser.ParseSource("audit_test.ire", src)
	if len(pds) > 0 {
		t.Fatalf("parse errors: %v", pds)
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if !allowCheckErrs && len(cds) > 0 {
		t.Fatalf("check errors: %v", cds)
	}
	return cp
}

func hasFinding(findings []Finding, code string, substr string) bool {
	for _, f := range findings {
		if f.Code == code && (substr == "" || strings.Contains(f.Message, substr) || strings.Contains(f.Subject, substr)) {
			return true
		}
	}
	return false
}

func hasGap(findings []GapFinding, code string, sym string) bool {
	for _, f := range findings {
		if f.Code == code && (sym == "" || f.Symbol == sym) {
			return true
		}
	}
	return false
}

// F9 & F16: Bounded intraprocedural BFS reports SEARCH_BOUNDED, and bounded global BFS emits UNVERIFIED (not FAIL) for unreachability.
func TestF9AndF16BoundedSearchSemantics(t *testing.T) {
	cp := checkProveSource(t, `
tag T1
tag T2
tag T3
tag T4

flow s1() -> Result<Unit, Error> produces T1 { return Ok(unit()) }
flow s2() -> Result<Unit, Error> requires T1 produces T2 { return Ok(unit()) }
flow s3() -> Result<Unit, Error> requires T2 produces T3 { return Ok(unit()) }
flow s4() -> Result<Unit, Error> requires T3 produces T4 { return Ok(unit()) }

flow pipeline() -> Result<Unit, Error> {
  s1()?
  s2()?
  s3()?
  s4()?
  return Ok(unit())
}
`, false)

	rep := Run(context.Background(), "bounded.ire", cp, Options{MaxSteps: 2, MaxStates: 100})
	if !rep.ModelCheck.Bounded {
		t.Fatal("expected Bounded=true for MaxSteps=2")
	}
	if !hasFinding(rep.Findings, "SEARCH_BOUNDED", "flow:pipeline") {
		t.Fatalf("expected intraprocedural SEARCH_BOUNDED finding for flow:pipeline, got %+v", rep.Findings)
	}
	for _, f := range rep.Findings {
		if (f.Code == "UNREACHABLE_TAG" || f.Code == "UNREACHABLE_FLOW") && f.Severity != "UNVERIFIED" {
			t.Fatalf("expected bounded %s severity UNVERIFIED, got %s (%s)", f.Code, f.Severity, f.Message)
		}
	}
}

// F10: Per-producer tag provenance avoids over-invalidating tags produced with narrower Reads.
func TestF10PerProducerTagProvenance(t *testing.T) {
	src := `
schema S @ "s.json" {
  session: bool
  billing: bool
}
tag Auth
tag Charged

flow auth_fast() -> Result<Unit, Error> read S.session produces Auth {
  let _ = S.session.get()?
  return Ok(unit())
}
flow auth_strict() -> Result<Unit, Error> read S.billing produces Auth {
  let _ = S.billing.get()?
  return Ok(unit())
}
flow charge() -> Result<Unit, Error> write S.billing produces Charged {
  emit S.billing.set(true)
  return Ok(unit())
}
flow after_both() -> Result<Unit, Error> requires Auth, Charged {
  return Ok(unit())
}
flow ok_caller() -> Result<Unit, Error> read S.session write S.billing {
  auth_fast()?
  charge()?
  after_both()?
  return Ok(unit())
}
flow bad_caller() -> Result<Unit, Error> read S.billing write S.billing {
  auth_strict()?
  charge()?
  after_both()?
  return Ok(unit())
}
`
	// bad_caller is intentionally rejected by checker's invalidation rule, so allowCheckErrs=true.
	cp := checkProveSource(t, src, true)
	rep := Run(context.Background(), "prov.ire", cp, Options{
		Forbid: [][]string{{"Auth", "Charged"}},
	})
	if !hasFinding(rep.Findings, "FORBIDDEN_STATE", "Auth,Charged") {
		t.Fatalf("expected FORBIDDEN_STATE for reachable {Auth, Charged} via auth_fast -> charge, got %+v", rep.Findings)
	}
	if hasFinding(rep.Findings, "GATE_BYPASS", "ok_caller") {
		t.Fatalf("unexpected false-positive GATE_BYPASS on ok_caller: %+v", rep.Findings)
	}
	if !hasFinding(rep.Findings, "GATE_BYPASS", "bad_caller") {
		t.Fatalf("expected GATE_BYPASS on bad_caller (auth_strict invalidated by charge), got %+v", rep.Findings)
	}

	syn := Synthesize(cp, "after_both", nil, Options{})
	if !syn.Reachable || len(syn.Steps) != 3 || syn.Steps[0].Flow != "auth_fast" {
		t.Fatalf("expected Synthesize to reach after_both via auth_fast -> charge -> after_both, got %+v", syn)
	}
}

// F11: Intraprocedural BFS distinguishes borrowed requires vs owned consumes and tracks bound tag arguments.
func TestF11BorrowedTagsAndParameterizedBindings(t *testing.T) {
	src := `
tag UserAuthed(u: string)

flow check_auth(u: string) -> Result<Unit, Error> produces UserAuthed(u) {
  if u == "" { return Err(error("empty")) }
  return Ok(unit())
}
flow del_user(u: string) -> Result<Unit, Error> requires UserAuthed(u) {
  return Ok(unit())
}
flow consume_auth(u: string) -> Result<Unit, Error> consumes UserAuthed(u) {
  return Ok(unit())
}
flow ok_same(a: string) -> Result<Unit, Error> {
  let alias = a
  check_auth(a)?
  del_user(alias)?
  return Ok(unit())
}
flow bad_mismatch(a: string, b: string) -> Result<Unit, Error> {
  check_auth(a)?
  del_user(b)?
  return Ok(unit())
}
flow bad_reassign(a: string, b: string) -> Result<Unit, Error> {
  var target: string = a
  check_auth(target)?
  target = b
  del_user(target)?
  return Ok(unit())
}
flow bad_consume_borrowed(a: string) -> Result<Unit, Error> requires UserAuthed(a) {
  consume_auth(a)?
  return Ok(unit())
}
flow ok_consume_owned(a: string) -> Result<Unit, Error> consumes UserAuthed(a) {
  consume_auth(a)?
  return Ok(unit())
}
`
	cp := checkProveSource(t, src, true)
	rep := Run(context.Background(), "bind.ire", cp, Options{})
	if hasFinding(rep.Findings, "GATE_BYPASS", "ok_same") {
		t.Fatalf("unexpected GATE_BYPASS in ok_same: %+v", rep.Findings)
	}
	if hasFinding(rep.Findings, "GATE_BYPASS", "ok_consume_owned") {
		t.Fatalf("unexpected GATE_BYPASS in ok_consume_owned: %+v", rep.Findings)
	}
	if !hasFinding(rep.Findings, "GATE_BYPASS", "bad_mismatch") {
		t.Fatalf("expected GATE_BYPASS in bad_mismatch, got %+v", rep.Findings)
	}
	if !hasFinding(rep.Findings, "GATE_BYPASS", "bad_reassign") {
		t.Fatalf("expected GATE_BYPASS in bad_reassign, got %+v", rep.Findings)
	}
	if !hasFinding(rep.Findings, "GATE_BYPASS", "borrowed proof tag") {
		t.Fatalf("expected borrowed-tag consumption GATE_BYPASS in bad_consume_borrowed, got %+v", rep.Findings)
	}
}

// F12 & F13: IfStmt threads condition side effects into else-if/else, and &&/|| models short-circuit bypass.
func TestF12AndF13IfCondThreadingAndShortCircuit(t *testing.T) {
	src := `
tag Tok

flow mint() -> Result<bool, Error> produces Tok { return Ok(true) }
flow spend() -> Result<bool, Error> consumes Tok { return Ok(false) }
flow need() -> Result<Unit, Error> requires Tok { return Ok(unit()) }

flow bad_if_cond_consume() -> Result<Unit, Error> {
  mint()?
  if spend()? {
    return Ok(unit())
  } else {
    need()?
  }
  return Ok(unit())
}

flow bad_short_circuit(flag: bool) -> Result<Unit, Error> {
  if flag && mint()? {
    return Ok(unit())
  }
  need()?
  return Ok(unit())
}
`
	cp := checkProveSource(t, src, true)
	rep := Run(context.Background(), "cfg.ire", cp, Options{})
	if !hasFinding(rep.Findings, "DOUBLE_CONSUME", "bad_if_cond_consume") {
		t.Fatalf("expected DOUBLE_CONSUME in bad_if_cond_consume else branch, got %+v", rep.Findings)
	}
	if !hasFinding(rep.Findings, "GATE_BYPASS", "bad_short_circuit") {
		t.Fatalf("expected GATE_BYPASS on short-circuit bypass in bad_short_circuit, got %+v", rep.Findings)
	}
}

// Task 4: Red-team audit-gaps detector (static + Z3 + examples/release_gate).
func TestRunAuditGaps(t *testing.T) {
	z3 := testutil.OptionalZ3(t)
	ctx := context.Background()

	src := `
type BadInt = int where 20..10
type BadPref = string where prefix("ab"), prefix("cd")
type BadRegex = string where prefix("a"), pattern("^b+$")
type Port = int where 1..65535

schema Store @ "store.json" {
  value: int
}

tag AdminApproved
tag AlwaysTrue(x: Port) proves (x >= 1)
tag NeverTrue(x: Port) proves (x > 70000)

flow rubberStamp() -> Result<Unit, Error> produces AdminApproved {
  return Ok(unit())
}

flow rawWrite() -> Result<Unit, Error> write Store.value {
  emit Store.value.set(42)
  return Ok(unit())
}
`
	cp := checkProveSource(t, src, true)
	rep := RunAuditGaps(ctx, "gaps.ire", cp, AuditGapsOptions{Solver: z3})

	if !hasGap(rep.Findings, "UNPROTECTED_WRITE", "rawWrite") {
		t.Fatalf("expected UNPROTECTED_WRITE on rawWrite, got %+v", rep.Findings)
	}
	if !hasGap(rep.Findings, "EMPTY_GATE", "rubberStamp") {
		t.Fatalf("expected EMPTY_GATE on rubberStamp, got %+v", rep.Findings)
	}
	if !hasGap(rep.Findings, "UNBOUND_SENSITIVE_TAG", "AdminApproved") {
		t.Fatalf("expected UNBOUND_SENSITIVE_TAG on AdminApproved, got %+v", rep.Findings)
	}
	if !hasGap(rep.Findings, "UNINHABITED_TYPE", "BadInt") {
		t.Fatalf("expected UNINHABITED_TYPE on BadInt, got %+v", rep.Findings)
	}
	if !hasGap(rep.Findings, "UNINHABITED_TYPE", "BadPref") {
		t.Fatalf("expected UNINHABITED_TYPE on BadPref, got %+v", rep.Findings)
	}
	if z3 != "" {
		if !hasGap(rep.Findings, "UNINHABITED_TYPE", "BadRegex") {
			t.Fatalf("expected Z3-backed UNINHABITED_TYPE on BadRegex, got %+v", rep.Findings)
		}
		if !hasGap(rep.Findings, "VACUOUS_TRUE_PROVES", "AlwaysTrue") {
			t.Fatalf("expected VACUOUS_TRUE_PROVES on AlwaysTrue with Z3, got %+v", rep.Findings)
		}
		if !hasGap(rep.Findings, "UNSAT_PROVES", "NeverTrue") {
			t.Fatalf("expected UNSAT_PROVES on NeverTrue with Z3, got %+v", rep.Findings)
		}
	}

	txt := FormatAuditGapsText(rep)
	if !strings.Contains(txt, "probatio-ire audit-gaps:") || !strings.Contains(txt, "UNPROTECTED_WRITE") {
		t.Fatalf("unexpected text output:\n%s", txt)
	}
	js, err := FormatAuditGapsJSON(rep)
	if err != nil {
		t.Fatalf("FormatAuditGapsJSON error: %v", err)
	}
	var roundTrip AuditGapsReport
	if err := json.Unmarshal([]byte(js), &roundTrip); err != nil {
		t.Fatalf("FormatAuditGapsJSON invalid JSON: %v", err)
	}
	if roundTrip.Summary.Total != len(rep.Findings) {
		t.Fatalf("summary total mismatch: %d vs %d", roundTrip.Summary.Total, len(rep.Findings))
	}

	// Verify examples/release_gate boundary previews succeed cleanly without panics or spurious UNINHABITED_TYPE.
	relDir := filepath.Join("..", "..", "examples", "release_gate")
	relCP, relDiags := driver.Check(relDir)
	if len(relDiags) > 0 {
		t.Fatalf("examples/release_gate check errors: %v", relDiags)
	}
	relRep := RunAuditGaps(ctx, relDir, relCP, AuditGapsOptions{Solver: z3})
	if len(relRep.Boundaries) == 0 {
		t.Fatal("expected boundary previews for examples/release_gate refined types")
	}
	if relRep.Summary.UninhabitedTypes != 0 {
		t.Fatalf("unexpected uninhabited types in examples/release_gate: %+v", relRep.Findings)
	}
	for _, bp := range relRep.Boundaries {
		if bp.Inhabited != "YES" || len(bp.Samples) == 0 {
			t.Errorf("expected inhabited boundary preview with samples for %s, got %+v", bp.TypeName, bp)
		}
	}
}
