package checker_test

import (
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/query"
)

func assertHasDiagSubstr(t *testing.T, ds []diag.Diagnostic, code, substr string) {
	t.Helper()
	assertHasCode(t, ds, code, "")
	for _, d := range ds {
		if d.Code == code && strings.Contains(d.Message, substr) {
			return
		}
	}
	t.Fatalf("expected %s diagnostic containing %q, got %v", code, substr, ds)
}

func TestTagScopeDeclarationAndValidation(t *testing.T) {
	t.Run("contextual_keywords_allowed_as_identifiers", func(t *testing.T) {
		assertClean(t, `
struct Box {
  scoped: int
  under: int
}

fn calc(scoped: int, under: int) -> int {
  return scoped + under
}

flow run() -> Result<Unit, Error> {
  let b = Box { scoped: 1, under: 2 }
  let _sum = calc(b.scoped, b.under)
  return Ok(unit())
}
`)
	})

	t.Run("proves_and_scoped_under_allowed_in_either_order", func(t *testing.T) {
		assertClean(t, `
schema Flags @ "flags.json" {
  awake: bool
  snack: bool
}
tag Awake proves (Flags.awake == true)
tag HasSnack proves (Flags.snack == true) scoped under Awake
tag SnackWarm scoped under HasSnack proves (Flags.snack == true)

flow wake() -> Result<Unit, Error> read Flags.awake produces Awake {
  if !(Flags.awake.get()?) {
    return Err(error("asleep"))
  }
  return Ok(unit())
}

flow grab() -> Result<Unit, Error> read Flags.snack requires Awake produces HasSnack {
  if !(Flags.snack.get()?) {
    return Err(error("no snack"))
  }
  return Ok(unit())
}

flow warm() -> Result<Unit, Error> read Flags.snack requires HasSnack produces SnackWarm {
  if !(Flags.snack.get()?) {
    return Err(error("no snack"))
  }
  return Ok(unit())
}
`)
	})

	t.Run("parser_rejects_duplicate_and_malformed_scoped_under", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{"missing_under", "tag A\ntag B scoped A\n"},
			{"duplicate_scoped", "tag A\ntag B scoped under A scoped under A\n"},
			{"duplicate_proves", "schema F @ \"f.json\" { x: bool }\ntag A proves (F.x == true) proves (F.x == true)\n"},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				_, pdiags := parser.ParseSource("bad_scope.ire", tc.src)
				if len(pdiags) == 0 {
					t.Fatalf("expected parse error for %s, got none", tc.name)
				}
			})
		}
	})

	t.Run("unknown_parent_tag_reports_E_UNKNOWN_TAG", func(t *testing.T) {
		ds := checkSrc(t, `tag Child scoped under Ghost`)
		assertHasCode(t, ds, "E_UNKNOWN_TAG", "")
	})

	t.Run("self_and_indirect_cycles_report_E_TAG_SCOPE_CYCLE", func(t *testing.T) {
		dsSelf := checkSrc(t, `tag Self scoped under Self`)
		assertHasCode(t, dsSelf, "E_TAG_SCOPE_CYCLE", "")

		dsCycle := checkSrc(t, `
tag A scoped under B
tag B scoped under C
tag C scoped under A
`)
		assertHasCode(t, dsCycle, "E_TAG_SCOPE_CYCLE", "")
	})

	t.Run("produces_scoped_tag_requires_direct_parents_live", func(t *testing.T) {
		// Missing parent completely
		dsMissing := checkSrc(t, `
tag Awake
tag HasSnack scoped under Awake
flow bad() produces HasSnack {}
`)
		assertHasCode(t, dsMissing, "E_TAG_SCOPE_PARENT_MISSING", "")

		// Multi-parent: only one held
		dsPartial := checkSrc(t, `
tag A
tag B
tag C scoped under A, B
flow bad() requires A produces C {}
`)
		assertHasCode(t, dsPartial, "E_TAG_SCOPE_PARENT_MISSING", "")

		// Parent invalidated by overlapping write without re-producing parent
		dsWrite := checkSrc(t, `
schema Flags @ "flags.json" {
  awake: bool
}
tag Awake
tag HasSnack scoped under Awake
flow wake() -> Result<Unit, Error> read Flags.awake produces Awake {
  let _ = Flags.awake.get()?
  return Ok(unit())
}
flow bad() requires Awake write Flags.awake produces HasSnack {
  emit Flags.awake.set(true)
}
`)
		assertHasCode(t, dsWrite, "E_TAG_SCOPE_PARENT_MISSING", "")

		// Same-flow produces parent and child together is valid
		assertClean(t, `
tag Awake
tag HasSnack scoped under Awake
flow ok() produces Awake, HasSnack {}
`)
	})
}

func TestTagScopeCascadeInvalidationSemantics(t *testing.T) {
	t.Run("consumes_parent_invalidates_transitive_descendants_and_preserves_independent_tag", func(t *testing.T) {
		header := `
tag Awake
tag PowerOn
tag HasSnack scoped under Awake
tag SnackWarm scoped under HasSnack, PowerOn
tag AuditLogged

flow wake() produces Awake {}
flow powerOn() produces PowerOn {}
flow grabSnack() requires Awake produces HasSnack {}
flow warmSnack() requires HasSnack, PowerOn produces SnackWarm {}
flow logAudit() requires Awake produces AuditLogged {}
flow useSnack() requires HasSnack {}
flow useWarm() requires SnackWarm {}
flow useAudit() requires AuditLogged {}
flow usePower() requires PowerOn {}
flow sleep() consumes Awake {}
`
		assertClean(t, header+`
flow ok() {
  wake()
  powerOn()
  grabSnack()
  warmSnack()
  logAudit()
  sleep()
  useAudit()
  usePower()
}
`)
		dsSnack := checkSrc(t, header+`
flow badSnack() {
  wake()
  grabSnack()
  sleep()
  useSnack()
}
`)
		assertHasDiagSubstr(t, dsSnack, "E_FLOW_ORDER", "parent tag")

		dsWarm := checkSrc(t, header+`
flow badWarm() {
  wake()
  powerOn()
  grabSnack()
  warmSnack()
  sleep()
  useWarm()
}
`)
		assertHasDiagSubstr(t, dsWarm, "E_FLOW_ORDER", "parent tag")
	})

	t.Run("write_invalidating_parent_cascades_to_dependent_tags", func(t *testing.T) {
		ds := checkSrc(t, `
schema Flags @ "flags.json" {
  awake: bool
}
tag Awake
tag HasSnack scoped under Awake
flow wake() -> Result<Unit, Error> read Flags.awake produces Awake {
  let _ = Flags.awake.get()?
  return Ok(unit())
}
flow grab() requires Awake produces HasSnack {}
flow useSnack() requires HasSnack {}
flow run() -> Result<Unit, Error> read Flags.awake write Flags.awake {
  wake()?
  grab()
  emit Flags.awake.set(false)
  useSnack()
  return Ok(unit())
}
`)
		assertHasCode(t, ds, "E_FLOW_ORDER", "")
	})

	t.Run("immediate_reissue_invalidates_descendants_while_same_flow_reissue_keeps_new_child", func(t *testing.T) {
		header := `
tag Awake
tag HasSnack scoped under Awake
tag SnackWarm scoped under HasSnack
flow wake() produces Awake {}
flow grab() requires Awake produces HasSnack {}
flow warm() requires HasSnack produces SnackWarm {}
flow useSnack() requires HasSnack {}
flow useWarm() requires SnackWarm {}
flow rewakeWithSnack() consumes Awake produces Awake, HasSnack {}
`
		dsReissue := checkSrc(t, header+`
flow bad() {
  wake()
  grab()
  wake()
  useSnack()
}
`)
		assertHasDiagSubstr(t, dsReissue, "E_FLOW_ORDER", "re-issued")

		assertClean(t, header+`
flow okAtomic() {
  wake()
  grab()
  rewakeWithSnack()
  useSnack()
}
`)

		dsOldGrand := checkSrc(t, header+`
flow badGrand() {
  wake()
  grab()
  warm()
  rewakeWithSnack()
  useWarm()
}
`)
		assertHasDiagSubstr(t, dsOldGrand, "E_FLOW_ORDER", "consumed by \"rewakeWithSnack\"")
	})

	t.Run("deferred_result_reissue_only_clears_on_ok_transfer", func(t *testing.T) {
		header := `
tag Awake
tag HasSnack scoped under Awake
flow wakeAsync() -> Result<Unit, Error> produces Awake {
  return Ok(unit())
}
flow grab() requires Awake produces HasSnack {}
flow useSnack() requires HasSnack {}
`
		// Before r? is checked, old HasSnack is still usable.
		assertClean(t, header+`
flow okBeforeTry() -> Result<Unit, Error> {
  wakeAsync()?
  grab()
  let r = wakeAsync()
  useSnack()
  match r {
    Ok(_) => {}
    Err(_) => {
      useSnack()
    }
  }
  return Ok(unit())
}
`)
		// After r? succeeds, old HasSnack is cleared.
		dsTry := checkSrc(t, header+`
flow badAfterTry() -> Result<Unit, Error> {
  wakeAsync()?
  grab()
  let r = wakeAsync()
  r?
  useSnack()
  return Ok(unit())
}
`)
		assertHasDiagSubstr(t, dsTry, "E_FLOW_ORDER", "re-issued")

		// Inside match Ok arm, old HasSnack is cleared.
		dsMatch := checkSrc(t, header+`
flow badInOkArm() -> Result<Unit, Error> {
  wakeAsync()?
  grab()
  let r = wakeAsync()
  match r {
    Ok(_) => {
      useSnack()
    }
    Err(e) => {
      return Err(e)
    }
  }
  return Ok(unit())
}
`)
		assertHasDiagSubstr(t, dsMatch, "E_FLOW_ORDER", "re-issued")
	})

	t.Run("parameterized_child_cleared_at_base_tag_granularity", func(t *testing.T) {
		ds := checkSrc(t, `
tag Session
tag CartItem(id: int) scoped under Session
flow open() produces Session {}
flow add(id: int) requires Session produces CartItem(id) {}
flow use(id: int) requires CartItem(id) {}
flow close() consumes Session {}
flow run() {
  open()
  add(1)
  add(2)
  close()
  use(1)
}
`)
		assertHasDiagSubstr(t, ds, "E_FLOW_ORDER", "parent tag")
	})

	t.Run("loop_parent_consume_invalidates_scoped_child", func(t *testing.T) {
		ds := checkSrc(t, `
tag Awake
tag HasSnack scoped under Awake
flow wake() produces Awake {}
flow grab() requires Awake produces HasSnack {}
flow sleep() consumes Awake {}
flow useSnack() requires HasSnack {}
flow run() {
  wake()
  grab()
  var i: int = 0
  while i < 1 {
    sleep()
    i = i + 1
  }
  useSnack()
}
`)
		assertHasCode(t, ds, "E_FLOW_ORDER", "")
	})
}

func TestTagScopeFingerprintChanges(t *testing.T) {
	baseSrc := `
tag Awake
tag HasSnack
flow wake() produces Awake {}
flow grab() requires Awake produces HasSnack {}
`
	scopedSrc := `
tag Awake
tag HasSnack scoped under Awake
flow wake() produces Awake {}
flow grab() requires Awake produces HasSnack {}
`
	f1, pd1 := parser.ParseSource("a.ire", baseSrc)
	f2, pd2 := parser.ParseSource("a.ire", scopedSrc)
	if len(pd1) > 0 || len(pd2) > 0 {
		t.Fatalf("unexpected parse errors: %v / %v", pd1, pd2)
	}
	p1 := &ast.Program{Files: []*ast.File{f1}}
	p2 := &ast.Program{Files: []*ast.File{f2}}
	if query.ProgramDeclFingerprint(p1) == query.ProgramDeclFingerprint(p2) {
		t.Fatalf("expected ProgramDeclFingerprint to change when scoped under is added")
	}
	cp1, cd1 := checker.Check(p1)
	cp2, cd2 := checker.Check(p2)
	if len(cd1) > 0 || len(cd2) > 0 {
		t.Fatalf("unexpected check errors: %v / %v", cd1, cd2)
	}
	if query.DeclFingerprint(cp1) == query.DeclFingerprint(cp2) {
		t.Fatalf("expected DeclFingerprint to change when scoped under is added")
	}
}

func TestTagScopeDeferredAndRecheckEdgeCases(t *testing.T) {
	t.Run("deferred_child_cleared_when_parent_consumed_or_reissued", func(t *testing.T) {
		header := `
schema Flags @ "flags.json" {
  awake: bool
}
tag Awake
tag HasSnack scoped under Awake
flow wake() -> Result<Unit, Error> read Flags.awake produces Awake {
  let _ = Flags.awake.get()?
  return Ok(unit())
}
flow grabAsync() -> Result<Unit, Error> requires Awake produces HasSnack {
  return Ok(unit())
}
flow useSnack() requires HasSnack {}
flow sleep() consumes Awake {}
`
		dsCons := checkSrc(t, header+`
flow badDeferredAfterConsume() -> Result<Unit, Error> read Flags.awake {
  wake()?
  let s = grabAsync()
  sleep()
  s?
  useSnack()
  return Ok(unit())
}
`)
		assertHasDiagSubstr(t, dsCons, "E_FLOW_ORDER", "parent tag")

		dsDirectCallTry := checkSrc(t, header+`
flow badDirectCallTry() -> Result<Unit, Error> read Flags.awake {
  wake()?
  grabAsync()?
  wake()?
  useSnack()
  return Ok(unit())
}
`)
		assertHasDiagSubstr(t, dsDirectCallTry, "E_FLOW_ORDER", "re-issued")

		dsWriteDeferredParent := checkSrc(t, header+`
flow badWriteDeferredParent() -> Result<Unit, Error> read Flags.awake write Flags.awake {
  let w = wake()
  emit Flags.awake.set(false)
  w?
  grabAsync()?
  return Ok(unit())
}
`)
		assertHasCode(t, dsWriteDeferredParent, "E_FLOW_ORDER", "")
	})

	t.Run("recheck_func_preserves_tag_scope_maps", func(t *testing.T) {
		src := `
tag Awake
tag HasSnack scoped under Awake
flow wake() produces Awake {}
flow grab() requires Awake produces HasSnack {}
flow sleep() consumes Awake {}
flow useSnack() requires HasSnack {}
flow bad() {
  wake()
  grab()
  sleep()
  useSnack()
}
`
		f, pdiags := parser.ParseSource("recheck.ire", src)
		if len(pdiags) > 0 {
			t.Fatalf("parse failed: %v", pdiags)
		}
		cp, _ := checker.Check(&ast.Program{Files: []*ast.File{f}})
		sub, sdiags := checker.RecheckFunc(cp, "bad")
		if len(sub.TagParents["HasSnack"]) != 1 || sub.TagParents["HasSnack"][0] != "Awake" {
			t.Fatalf("expected RecheckFunc to preserve TagParents, got %+v", sub.TagParents)
		}
		if len(sub.TagDescendants["Awake"]) != 1 || sub.TagDescendants["Awake"][0] != "HasSnack" {
			t.Fatalf("expected RecheckFunc to preserve TagDescendants, got %+v", sub.TagDescendants)
		}
		assertHasDiagSubstr(t, sdiags, "E_FLOW_ORDER", "parent tag")
	})

	t.Run("loop_consume_clears_deferred_parent_ok_tags", func(t *testing.T) {
		ds := checkSrc(t, `
tag Awake
tag HasSnack scoped under Awake
flow wakeAsync() -> Result<Unit, Error> produces Awake {
  return Ok(unit())
}
flow grab() requires Awake produces HasSnack {}
flow sleep() consumes Awake {}
flow run() -> Result<Unit, Error> {
  let w = wakeAsync()
  var i: int = 0
  while i < 1 {
    w?
    sleep()
    i = i + 1
  }
  grab()
  return Ok(unit())
}
`)
		assertHasCode(t, ds, "E_TAG_CONSUMED_IN_LOOP", "")
	})
}
