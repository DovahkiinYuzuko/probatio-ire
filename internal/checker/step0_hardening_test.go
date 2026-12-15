package checker_test

import (
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func checkProgramSrc(t *testing.T, src string) (*checker.CheckedProgram, []string, string) {
	t.Helper()
	f, perrs := parser.ParseSource("step0.ire", src)
	if len(perrs) > 0 {
		var codes []string
		for _, e := range perrs {
			codes = append(codes, e.Code)
		}
		return nil, codes, perrs[0].Message
	}
	cp, diags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	var codes []string
	first := ""
	for i, d := range diags {
		codes = append(codes, d.Code)
		if i == 0 {
			first = d.Message
		}
	}
	return cp, codes, first
}

func TestCapsOverlapHierarchicalPrefix(t *testing.T) {
	contract := `
schema Svc @ "svc.json" {
  release.version: string
  release_notes: string
}
tag ReleaseChecked
tag SubtreeChecked

flow checkLeaf() -> Result<Unit, Error>
  read Svc.release.version
  produces ReleaseChecked
{
  let _ = Svc.release.version.get()?
  return Ok(unit())
}

flow checkSubtree() -> Result<Unit, Error>
  read Svc.release
  produces SubtreeChecked
{
  let _ = Svc.release.version.get()?
  return Ok(unit())
}

flow useLeafTag()
  requires ReleaseChecked
{
  print("ok")
}

flow useSubtreeTag()
  requires SubtreeChecked
{
  print("ok")
}

flow mutateParent()
  write Svc.release
{
  emit Svc.release.version.set("2.0.0")
}

flow mutateSibling()
  write Svc.release_notes
{
  emit Svc.release_notes.set("note")
}
`
	t.Run("parent_write_invalidates_child_read_tag", func(t *testing.T) {
		src := contract + `
entry flow main() -> Result<Unit, Error>
  read Svc.release.version
  write Svc.release
{
  checkLeaf()?
  mutateParent()
  useLeafTag()
  return Ok(unit())
}
`
		_, codes, msg := checkProgramSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER when writing parent prefix, got %v (%s)", codes, msg)
		}
	})

	t.Run("child_write_invalidates_parent_read_tag", func(t *testing.T) {
		src := contract + `
entry flow main() -> Result<Unit, Error>
  read Svc.release
  write Svc.release.version
{
  checkSubtree()?
  emit Svc.release.version.set("2.0.0")
  useSubtreeTag()
  return Ok(unit())
}
`
		_, codes, msg := checkProgramSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER when writing child under read prefix, got %v (%s)", codes, msg)
		}
	})

	t.Run("sibling_prefix_without_dot_does_not_overlap", func(t *testing.T) {
		src := contract + `
entry flow main() -> Result<Unit, Error>
  read Svc.release
  write Svc.release_notes
{
  checkSubtree()?
  mutateSibling()
  useSubtreeTag()
  return Ok(unit())
}
`
		_, codes, msg := checkProgramSrc(t, src)
		if len(codes) != 0 {
			t.Fatalf("expected sibling release_notes not to invalidate release tag, got %v (%s)", codes, msg)
		}
	})
}

func TestInvalidateLoopWritesFullTraversalAndRuntimeMap(t *testing.T) {
	base := `
schema Cfg @ "cfg.json" {
  version: string
}
tag Checked

flow verify() -> Result<Unit, Error>
  read Cfg.version
  produces Checked
{
  let _ = Cfg.version.get()?
  return Ok(unit())
}

flow mutateAndReturn() -> string
  write Cfg.version
{
  emit Cfg.version.set("2.0.0")
  return "done"
}

flow useChecked()
  requires Checked
{
  print("ok")
}
`
	t.Run("nested_call_in_interp_inside_while_invalidates_tag", func(t *testing.T) {
		src := base + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  verify()?
  var i = 0
  while i < 1 {
    let s = "res=${mutateAndReturn()}"
    print(s)
    i = i + 1
  }
  useChecked()
  return Ok(unit())
}
`
		_, codes, msg := checkProgramSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER for write inside interp in loop, got %v (%s)", codes, msg)
		}
	})

	t.Run("nested_call_in_list_lit_inside_while_invalidates_tag", func(t *testing.T) {
		src := base + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  verify()?
  var i = 0
  while i < 1 {
    let xs = [mutateAndReturn()]
    print(len(xs))
    i = i + 1
  }
  useChecked()
  return Ok(unit())
}
`
		_, codes, msg := checkProgramSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER for write inside list literal in loop, got %v (%s)", codes, msg)
		}
	})

	t.Run("loop_body_emit_populates_EmitInvalidatedTags", func(t *testing.T) {
		src := base + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  verify()?
  var i = 0
  while i < 1 {
    emit Cfg.version.set("2.0.0")
    i = i + 1
  }
  return Ok(unit())
}
`
		cp, codes, msg := checkProgramSrc(t, src)
		if len(codes) != 0 {
			t.Fatalf("unexpected diagnostics: %v (%s)", codes, msg)
		}
		found := false
		for _, bases := range cp.EmitInvalidatedTags {
			for _, b := range bases {
				if b == "Checked" {
					found = true
				}
			}
		}
		if !found {
			t.Fatalf("expected EmitInvalidatedTags to record Checked for emit inside loop, got %+v", cp.EmitInvalidatedTags)
		}
	})

	t.Run("loop_body_call_populates_CallInvalidatedTags", func(t *testing.T) {
		src := base + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  verify()?
  var i = 0
  while i < 1 {
    let _ = mutateAndReturn()
    i = i + 1
  }
  return Ok(unit())
}
`
		cp, codes, msg := checkProgramSrc(t, src)
		if len(codes) != 0 {
			t.Fatalf("unexpected diagnostics: %v (%s)", codes, msg)
		}
		found := false
		for _, bases := range cp.CallInvalidatedTags {
			for _, b := range bases {
				if b == "Checked" {
					found = true
				}
			}
		}
		if !found {
			t.Fatalf("expected CallInvalidatedTags to record Checked for call inside loop, got %+v", cp.CallInvalidatedTags)
		}
	})
}
