package checker_test

import (
	"testing"

	"probatio-ire/internal/ast"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func checkTagSrc(t *testing.T, src string) ([]string, string) {
	t.Helper()
	f, perrs := parser.ParseSource("test.ire", src)
	if len(perrs) > 0 {
		var codes []string
		for _, e := range perrs {
			codes = append(codes, e.Code)
		}
		return codes, perrs[0].Message
	}
	_, diags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	var codes []string
	var firstMsg string
	for i, d := range diags {
		codes = append(codes, d.Code)
		if i == 0 {
			firstMsg = d.Message
		}
	}
	return codes, firstMsg
}

func hasCode(codes []string, want string) bool {
	for _, c := range codes {
		if c == want {
			return true
		}
	}
	return false
}

func TestValueBoundTagsAndEmitInvalidation(t *testing.T) {
	baseContract := `
schema Cfg @ "cfg.json" {
  version: string
  note: string
  frozen: bool
}
tag GateOpen
tag VersionVerified(v)

flow checkGate() -> Result<Unit, Error>
  read Cfg.frozen
  produces GateOpen
{
  let f = Cfg.frozen.get()?
  if f { return Err(error("frozen")) }
  return Ok(unit())
}

flow verifyVersion(next: string) -> Result<Unit, Error>
  read Cfg.version
  produces VersionVerified(next)
{
  let cur = Cfg.version.get()?
  if cur == next { return Err(error("same")) }
  return Ok(unit())
}

flow applyVersion(target: string)
  write Cfg.version
  requires VersionVerified(target)
{
  emit Cfg.version.set(target)
}

flow applyGated(target: string)
  write Cfg.version
  requires GateOpen, VersionVerified(target)
{
  emit Cfg.version.set(target)
}

flow helperMutateVersion(v: string)
  write Cfg.version
{
  emit Cfg.version.set(v)
}
`

	t.Run("accepts_matching_variable_and_bare_tag", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.frozen, Cfg.version
  write Cfg.version
{
  let v = "2.0.0"
  checkGate()?
  verifyVersion(v)?
  applyGated(v)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if len(codes) != 0 {
			t.Fatalf("expected no errors, got %v (%s)", codes, msg)
		}
	})

	t.Run("rejects_unverified_other_variable", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  let safe = "2.0.0"
  let evil = "9.9.9"
  verifyVersion(safe)?
  applyVersion(evil)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER, got %v (%s)", codes, msg)
		}
	})

	t.Run("preserves_proof_across_let_alias", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  let next = "2.0.0"
  verifyVersion(next)?
  let alias = next
  applyVersion(alias)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if len(codes) != 0 {
			t.Fatalf("expected alias to preserve proof, got %v (%s)", codes, msg)
		}
	})

	t.Run("clears_proof_on_var_reassignment", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  let next = "2.0.0"
  let other = "3.0.0"
  var x = next
  verifyVersion(x)?
  x = other
  applyVersion(x)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER after reassignment, got %v (%s)", codes, msg)
		}
	})

	t.Run("clears_proof_when_branches_assign_unverified", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version, Cfg.frozen
  write Cfg.version
{
  let v1 = "2.0.0"
  let v2 = "3.0.0"
  verifyVersion(v1)?
  var x = v1
  let f = Cfg.frozen.get()?
  if f {
    x = v2
  }
  applyVersion(x)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER on merged divergent var, got %v (%s)", codes, msg)
		}
	})

	t.Run("rejects_tag_arity_and_unknown_param", func(t *testing.T) {
		missingArg := baseContract + `
flow bad(v: string)
  requires VersionVerified
{
  print(v)
}
`
		if codes, msg := checkTagSrc(t, missingArg); !hasCode(codes, "E_TAG_ARITY") {
			t.Fatalf("expected E_TAG_ARITY for missing arg, got %v (%s)", codes, msg)
		}
		extraArg := baseContract + `
flow bad(v: string)
  requires GateOpen(v)
{
  print(v)
}
`
		if codes, msg := checkTagSrc(t, extraArg); !hasCode(codes, "E_TAG_ARITY") {
			t.Fatalf("expected E_TAG_ARITY for extra arg, got %v (%s)", codes, msg)
		}
		badParam := baseContract + `
flow bad(v: string)
  requires VersionVerified(nope)
{
  print(v)
}
`
		if codes, msg := checkTagSrc(t, badParam); !hasCode(codes, "E_UNKNOWN_TAG_ARG") {
			t.Fatalf("expected E_UNKNOWN_TAG_ARG, got %v (%s)", codes, msg)
		}
	})

	t.Run("emit_overlapping_producer_read_invalidates_tags", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  let v = "2.0.0"
  verifyVersion(v)?
  emit Cfg.version.set("1.9.0")
  applyVersion(v)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER after overlapping emit, got %v (%s)", codes, msg)
		}
	})

	t.Run("reverify_after_overlapping_emit_succeeds", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  let v = "2.0.0"
  verifyVersion(v)?
  emit Cfg.version.set("1.9.0")
  verifyVersion(v)?
  applyVersion(v)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if len(codes) != 0 {
			t.Fatalf("expected success after re-verifying, got %v (%s)", codes, msg)
		}
	})

	t.Run("emit_disjoint_key_keeps_tags_valid", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.frozen, Cfg.version
  write Cfg.note, Cfg.version
{
  let v = "2.0.0"
  checkGate()?
  verifyVersion(v)?
  emit Cfg.note.set("audit breadcrumb")
  applyGated(v)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if len(codes) != 0 {
			t.Fatalf("expected disjoint emit to preserve tags, got %v (%s)", codes, msg)
		}
	})

	t.Run("dynamic_emit_overlapping_invalidates_tag", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version, Cfg.note
{
  let v = "2.0.0"
  let k = "note"
  verifyVersion(v)?
  var dyn = k
  if v == "2.0.0" { dyn = "version" }
  emit Cfg.setDynamic(dyn, jsonString("1.8.0"))
  applyVersion(v)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER after overlapping dynamic emit, got %v (%s)", codes, msg)
		}
	})

	t.Run("helper_flow_write_invalidates_tag_transitively", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  let v = "2.0.0"
  verifyVersion(v)?
  helperMutateVersion("1.8.0")
  applyVersion(v)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER after mutating helper call, got %v (%s)", codes, msg)
		}
	})

	t.Run("stale_pending_result_invalidated_across_emit", func(t *testing.T) {
		src := baseContract + `
entry flow main() -> Result<Unit, Error>
  read Cfg.version
  write Cfg.version
{
  let v = "2.0.0"
  let res = verifyVersion(v)
  emit Cfg.version.set("1.8.0")
  res?
  applyVersion(v)
  return Ok(unit())
}
`
		codes, msg := checkTagSrc(t, src)
		if !hasCode(codes, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER for stale Result tag across emit, got %v (%s)", codes, msg)
		}
	})
}
