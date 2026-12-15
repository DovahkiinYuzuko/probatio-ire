package checker_test

import (
	"testing"
)

func TestMultiArgAndTypedProofTags(t *testing.T) {
	t.Run("valid_multi_arg_typed_tag", func(t *testing.T) {
		assertClean(t, `
type Flag = "a" | "b"
type Pct = int where 0..100
tag RolloutApproved(flag: Flag, next: Pct)

flow approve(f: Flag, p: Pct) -> Result<Unit, Error>
  produces RolloutApproved(f, p)
{
  return Ok(unit())
}

flow apply(f: Flag, p: Pct)
  requires RolloutApproved(f, p)
{
}

flow run(flag: Flag, pct: Pct) -> Result<Unit, Error> {
  approve(flag, pct)?
  apply(flag, pct)
  return Ok(unit())
}
`)
	})

	t.Run("rejects_mismatched_second_argument", func(t *testing.T) {
		ds := checkSrc(t, `
type Flag = "a" | "b"
type Pct = int where 0..100
tag RolloutApproved(flag: Flag, next: Pct)

flow approve(f: Flag, p: Pct) -> Result<Unit, Error>
  produces RolloutApproved(f, p)
{
  return Ok(unit())
}

flow apply(f: Flag, p: Pct)
  requires RolloutApproved(f, p)
{
}

flow run(flag: Flag, p1: Pct, p2: Pct) -> Result<Unit, Error> {
  approve(flag, p1)?
  apply(flag, p2)
  return Ok(unit())
}
`)
		assertHasCode(t, ds, "E_FLOW_ORDER", "")
	})

	t.Run("rejects_swapped_argument_order", func(t *testing.T) {
		ds := checkSrc(t, `
tag PairChecked(left: string, right: string)

flow verify(a: string, b: string)
  produces PairChecked(a, b)
{
}

flow commit(a: string, b: string)
  requires PairChecked(a, b)
{
}

flow run() {
  let x = "first"
  let y = "second"
  verify(x, y)
  commit(y, x)
}
`)
		assertHasCode(t, ds, "E_FLOW_ORDER", "")
	})

	t.Run("rejects_arity_mismatch", func(t *testing.T) {
		ds := checkSrc(t, `
tag PairChecked(a: string, b: int)
flow f(a: string) produces PairChecked(a) {}
`)
		assertHasCode(t, ds, "E_TAG_ARITY", "")
	})

	t.Run("rejects_type_annotation_mismatch", func(t *testing.T) {
		ds := checkSrc(t, `
tag RolloutApproved(flag: string, next: int)
flow f(flag: string, next: string) produces RolloutApproved(flag, next) {}
`)
		assertHasCode(t, ds, "E_TAG_ARG_TYPE", "")
	})

	t.Run("rejects_unknown_tag_arg", func(t *testing.T) {
		ds := checkSrc(t, `
tag RolloutApproved(flag: string, next: int)
flow f(flag: string) produces RolloutApproved(flag, missing) {}
`)
		assertHasCode(t, ds, "E_UNKNOWN_TAG_ARG", "")
	})
}
