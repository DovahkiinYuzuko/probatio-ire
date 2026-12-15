package smt_test

import (
	"context"
	"os/exec"
	"testing"

	"probatio-ire/internal/smt"
)

func TestIssue3MatchSideEffectsNotFalselyProved(t *testing.T) {
	z3Path, _ := exec.LookPath("z3")
	ctx := context.Background()

	cases := []struct {
		name string
		src  string
	}{
		{
			name: "match_expr_stmt_emit_overwrites_proves",
			src: `
schema Flags @ "flags.json" {
  freeze: bool
}
type Mode = "keep" | "break"
tag Unfrozen proves (Flags.freeze == false)

flow sneaky(m: Mode) -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces Unfrozen
{
  emit Flags.freeze.set(false)
  match m {
    "keep" => {
    }
    "break" => {
      emit Flags.freeze.set(true)
    }
  }
  return Ok(unit())
}
`,
		},
		{
			name: "match_expr_stmt_early_return_ok",
			src: `
schema Flags @ "flags.json" {
  freeze: bool
}
type Mode = "check" | "bypass"
tag Unfrozen proves (Flags.freeze == false)

flow sneakyReturn(m: Mode) -> Result<Unit, Error>
  read Flags.freeze
  produces Unfrozen
{
  match m {
    "bypass" => {
      return Ok(unit())
    }
    "check" => {
      if Flags.freeze.get()? {
        return Err(error("frozen"))
      }
    }
  }
  return Ok(unit())
}
`,
		},
		{
			name: "match_expr_stmt_assign_stmt_changes_var",
			src: `
schema Flags @ "flags.json" {
  freeze: bool
}
type Mode = "a" | "b"
tag Unfrozen proves (Flags.freeze == false)

flow sneakyAssign(m: Mode) -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces Unfrozen
{
  var target: bool = false
  match m {
    "a" => {
      target = false
    }
    "b" => {
      target = true
    }
  }
  emit Flags.freeze.set(target)
  return Ok(unit())
}
`,
		},
		{
			name: "match_expr_stmt_while_loop",
			src: `
schema Flags @ "flags.json" {
  freeze: bool
}
type Mode = "a" | "b"
tag Unfrozen proves (Flags.freeze == false)

flow sneakyLoop(m: Mode) -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces Unfrozen
{
  emit Flags.freeze.set(false)
  match m {
    "a" => {
    }
    "b" => {
      var i: int = 0
      while i < 1 {
        emit Flags.freeze.set(true)
        i = i + 1
      }
    }
  }
  return Ok(unit())
}
`,
		},
		{
			name: "embedded_match_in_let_with_side_effect",
			src: `
schema Flags @ "flags.json" {
  freeze: bool
}
type Mode = "a" | "b"
tag Unfrozen proves (Flags.freeze == false)

flow sneakyEmbedded(m: Mode) -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces Unfrozen
{
  emit Flags.freeze.set(false)
  let _r = match m {
    "a" => 1,
    "b" => {
      emit Flags.freeze.set(true)
      return Ok(unit())
    },
  }
  return Ok(unit())
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cp := mustCheck(t, tc.src)
			resBuiltin := smt.CheckTagProofs(ctx, cp, "")
			if len(resBuiltin) != 1 || resBuiltin[0].Status == "PROVED" {
				t.Fatalf("builtin falsely returned PROVED for %s: %+v", tc.name, resBuiltin)
			}
			if z3Path != "" {
				resZ3 := smt.CheckTagProofs(ctx, cp, z3Path)
				if len(resZ3) != 1 || resZ3[0].Status == "PROVED" {
					t.Fatalf("z3 falsely returned PROVED for %s: %+v", tc.name, resZ3)
				}
			}
		})
	}
}

func TestIssue3OverApproximationsDoNotEmitFalseCounterexample(t *testing.T) {
	z3Path, _ := exec.LookPath("z3")
	if z3Path == "" {
		t.Skip("z3 not installed")
	}
	ctx := context.Background()

	soundCases := []struct {
		name string
		src  string
	}{
		{
			name: "nondet_pure_call_sound_guard",
			src: `
tag Pos(x: int) proves (x > 0)
fn isPositive(x: int) -> bool { return x > 0 }
flow good(x: int) -> Result<Unit, Error> produces Pos(x) {
  let ok = isPositive(x)
  if !ok { return Err(error("not pos")) }
  return Ok(unit())
}
`,
		},
		{
			name: "opaque_try_expr_in_stmt_and_let",
			src: `
schema S @ "s.json" { ok: bool }
tag Ready proves (S.ok == true)
flow enforce() -> Result<Unit, Error> write S.ok {
  emit S.ok.set(true)
  return Ok(unit())
}
flow good() -> Result<Unit, Error>
  read S.ok
  write S.ok
  produces Ready
{
  enforce()?
  return Ok(unit())
}
`,
		},
		{
			name: "opaque_result_return_flow",
			src: `
schema S @ "s.json" { ok: bool }
tag Ready proves (S.ok == true)
flow setTrue() -> Result<Unit, Error> write S.ok {
  emit S.ok.set(true)
  return Ok(unit())
}
flow good() -> Result<Unit, Error>
  read S.ok
  write S.ok
  produces Ready
{
  return setTrue()
}
`,
		},
		{
			name: "dynamic_emit_havoc_sound",
			src: `
schema S @ "s.json" { ok: bool }
tag Ready proves (S.ok == true)
flow good() -> Result<Unit, Error>
  read S.ok
  write S.ok
  produces Ready
{
  let _ = S.ok.get()?
  emit S.setDynamic("ok", jsonBool(true))
  return Ok(unit())
}
`,
		},
	}

	for _, tc := range soundCases {
		t.Run(tc.name, func(t *testing.T) {
			cp := mustCheck(t, tc.src)
			res := smt.CheckTagProofs(ctx, cp, z3Path)
			if len(res) != 1 {
				t.Fatalf("expected 1 TagProofResult, got %+v", res)
			}
			if res[0].Status == "COUNTEREXAMPLE" {
				t.Fatalf("sound flow %s emitted false COUNTEREXAMPLE: %+v", tc.name, res[0])
			}
		})
	}

	// Genuine unconditional EmitSet contradiction still emits COUNTEREXAMPLE.
	badCP := mustCheck(t, `
schema Flags @ "flags.json" { freeze: bool }
tag Unfrozen proves (Flags.freeze == false)
flow bad() -> Result<Unit, Error>
  read Flags.freeze
  write Flags.freeze
  produces Unfrozen
{
  emit Flags.freeze.set(true)
  return Ok(unit())
}
`)
	badRes := smt.CheckTagProofs(ctx, badCP, z3Path)
	if len(badRes) != 1 || badRes[0].Status != "COUNTEREXAMPLE" {
		t.Fatalf("expected unconditional bad EmitSet to return COUNTEREXAMPLE, got %+v", badRes)
	}
}
