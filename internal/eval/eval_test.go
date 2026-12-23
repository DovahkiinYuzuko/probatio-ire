package eval_test

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/eval"
	"probatio-ire/internal/parser"
	"probatio-ire/runtime/rt"
)

func checkSource(t *testing.T, dir, name, src string) *checker.CheckedProgram {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	prog, pds := parser.ParseTarget(p)
	if len(pds) > 0 {
		t.Fatalf("parse errors: %v", pds)
	}
	cp, cds := checker.Check(prog)
	if len(cds) > 0 {
		t.Fatalf("check errors: %v", cds)
	}
	return cp
}

func TestEvalCoreSemanticsAndTrapping(t *testing.T) {
	t.Run("trapping_int64_overflow_and_divzero", func(t *testing.T) {
		dir := t.TempDir()
		src := `
fn boom(x: int) -> int {
  return 10 / x
}
entry flow main() -> Unit {
  let _ = boom(0)
}
`
		cp := checkSource(t, dir, "divzero.ire", src)
		var out, errBuf bytes.Buffer
		code, err := eval.Run(cp, eval.Options{DryRun: true, Stdout: &out, Stderr: &errBuf})
		if err != nil {
			t.Fatalf("unexpected internal err: %v", err)
		}
		if code != 1 {
			t.Fatalf("expected exit 1, got %d", code)
		}
		if !strings.Contains(errBuf.String(), "integer division by zero") {
			t.Fatalf("expected division by zero stderr, got %q", errBuf.String())
		}
	})

	t.Run("bigrat_and_bigint_stdlib", func(t *testing.T) {
		dir := t.TempDir()
		src := `
import "std/math/big"

entry flow main() -> Result<Unit, Error> {
  let a = bigNewRat(3, 4)
  let b = bigNewRat(2, 5)
  let q = a.quo(b)?
  let z = bigNewRat(0, 1)
  let errMsg = match a.quo(z) {
    Ok(_) => "unexpected"
    Err(e) => toString(e)
  }
  let bi = bigNewInt(9000000000000000000)
  let bi2 = bi.mul(bi)
  print(q.ratString() + "|" + errMsg + "|" + bi2.string())
  return Ok(unit())
}
`
		cp := checkSource(t, dir, "big.ire", src)
		if ok, unsup := eval.CanInterpret(cp); !ok {
			t.Fatalf("expected CanInterpret=true, got unsupported=%v", unsup)
		}
		var out, errBuf bytes.Buffer
		code, err := eval.Run(cp, eval.Options{DryRun: true, Stdout: &out, Stderr: &errBuf})
		if err != nil || code != 0 {
			t.Fatalf("eval failed: code=%d err=%v stderr=%s", code, err, errBuf.String())
		}
		got := strings.TrimSpace(out.String())
		wantPrefix := "15/8|division by zero|81000000000000000000000000000000000000\n"
		if !strings.HasPrefix(got, wantPrefix) || !strings.Contains(got, `"dry_run": true`) {
			t.Fatalf("stdout mismatch:\ngot:  %q\nwant prefix: %q + dry_run plan JSON", got, wantPrefix)
		}
	})

	t.Run("schema_plan_witness_and_tags", func(t *testing.T) {
		dir := t.TempDir()
		t.Chdir(dir)
		if err := os.WriteFile(filepath.Join(dir, "cfg.json"), []byte("{\n  \"mode\": \"light\",\n  \"count\": 1\n}\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		src := `
type Mode = "light" | "dark"
type Positive = int where 1..100

schema Cfg @ "cfg.json" {
  mode: Mode
  count: Positive
}

tag Validated

flow checkCfg() -> Result<Unit, Error>
  read Cfg.mode, Cfg.count
  produces Validated
{
  let m = Cfg.mode.get()?
  let c = Cfg.count.get()?
  if m == "light" && c > 0 {
    return Ok(unit())
  }
  return Err(error("unexpected state"))
}

flow applyUpdate() -> Result<Unit, Error>
  read Cfg.count
  write Cfg.mode, Cfg.count
  consumes Validated
{
  let c = Cfg.count.get()?
  let next = Positive.parse(c + 1)?
  emit Cfg.mode.set("dark")
  emit Cfg.count.set(next)
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error>
  read Cfg.mode, Cfg.count
  write Cfg.mode, Cfg.count
{
  checkCfg()?
  applyUpdate()?
  return Ok(unit())
}
`
		cp := checkSource(t, dir, "plan.ire", src)
		planFile := filepath.Join(dir, "plan.json")
		traceFile := filepath.Join(dir, "trace.json")
		var out, errBuf bytes.Buffer
		code, err := eval.Run(cp, eval.Options{
			DryRun:    true,
			PlanOut:   planFile,
			TraceLock: traceFile,
			Stdout:    &out,
			Stderr:    &errBuf,
		})
		if err != nil || code != 0 {
			t.Fatalf("eval failed: code=%d err=%v stderr=%s", code, err, errBuf.String())
		}
		rawPlan, err := os.ReadFile(planFile)
		if err != nil {
			t.Fatalf("missing plan.json: %v", err)
		}
		var plan rt.PlanDoc
		if err := json.Unmarshal(rawPlan, &plan); err != nil {
			t.Fatalf("invalid plan JSON: %v\n%s", err, string(rawPlan))
		}
		if len(plan.Plan) != 2 {
			t.Fatalf("expected 2 staged ops, got %d", len(plan.Plan))
		}
		if len(plan.Witnesses) != 1 || !plan.Witnesses[0].Consumed {
			t.Fatalf("expected 1 consumed witness, got %+v", plan.Witnesses)
		}
		if _, err := os.Stat(traceFile); err != nil {
			t.Fatalf("missing trace.json: %v", err)
		}
		// Ensure dry-run did not mutate cfg.json on disk.
		cfgAfter, _ := os.ReadFile(filepath.Join(dir, "cfg.json"))
		if !strings.Contains(string(cfgAfter), `"light"`) {
			t.Fatalf("dry-run mutated cfg.json: %s", string(cfgAfter))
		}
	})

	t.Run("can_interpret_rejects_unregistered_extern", func(t *testing.T) {
		dir := t.TempDir()
		src := `
extern pure fn encoding/hex.EncodeToString(b: bytes) -> string as hexEnc

entry flow main() -> Unit {
  let _ = hexEnc(bytesFromString("hi"))
}
`
		cp := checkSource(t, dir, "unreg.ire", src)
		ok, unsup := eval.CanInterpret(cp)
		if ok {
			t.Fatalf("expected CanInterpret=false for encoding/hex.EncodeToString")
		}
		if len(unsup) != 1 || unsup[0] != "encoding/hex.EncodeToString" {
			t.Fatalf("unexpected unsupported list: %v", unsup)
		}
	})
}
