package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue6SealedAndCapsTamperDetection(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	baseSrc := `
type Mode = "fast" | "safe"
type Code = 1 | 2
type Port = int where 1..65535
type Ratio = float64 where 0.0..1.0
type Label = string where nonempty, len(1..16), pattern("^[a-z]+$"), prefix("a"), suffix("z"), contains("b")

opaque type BigInt = *math/big.Int
extern pure fn math/big.NewInt(x: int as int64) -> BigInt as newBigInt

schema Cfg @ "cfg.json" {
  port: Port
  mode: Mode
  opt_label: Label?
  raw_flag: bool
  ratio: Ratio
}

flow inspectView() -> Result<bool, Error>
  read Cfg.port, Cfg.mode
{
  let v = Cfg.view("port")?
  return Ok(v.has("port"))
}

entry flow main() -> Result<Unit, Error>
  read Cfg.port, Cfg.mode
{
  let p = Port.parse(8080)?
  let m = Mode.parse("fast")?
  let c = Code.parse(1)?
  let r = Ratio.parse(0.5)?
  let l = Label.parse("abz")?
  let bi = newBigInt(42)
  let _ = inspectView()?
  let _ = p
  let _ = m
  let _ = c
  let _ = r
  let _ = l
  let _ = bi
  return Ok(unit())
}
`
	baseMod, baseManifest := emitInlineSource(t, compiler, baseSrc)
	if rep := verifyModule(baseMod, baseManifest); rep.Verdict != "PASS" {
		t.Fatalf("expected baseline PASS, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
	}

	copyMod := func(t *testing.T) (string, string) {
		t.Helper()
		return emitInlineSource(t, compiler, baseSrc)
	}

	t.Run("CapsGotoBypassViewGuard", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		capsGo := filepath.Join(modDir, "internal", "sealed", "caps", "caps.go")
		replaceInFile(t, capsGo,
			"for _, k := range keys {",
			"goto skip_guard\n\tfor _, k := range keys {")
		replaceInFile(t, capsGo,
			`return c.tx.ViewKeys(`,
			"skip_guard:\n\treturn c.tx.ViewKeys(")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_CAPS_SYNTAX") {
			t.Fatalf("expected FAIL/FORBIDDEN_CAPS_SYNTAX, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("SealedTamperedParseDropConstraint", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		sealedGo := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		replaceRegexOnce(t, sealedGo, `(?s)func Parse_Port\(v int64\) rt\.Result\[Probatio_Port\] \{.*?return rt\.Ok\(Probatio_Port\{v: v, ok: true\}\)\s*\}`,
			"func Parse_Port(v int64) rt.Result[Probatio_Port] {\n\treturn rt.Ok(Probatio_Port{v: v, ok: true})\n}")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail {
			t.Fatalf("expected FAIL for tampered Parse_Port, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("SealedTamperedParseUnionExtraCase", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		sealedGo := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		replaceInFile(t, sealedGo, `case "fast", "safe":`, `case "fast", "safe", "evil":`)
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail {
			t.Fatalf("expected FAIL for tampered Parse_Mode union, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("SealedTamperedMustDropCheck", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		sealedGo := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		replaceRegexOnce(t, sealedGo, `(?s)func Must_Port\(v int64\) Probatio_Port \{.*?return r\.Val\s*\}`,
			"func Must_Port(v int64) Probatio_Port {\n\treturn Probatio_Port{v: v, ok: true}\n}")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail {
			t.Fatalf("expected FAIL for tampered Must_Port, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("SealedTamperedValueDropOkGuard", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		sealedGo := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		replaceRegexOnce(t, sealedGo, `(?s)func \(w Probatio_Port\) Value\(\) int64 \{.*?return w\.v\s*\}`,
			"func (w Probatio_Port) Value() int64 {\n\treturn w.v\n}")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail {
			t.Fatalf("expected FAIL for tampered Probatio_Port.Value, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("SealedTamperedCloneDropDeepCopy", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		sealedGo := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		replaceRegexOnce(t, sealedGo, `(?s)func clone_BigInt\(v \*opkg_\d+\.Int\) \*opkg_\d+\.Int \{.*?\n\}`,
			"func clone_BigInt(v *opkg_0.Int) *opkg_0.Int {\n\treturn v\n}")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail {
			t.Fatalf("expected FAIL for tampered clone_BigInt, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("SealedNamedInterfaceUnderlying", func(t *testing.T) {
		// Go's built-in `error` is a *types.Named whose Underlying() is *types.Interface.
		// Without recursing into u.Underlying(), typeContainsInterface misses it.
		modDir, manPath := copyMod(t)
		sealedGo := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		replaceInFile(t, sealedGo, "type Probatio_Port struct {", "type Probatio_Port struct {\n\terr error")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "INVALID_SEALED_TYPE") {
			t.Fatalf("expected FAIL/INVALID_SEALED_TYPE for named interface (error) field, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("CapsTamperedSchemaValidate", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		capsGo := filepath.Join(modDir, "internal", "sealed", "caps", "caps.go")
		replaceRegexOnce(t, capsGo, `(?s)func validateSchema_Cfg\(root \*rt\.JsonNode\) error \{.*?return nil\s*\}`,
			"func validateSchema_Cfg(root *rt.JsonNode) error {\n\treturn nil\n}")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "SCHEMA_FILE_MISMATCH") {
			t.Fatalf("expected FAIL/SCHEMA_FILE_MISMATCH for tampered validateSchema_Cfg, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("CapsTamperedSchemaRule", func(t *testing.T) {
		modDir, manPath := copyMod(t)
		capsGo := filepath.Join(modDir, "internal", "sealed", "caps", "caps.go")
		replaceInFile(t, capsGo, `rt.Int64Ptr(65535)`, `rt.Int64Ptr(999999)`)
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "SCHEMA_FILE_MISMATCH") {
			t.Fatalf("expected FAIL/SCHEMA_FILE_MISMATCH for tampered SchemaSpec.Rule, got exit=%d findings=%+v", code, rep.Findings)
		}
	})
}

func TestIssue6Phase13SoundnessHoles(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	baseSrc := `
fn compute(x: int) -> int {
  if x == 256 {
    return x + 1
  }
  return 0
}

entry flow main() -> Result<Unit, Error> {
  let _ = compute(256)
  return Ok(unit())
}
`
	t.Run("MainFallthroughBypass", func(t *testing.T) {
		modDir, manPath := emitInlineSource(t, compiler, baseSrc)
		mainGo := filepath.Join(modDir, "main.go")
		replaceInFile(t, mainGo, "return int64(0)", "switch wv_x_1 { case 1: fallthrough; default: _ = 1 }\n\treturn int64(0)")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNSUPPORTED_SYNTAX") {
			t.Fatalf("expected FAIL/UNSUPPORTED_SYNTAX for fallthrough, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("MainLabeledContinueBypass", func(t *testing.T) {
		modDir, manPath := emitInlineSource(t, compiler, baseSrc)
		mainGo := filepath.Join(modDir, "main.go")
		replaceInFile(t, mainGo, "return int64(0)", "outer:\n\tfor i := int64(0); i < 1; i = rt.SafeAdd(i, 1) {\n\t\tfor j := int64(0); j < 1; j = rt.SafeAdd(j, 1) {\n\t\t\tcontinue outer\n\t\t}\n\t}\n\treturn int64(0)")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNSUPPORTED_SYNTAX") {
			t.Fatalf("expected FAIL/UNSUPPORTED_SYNTAX for labeled continue, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("MainNarrowIntWraparoundUnreachBypass", func(t *testing.T) {
		modDir, manPath := emitInlineSource(t, compiler, baseSrc)
		mainGo := filepath.Join(modDir, "main.go")
		// Converting uint64(MaxUint64) via variable to int64 must not produce empty intersection
		// and set env.unreach=true to silently skip subsequent unchecked int64 overflow.
		replaceInFile(t, mainGo, "return int64(0)", "u := uint64(18446744073709551615)\n\tz := int64(u)\n\t_ = z\n\treturn wv_x_1 + wv_x_1")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNCHECKED_INT_ARITH") {
			t.Fatalf("expected FAIL/UNCHECKED_INT_ARITH for uint64->int64 wraparound unreach bypass, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("MainNarrowIntArithWraparound", func(t *testing.T) {
		modDir, manPath := emitInlineSource(t, compiler, baseSrc)
		mainGo := filepath.Join(modDir, "main.go")
		// Raw narrow-integer arithmetic (int8/int32) silently wraps around without rt.Safe*.
		replaceInFile(t, mainGo, "return int64(0)", "a := int8(100)\n\tb := int8(100)\n\treturn int64(a + b)")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNCHECKED_INT_ARITH") {
			t.Fatalf("expected FAIL/UNCHECKED_INT_ARITH for narrow int8 wraparound arithmetic, got exit=%d findings=%+v", code, rep.Findings)
		}
	})
}

func TestIssue6FalsePositiveFixes(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	t.Run("HoistedRTCopySingleUseAndReuseReject", func(t *testing.T) {
		src := `
extern pure fn bytes.Contains(b: bytes, sub: bytes) -> bool as bytesContains

fn check(a: bytes, b: bytes) -> bool {
  return bytesContains(a, b)
}

entry flow main() -> Result<Unit, Error> {
  return Ok(unit())
}
`
		modDir, manPath := emitInlineSource(t, compiler, src)
		mainGo := filepath.Join(modDir, "main.go")
		// Hoist rt.CopyBytes(wv_a_1) into a single-use temp before passing to extern.
		replaceInFile(t, mainGo, "rt.CopyBytes(wv_a_1)", "_wt_hcopy_1")
		replaceInFile(t, mainGo, "_wt_c_1 := wext_0.Contains(", "_wt_hcopy_1 := rt.CopyBytes(wv_a_1)\n\t_wt_c_1 := wext_0.Contains(")
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitPass || rep.Verdict != "PASS" {
			t.Fatalf("expected PASS for single-use hoisted rt.CopyBytes, got exit=%d findings=%+v", code, rep.Findings)
		}

		// Reusing the hoisted copy across two FFI calls must still fail.
		replaceInFile(t, mainGo, "return _wt_c_1", "_ = wext_0.Contains(_wt_hcopy_1, rt.CopyBytes(wv_b_2))\n\treturn _wt_c_1")
		code2, rep2 := runVerifyJSON(t, modDir, manPath)
		if code2 != exitFail || !hasFinding(rep2, "FAIL", "UNCOPIED_FFI_ARG") {
			t.Fatalf("expected FAIL/UNCOPIED_FFI_ARG for reused hoisted copy, got exit=%d findings=%+v", code2, rep2.Findings)
		}
	})

	t.Run("DeferredTagAndTryTempCopy", func(t *testing.T) {
		src := `
tag Ticket

flow makeTicket() -> Result<int, Error>
  produces Ticket
{
  return Ok(1)
}

flow useTicket() -> Result<Unit, Error>
  consumes Ticket
{
  return Ok(unit())
}

flow runDeferred() -> Result<Unit, Error>
  requires Ticket
{
  let r = makeTicket()
  let _ = r?
  useTicket()?
  return Ok(unit())
}

flow runDirectTry() -> Result<Unit, Error>
  requires Ticket
{
  let _ = makeTicket()?
  useTicket()?
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error> {
  let _ = makeTicket()?
  runDeferred()?
  runDirectTry()?
  return Ok(unit())
}
`
		modDir, manPath := emitInlineSource(t, compiler, src)
		raw, err := os.ReadFile(filepath.Join(modDir, "main.go"))
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(raw), "_wtag_def_") {
			t.Fatalf("expected generated main.go to contain _wtag_def_:\n%s", string(raw))
		}
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitPass || rep.Verdict != "PASS" {
			t.Fatalf("expected PASS for deferred tag + ? temp copy, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("SelectiveWdepsPruningAndPerParamBorrow", func(t *testing.T) {
		src := `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Checked(k: string)

flow checkFromA(k: string) -> Result<Unit, Error>
  read Cfg.a
  produces Checked(k)
{
  let _ = Cfg.a.get()?
  return Ok(unit())
}

flow checkFromB(k: string) -> Result<Unit, Error>
  read Cfg.b
  produces Checked(k)
{
  let _ = Cfg.b.get()?
  return Ok(unit())
}

flow spendChecked(k: string) -> Result<Unit, Error>
  consumes Checked(k)
{
  let _ = k
  return Ok(unit())
}

flow selectiveAndPerParam(borrowed: string, fresh: string) -> Result<Unit, Error>
  read Cfg.a, Cfg.b
  write Cfg.b
  requires Checked(borrowed)
{
  checkFromA(fresh)?
  checkFromB("other")?
  emit Cfg.b.set("updated")
  spendChecked(fresh)?
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error>
  read Cfg.a, Cfg.b
  write Cfg.b
{
  checkFromA("k1")?
  selectiveAndPerParam("k1", "k2")?
  return Ok(unit())
}
`
		modDir, manPath := emitInlineSource(t, compiler, src)
		raw, err := os.ReadFile(filepath.Join(modDir, "main.go"))
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(raw), "_wdeps_") {
			t.Fatalf("expected generated main.go to contain _wdeps_ selective invalidation:\n%s", string(raw))
		}
		code, rep := runVerifyJSON(t, modDir, manPath)
		if code != exitPass || rep.Verdict != "PASS" {
			t.Fatalf("expected PASS for selective _wdeps_ + per-param borrow tracking, got exit=%d findings=%+v", code, rep.Findings)
		}

		// Negative control: consuming the borrowed key instead of the freshly produced key must still FAIL.
		mainGo := filepath.Join(modDir, "main.go")
		orig := string(raw)
		borrowedNeedle := "wv_borrowed_4"
		freshNeedle := "rt.CanonicalTagKey(wv_fresh_5)"
		idx := strings.LastIndex(orig, freshNeedle)
		if idx < 0 || !strings.Contains(orig, borrowedNeedle) {
			t.Fatalf("expected %q and %q in main.go:\n%s", freshNeedle, borrowedNeedle, orig)
		}
		tampered := orig[:idx] + "rt.CanonicalTagKey(" + borrowedNeedle + ")" + orig[idx+len(freshNeedle):]
		if err := os.WriteFile(mainGo, []byte(tampered), 0o644); err != nil {
			t.Fatal(err)
		}
		code2, rep2 := runVerifyJSON(t, modDir, manPath)
		if code2 != exitFail || !hasFinding(rep2, "FAIL", "BORROWED_AFFINE_WITNESS") {
			t.Fatalf("expected FAIL/BORROWED_AFFINE_WITNESS when consuming borrowed key, got exit=%d findings=%+v", code2, rep2.Findings)
		}
	})
}
