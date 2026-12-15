package smt

import (
	"context"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/types"
)

func checkInlineIRE(t *testing.T, src string) *checker.CheckedProgram {
	t.Helper()
	f, pds := parser.ParseSource("hardening.ire", src)
	if len(pds) > 0 {
		t.Fatalf("parse errors: %v", pds)
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cds) > 0 {
		t.Fatalf("check errors: %v", cds)
	}
	return cp
}

// F1: String ordering and concatenation must use native SMT strings and never lower to BV64 intern IDs.
func TestF1StringOpsUseNativeStringsAndFailClosed(t *testing.T) {
	z3 := requireZ3(t)
	ctx := context.Background()

	// Previously "z" received intern ID 1 and "a" received intern ID 2, so "z" < "a" evaluated to true (and its negation was pruned as unsat).
	cpFalse := checkInlineIRE(t, `
schema S @ "s.json" { ok: bool }
tag Good proves (S.ok == true)
flow f() -> Result<Unit, Error> read S.ok produces Good {
  if "a" < "z" {
    return Ok(unit())
  }
  return Err(error("unreachable"))
}
`)
	res := CheckTagProofs(ctx, cpFalse, z3)
	if len(res) != 1 || res[0].Status == "PROVED" {
		t.Fatalf("expected reachable branch if \"a\" < \"z\" not to be pruned to PROVED, got %+v", res)
	}

	cpTrue := checkInlineIRE(t, `
schema S @ "s.json" { ok: bool }
tag Good proves (S.ok == true)
flow f() -> Result<Unit, Error> read S.ok produces Good {
  if "z" < "a" {
    return Ok(unit())
  }
  return Err(error("unreachable"))
}
`)
	res = CheckTagProofs(ctx, cpTrue, z3)
	if len(res) != 1 || res[0].Status != "PROVED" {
		t.Fatalf("expected unreachable branch if \"z\" < \"a\" to be PROVED, got %+v", res)
	}

	cpConcatBad := checkInlineIRE(t, `
schema S @ "s.json" { ok: bool }
tag Good(s: string) proves (S.ok == true)
flow f(s: string) -> Result<Unit, Error> read S.ok produces Good(s) {
  let c: string = s + "b"
  if s == "a" && c == "ab" {
    return Ok(unit())
  }
  return Err(error("nope"))
}
`)
	res = CheckTagProofs(ctx, cpConcatBad, z3)
	if len(res) != 1 || res[0].Status == "PROVED" {
		t.Fatalf("expected reachable concat branch s + \"b\" == \"ab\" not to be falsely PROVED, got %+v", res)
	}

	cpConcatGood := checkInlineIRE(t, `
schema S @ "s.json" { ok: bool }
tag Good(s: string) proves (S.ok == true)
flow f(s: string) -> Result<Unit, Error> read S.ok produces Good(s) {
  let c: string = s + "b"
  if s == "a" && c == "c" {
    return Ok(unit())
  }
  return Err(error("nope"))
}
`)
	res = CheckTagProofs(ctx, cpConcatGood, z3)
	if len(res) != 1 || res[0].Status != "PROVED" {
		t.Fatalf("expected impossible concat branch s == \"a\" && s + \"b\" == \"c\" to be PROVED, got %+v", res)
	}

	// Direct encoder defense-in-depth: string op with useNativeStrings=false must fail closed.
	for _, op := range []string{"+", "<", "<=", ">", ">="} {
		fe := &flowEncoder{useNativeStrings: false}
		_ = fe.encodeBinOp(op, "x", "y", types.TString, types.TString)
		if fe.reason == "" {
			t.Fatalf("expected encodeBinOp(%q) on string with useNativeStrings=false to fail closed", op)
		}
	}
}

// F2: Nested flow calls across AssignStmt, ExprStmt, ReturnStmt, IfStmt cond, and EmitStmt must havoc schema writes.
func TestF2NestedFlowCallsHavocSchemaWrites(t *testing.T) {
	z3 := requireZ3(t)
	ctx := context.Background()

	cases := []struct {
		name string
		src  string
	}{
		{
			name: "direct_return_result_flow",
			src: `
schema S @ "s.json" { flag: bool }
tag Ready proves (S.flag == true)
flow flip() -> Result<Unit, Error> write S.flag {
  emit S.flag.set(false)
  return Ok(unit())
}
flow bad() -> Result<Unit, Error> read S.flag write S.flag produces Ready {
  let f = S.flag.get()?
  if !f { return Err(error("off")) }
  return flip()
}
`,
		},
		{
			name: "wrapped_return_ok_try_flow",
			src: `
schema S @ "s.json" { flag: bool }
tag Ready proves (S.flag == true)
flow flipBool() -> Result<bool, Error> write S.flag {
  emit S.flag.set(false)
  return Ok(true)
}
flow bad() -> Result<bool, Error> read S.flag write S.flag produces Ready {
  let f = S.flag.get()?
  if !f { return Err(error("off")) }
  return Ok(flipBool()?)
}
`,
		},
		{
			name: "assign_stmt_flow_call",
			src: `
schema S @ "s.json" { flag: bool }
tag Ready proves (S.flag == true)
flow flipBool() -> Result<bool, Error> write S.flag {
  emit S.flag.set(false)
  return Ok(true)
}
flow bad() -> Result<Unit, Error> read S.flag write S.flag produces Ready {
  let f = S.flag.get()?
  if !f { return Err(error("off")) }
  var dummy: bool = false
  dummy = flipBool()?
  return Ok(unit())
}
`,
		},
		{
			name: "if_cond_flow_call",
			src: `
schema S @ "s.json" { flag: bool }
tag Ready proves (S.flag == true)
flow flipBool() -> Result<bool, Error> write S.flag {
  emit S.flag.set(false)
  return Ok(true)
}
flow bad() -> Result<Unit, Error> read S.flag write S.flag produces Ready {
  let f = S.flag.get()?
  if !f { return Err(error("off")) }
  if flipBool()? {
    return Ok(unit())
  }
  return Err(error("nope"))
}
`,
		},
		{
			name: "emit_other_field_with_flow_call_rhs",
			src: `
schema S @ "s.json" { flag: bool, other: bool }
tag Ready proves (S.flag == true)
flow flipBool() -> Result<bool, Error> write S.flag {
  emit S.flag.set(false)
  return Ok(true)
}
flow bad() -> Result<Unit, Error> read S.flag write S.flag, S.other produces Ready {
  let f = S.flag.get()?
  if !f { return Err(error("off")) }
  emit S.other.set(flipBool()?)
  return Ok(unit())
}
`,
		},
		{
			name: "short_circuit_and_in_cond_havocs",
			src: `
schema S @ "s.json" { flag: bool }
tag Ready proves (S.flag == true)
flow flipBool() -> Result<bool, Error> write S.flag {
  emit S.flag.set(false)
  return Ok(true)
}
flow bad() -> Result<Unit, Error> read S.flag write S.flag produces Ready {
  if S.flag.get()? && flipBool()? {
    return Ok(unit())
  }
  return Err(error("nope"))
}
`,
		},
		{
			name: "nested_pure_call_wrapping_flow_call",
			src: `
schema S @ "s.json" { flag: bool }
tag Ready proves (S.flag == true)
fn idBool(b: bool) -> bool { return b }
flow flipBool() -> Result<bool, Error> write S.flag {
  emit S.flag.set(false)
  return Ok(true)
}
flow bad() -> Result<Unit, Error> read S.flag write S.flag produces Ready {
  let f = S.flag.get()?
  if !f { return Err(error("off")) }
  let _ = idBool(flipBool()?)
  return Ok(unit())
}
`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			cp := checkInlineIRE(t, tc.src)
			// Neither builtin-only nor Z3-backed mode may falsely return PROVED.
			resBuiltin := CheckTagProofs(ctx, cp, "")
			if len(resBuiltin) != 1 || resBuiltin[0].Status == "PROVED" {
				t.Fatalf("builtin falsely PROVED %s: %+v", tc.name, resBuiltin)
			}
			resZ3 := CheckTagProofs(ctx, cp, z3)
			if len(resZ3) != 1 || resZ3[0].Status == "PROVED" {
				t.Fatalf("solver falsely PROVED %s: %+v", tc.name, resZ3)
			}
		})
	}
}

// F3: Shadowed top-level constants (IdentSymID[id] > 0) must never resolve to cp.Consts.
func TestF3ShadowedTopLevelConstNotMisresolved(t *testing.T) {
	idShadow := &ast.IdentExpr{Name: "LIMIT"}
	idConst := &ast.IdentExpr{Name: "LIMIT"}
	cp := &checker.CheckedProgram{
		IdentSymID: map[*ast.IdentExpr]int{
			idShadow: 7,
			idConst:  0,
		},
		Consts: map[string]*checker.ConstInfo{
			"LIMIT": {
				Name:  "LIMIT",
				Type:  types.TInt,
				Value: &checker.ConstVal{Kind: ast.LitInt, Int: 100},
			},
		},
		ExprTypes: map[ast.Expr]*types.Type{
			idShadow: types.TInt,
			idConst:  types.TInt,
		},
	}

	if v, ok := evalFlowIntConst(cp, idShadow); ok {
		t.Fatalf("expected shadowed local IDENT not to resolve as const, got %d", v)
	}
	if v, ok := evalFlowIntConst(cp, idConst); !ok || v != 100 {
		t.Fatalf("expected unshadowed top-level const to resolve to 100, got (%d, %v)", v, ok)
	}

	fe := &flowEncoder{
		cp:      cp,
		curAct:  "true",
		symSort: map[int]string{},
	}
	st := &flowState{
		vars:     map[int]string{},
		schema:   map[string]string{},
		temps:    map[string]string{},
		tempMeta: map[string]coreTempMeta{},
		returned: "false",
	}
	gotShadow, _ := fe.encodeCoreAtom(checker.CoreAtom{Kind: checker.CoreAtomSym, Name: "LIMIT", SymID: 42, Type: types.TInt}, st, types.TInt)
	if !strings.HasPrefix(gotShadow, "nondet_") {
		t.Fatalf("expected shadowed local missing from st.vars to yield nondet_*, got %q", gotShadow)
	}
	gotConst, _ := fe.encodeCoreAtom(checker.CoreAtom{Kind: checker.CoreAtomConst, Name: "LIMIT", Const: cp.Consts["LIMIT"].Value, Type: types.TInt}, st, types.TInt)
	if gotConst != bv64(100) {
		t.Fatalf("expected unshadowed const to yield %s, got %q", bv64(100), gotConst)
	}

	// End-to-end unshadowed const reference still works.
	z3 := requireZ3(t)
	cpProg := checkInlineIRE(t, `
const MIN_AGE: int = 18
tag Adult(age: int) proves (age >= MIN_AGE)
flow verify(age: int) -> Result<Unit, Error> produces Adult(age) {
  if age < MIN_AGE { return Err(error("minor")) }
  return Ok(unit())
}
`)
	res := CheckTagProofs(context.Background(), cpProg, z3)
	if len(res) != 1 || res[0].Status != "PROVED" {
		t.Fatalf("expected unshadowed const proof to remain PROVED, got %+v", res)
	}
}

// F4: float64 NaN breaks reflexivity (x == x) and irreflexivity (x != x) in tryBuiltinTagProof.
func TestF4FloatNaNReflexivitySkipped(t *testing.T) {
	ctx := context.Background()
	cpEq := checkInlineIRE(t, `
tag SameFloat(x: float64) proves (x == x)
flow f(x: float64) -> Result<Unit, Error> produces SameFloat(x) {
  return Ok(unit())
}
`)
	res := CheckTagProofs(ctx, cpEq, "")
	if len(res) != 1 || res[0].Status == "PROVED" {
		t.Fatalf("expected float proves (x == x) without NaN guard not to be PROVED, got %+v", res)
	}

	cpNeqBranch := checkInlineIRE(t, `
schema M @ "m.json" { ok: bool }
tag Good(x: float64) proves (M.ok == true)
flow f(x: float64) -> Result<Unit, Error> read M.ok produces Good(x) {
  if x != x {
    return Ok(unit())
  }
  return Err(error("not nan"))
}
`)
	res = CheckTagProofs(ctx, cpNeqBranch, "")
	if len(res) != 1 || res[0].Status == "PROVED" {
		t.Fatalf("expected float branch if x != x not to be pruned as unsat, got %+v", res)
	}
}

// F5: Wrapping / total QF_BV arithmetic in proves must require overflow and div-by-zero definedness.
func TestF5ProvesDefinednessGuards(t *testing.T) {
	z3 := requireZ3(t)
	ctx := context.Background()

	badCases := []struct {
		name string
		src  string
	}{
		{
			name: "div_by_zero_total_bvsdiv",
			src: `
tag BadDiv(a: int) proves (a / 0 == -1)
flow f(a: int) -> Result<Unit, Error> produces BadDiv(a) {
  if a < 1 { return Err(error("neg")) }
  return Ok(unit())
}
`,
		},
		{
			name: "mod_by_zero_total_bvsrem",
			src: `
tag BadMod(a: int) proves (a % 0 == a)
flow f(a: int) -> Result<Unit, Error> produces BadMod(a) {
  return Ok(unit())
}
`,
		},
		{
			name: "signed_overflow_wrap",
			src: `
tag BadAdd proves (9223372036854775807 + 1 < 9223372036854775807)
flow f() -> Result<Unit, Error> produces BadAdd {
  return Ok(unit())
}
`,
		},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			cp := checkInlineIRE(t, tc.src)
			res := CheckTagProofs(ctx, cp, z3)
			if len(res) != 1 || res[0].Status == "PROVED" {
				t.Fatalf("expected %s not to be PROVED, got %+v", tc.name, res)
			}
		})
	}

	// Short-circuit guarded division remains PROVED.
	cpGood := checkInlineIRE(t, `
tag SafeDiv(a: int, b: int) proves (b > 0 && a / b >= 0)
flow f(a: int, b: int) -> Result<Unit, Error> produces SafeDiv(a, b) {
  if a < 0 || b <= 0 { return Err(error("bad")) }
  return Ok(unit())
}
`)
	res := CheckTagProofs(ctx, cpGood, z3)
	if len(res) != 1 || res[0].Status != "PROVED" {
		t.Fatalf("expected guarded SafeDiv to be PROVED, got %+v", res)
	}
}

// F6: Unreachable nondet of an uninhabited type must not emit an unconditional (assert false).
func TestF6GuardedNondetTypeAssertionNoExFalso(t *testing.T) {
	z3 := requireZ3(t)
	ctx := context.Background()

	cp := checkInlineIRE(t, `
type Empty = string where prefix("a"), pattern("^b+$")
tag Impossible(x: int) proves (x > 999)
flow f(b: bool, x: int) -> Result<Unit, Error> produces Impossible(x) {
  if false {
    let e: Empty = Empty.parse("x")?
    if e != "" { return Err(error("unreachable")) }
  }
  if b {
    return Ok(unit())
  }
  return Err(error("no"))
}
`)
	u, _, _, errMsg := encodeFlowTagProof(cp, cp.Funcs["f"], cp.TagDecls["Impossible"], map[string]string{"x": "x"})
	if errMsg != "" {
		t.Fatalf("encodeFlowTagProof failed: %s", errMsg)
	}
	sawGuarded := false
	for _, a := range u.Assumptions {
		if strings.Contains(a, "nondet_") && strings.Contains(a, "str.prefixof") {
			if !strings.HasPrefix(a, "(assert (=> ") {
				t.Fatalf("expected nondet type constraint to be path-guarded, got %s", a)
			}
			sawGuarded = true
		}
	}
	if !sawGuarded {
		t.Fatalf("expected guarded nondet assumption for Empty in %v", u.Assumptions)
	}
	res := CheckTagProofs(ctx, cp, z3)
	if len(res) != 1 || res[0].Status == "PROVED" {
		t.Fatalf("expected unreachable uninhabited nondet not to prove Impossible via ex falso, got %+v", res)
	}
}

// F7: Surrogate code points and negated classes covering all of U+0000..U+2FFFF must fail closed.
func TestF7RegexSurrogatesAndPlaneLimitFailClosed(t *testing.T) {
	if _, reason := encodeRuneRanges([]rune{0xD800, 0xDFFF}); reason == "" {
		t.Fatal("expected surrogate range 0xD800..0xDFFF to be rejected")
	}
	if _, reason := encodeRuneRanges([]rune{0xD700, 0xE100}); reason == "" {
		t.Fatal("expected range crossing surrogate band 0xD700..0xE100 to be rejected")
	}
	if _, ok := smtRunesLiteral([]rune{0xD800}); ok {
		t.Fatal("expected smtRunesLiteral to reject surrogate rune U+D800")
	}
	if _, reason := regexToSMTLib(`^[^\x00-\x{2ffff}]$`); reason == "" {
		t.Fatal("expected negated class spanning U+0000..U+2FFFF to fail closed")
	}

	z3 := requireZ3(t)
	cp := checkInlineIRE(t, `
type Astral = string where pattern("^[^\\x00-\\x{2ffff}]$")
tag Never(s: Astral) proves (false)
flow f(s: Astral) -> Result<Unit, Error> produces Never(s) {
  return Ok(unit())
}
`)
	res := CheckTagProofs(context.Background(), cp, z3)
	if len(res) != 1 || res[0].Status != "UNVERIFIED" {
		t.Fatalf("expected Astral negated regex proof to fail closed to UNVERIFIED, got %+v", res)
	}
}

// F8: ProofLock rejects non-allowlisted solver names and enforces ProofLockPolicy.
func TestF8ProofLockAllowlistAndPolicy(t *testing.T) {
	z3 := requireZ3(t)
	ctx := context.Background()
	dir := t.TempDir()

	badLock := filepath.Join(dir, "bad.lock.json")
	content := `{"version": 1, "solver": "not-a-solver", "entries": []}`
	if err := os.WriteFile(badLock, []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadProofLock(badLock); err == nil {
		t.Fatal("expected LoadProofLock to reject unknown solver \"not-a-solver\"")
	}

	emptyVerLock := filepath.Join(dir, "empty_ver.lock.json")
	if err := os.WriteFile(emptyVerLock, []byte(`{"version": 1, "solver": "z3", "solver_version": "   ", "entries": []}`), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadProofLock(emptyVerLock); err == nil {
		t.Fatal("expected LoadProofLock to reject blank solver_version field")
	}

	cp := checkInlineIRE(t, `
type Small = int where 0..10
fn addOne(x: Small) -> int {
  return x + 1
}
`)
	pl, err := BuildProofLock(ctx, cp, z3)
	if err != nil {
		t.Fatalf("BuildProofLock failed: %v", err)
	}
	raw, err := FormatProofLockJSON(pl)
	if err != nil {
		t.Fatalf("FormatProofLockJSON failed: %v", err)
	}
	goodLock := filepath.Join(dir, "proof.lock.json")
	if err := os.WriteFile(goodLock, raw, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := VerifyProofLockWithPolicy(cp, goodLock, ProofLockPolicy{
		AllowedSolvers:  []string{"z3"},
		ExpectedVersion: pl.SolverVersion,
		RequireMetadata: true,
	}); err != nil {
		t.Fatalf("expected matching ProofLockPolicy to pass, got %v", err)
	}
	if err := VerifyProofLockWithPolicy(cp, goodLock, ProofLockPolicy{
		AllowedSolvers: []string{"cvc5"},
	}); err == nil {
		t.Fatal("expected mismatched AllowedSolvers policy to fail")
	}
	if err := VerifyProofLockWithPolicy(cp, goodLock, ProofLockPolicy{
		ExpectedVersion: "99.99.99-mismatch",
	}); err == nil {
		t.Fatal("expected mismatched ExpectedVersion policy to fail")
	}
}

// F14: One-shot solver output reporting unsat alongside non-zero exit or (error ...) must never yield PROVED.
func TestF14RejectUnsatWithErrorOrNonZeroExit(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX shell stub test")
	}
	dir := t.TempDir()
	unit := &FuncUnit{
		Name:      "stub_unit",
		Supported: true,
		Decls:     []string{"(declare-const x (_ BitVec 64))"},
		VCs:       []VC{{ID: "vc1", Kind: "overflow", Formula: "true"}},
	}

	nonZero := filepath.Join(dir, "fake-exit1.sh")
	if err := os.WriteFile(nonZero, []byte("#!/bin/sh\necho unsat\nexit 1\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	fr := CheckUnit(context.Background(), nonZero, unit)
	if fr.Status == "PROVED" {
		t.Fatalf("expected non-zero exit unsat to be rejected, got %+v", fr)
	}

	withErr := filepath.Join(dir, "fake-smterr.sh")
	if err := os.WriteFile(withErr, []byte("#!/bin/sh\necho unsat\necho '(error \"boom\")'\nexit 0\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	fr = CheckUnit(context.Background(), withErr, unit)
	if fr.Status == "PROVED" {
		t.Fatalf("expected unsat with (error ...) to be rejected, got %+v", fr)
	}
}

// F18, F19, F20, F21 regression checks.
func TestF18ToF21Helpers(t *testing.T) {
	// F18: unary minus on signed int variable may panic on MinInt64, so builtin tag proof must not claim COUNTEREXAMPLE without solver.
	cpF18 := checkInlineIRE(t, `
tag Pos(x: int) proves (x > 0)
flow f(x: int) -> Result<Unit, Error> produces Pos(x) {
  let y = -x
  let _ = y
  return Ok(unit())
}
`)
	resF18 := CheckTagProofs(context.Background(), cpF18, "")
	if len(resF18) != 1 || resF18[0].Status != "UNVERIFIED" {
		t.Fatalf("expected unary minus on signed int ident to mark path unknown (UNVERIFIED without solver), got %+v", resF18)
	}

	// F19: distinct non-ASCII identifiers must not collide after sanitization.
	a := sanitizeIdent("α")
	b := sanitizeIdent("β")
	if a == b {
		t.Fatalf("expected distinct sanitized identifiers for α and β, both gave %q", a)
	}
	if sanitizeIdent("plain_ident_1") != "plain_ident_1" {
		t.Fatalf("expected pure ASCII ident unchanged, got %q", sanitizeIdent("plain_ident_1"))
	}

	// F20: Windows .exe and versioned z3 binaries normalize cleanly.
	for _, bin := range []string{"z3.exe", `C:\tools\Z3.EXE`, "/usr/bin/z3-4.13.0", "z3.5.4"} {
		kind, _, seed, inc := solverSpec(bin)
		if kind != "z3" || seed == nil || !inc {
			t.Fatalf("solverSpec(%q) = (%q, _, %v, %v), want z3 with seed and incremental=true", bin, kind, seed, inc)
		}
	}

	// F21: comment sanitizer strips CR/LF injection.
	if got := sanitizeSMTComment("a.ire\n(assert false)\r;ok"); strings.ContainsAny(got, "\r\n") {
		t.Fatalf("sanitizeSMTComment retained newline: %q", got)
	}
}
