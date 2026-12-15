package checker

import (
	"math"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/interval"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/types"
)

func checkAuditSrc(t *testing.T, src string) (*CheckedProgram, []diag.Diagnostic) {
	t.Helper()
	f, pdiags := parser.ParseSource("audit.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("unexpected parse diagnostics: %+v", pdiags)
	}
	return Check(&ast.Program{Files: []*ast.File{f}})
}

func hasAuditDiag(ds []diag.Diagnostic, code string) bool {
	for _, d := range ds {
		if d.Code == code {
			return true
		}
	}
	return false
}

func TestAuditC1ConstIdentSymIDAndIntervalPass(t *testing.T) {
	cp, ds := checkAuditSrc(t, `
const A = 1
const B = 10

fn diff() -> int {
  return A - B
}

fn rel(x: int) -> int {
  if x >= A && x <= B {
    return x - A
  }
  return 0
}
`)
	if len(ds) != 0 {
		t.Fatalf("unexpected diagnostics: %+v", ds)
	}
	for id, sid := range cp.IdentSymID {
		if sid <= 0 {
			t.Fatalf("top-level const/ident %q unexpectedly recorded with non-positive symID %d", id.Name, sid)
		}
	}
	fn := cp.Funcs["diff"].Decl
	ret := fn.Body.Stmts[0].(*ast.ReturnStmt)
	gotIV, ok := cp.ExprIntervals[ret.Value]
	if !ok || gotIV.Lo.Int64() != -9 || gotIV.Hi.Int64() != -9 {
		t.Fatalf("expected A - B interval [-9, -9], got ok=%v iv=%v", ok, gotIV)
	}

	// Defensive check: interval pass ignores stale/zero SymID entries and still resolves consts.
	constAtomA := CoreAtom{Kind: CoreAtomConst, Name: "A", Const: cp.Consts["A"].Value, Type: types.TInt}
	constAtomB := CoreAtom{Kind: CoreAtomConst, Name: "B", Const: cp.Consts["B"].Value, Type: types.TInt}
	zeroSymAtom := CoreAtom{Kind: CoreAtomSym, Name: "A", SymID: 0, Type: types.TInt}
	a := &ivAnalyzer{cp: cp}
	if _, _, has := a.extractAtomOffset(zeroSymAtom, nil); has {
		t.Fatalf("extractAtomOffset must ignore symID == 0")
	}
	if k, isK := a.atomIntConstValue(constAtomA); !isK || k.Int64() != 1 {
		t.Fatalf("atomIntConstValue must resolve const atom, got (%v, %v)", k, isK)
	}
	env := newIVEnv()
	a.bindIfSymAtom(env, zeroSymAtom, interval.Const(99))
	if _, exists := env.vals[0]; exists {
		t.Fatalf("bindIfSymAtom must ignore symID == 0")
	}
	subIV, _ := a.evalCoreSubWithDiffs(constAtomA, constAtomB, interval.Const(1), interval.Const(10), env)
	if subIV.Lo.Int64() != -9 || subIV.Hi.Int64() != -9 {
		t.Fatalf("evalCoreSubWithDiffs must not alias distinct symID==0 consts to 0, got %v", subIV)
	}
	if _, outEnv := a.evalCoreMatch(&CoreStmt{
		Op:   CoreOpMatch,
		Args: []CoreAtom{constAtomA},
		Arms: []CoreArm{{
			Pattern: ast.Pattern{Kind: ast.PatLiterals, Literals: []ast.Literal{{Kind: ast.LitInt, Int: 1}}},
			Result:  &constAtomA,
		}},
	}, env); outEnv.vals[0].Lo != nil {
		t.Fatalf("evalCoreMatch must not write narrowed interval into symID == 0")
	}
}

func TestAuditG2AssignOkTagsNonEmptyAndSplitInvalidation(t *testing.T) {
	t.Run("assign_preserves_okTags", func(t *testing.T) {
		cp, ds := checkAuditSrc(t, `
tag Ticket

flow prod() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() consumes Ticket {}

flow run() -> Result<Unit, Error> {
  var r: Result<Unit, Error> = Ok(Unit)
  r = prod()
  r?
  spend()
  return Ok(Unit)
}
`)
		if len(ds) != 0 {
			t.Fatalf("expected reassigned Result binding to retain okTags, got %+v", ds)
		}
		if len(cp.FuncDeferredTags["run"]) != 1 {
			t.Fatalf("expected 1 deferred tag slot in run, got %+v", cp.FuncDeferredTags["run"])
		}
	})

	t.Run("assign_strips_colliding_deferred_okTags", func(t *testing.T) {
		_, ds := checkAuditSrc(t, `
tag Ticket

flow prod() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow spend() consumes Ticket {}

flow bad() -> Result<Unit, Error> {
  let r1 = prod()
  var r2: Result<Unit, Error> = Ok(Unit)
  r2 = prod()
  let _ = r2
  match r1 {
    Ok(_) => { spend() }
    Err(_) => {}
  }
  return Ok(Unit)
}
`)
		if !hasAuditDiag(ds, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER for overwritten deferred binding r1 on AssignStmt, got %+v", ds)
		}
	})

	t.Run("assign_refreshes_nonEmpty", func(t *testing.T) {
		_, ds := checkAuditSrc(t, `
type NonEmpty = string where nonempty

fn build(name: string) -> NonEmpty {
  var s = ""
  s = "hello " + name
  return s
}
`)
		if len(ds) != 0 {
			t.Fatalf("expected AssignStmt to refresh isGuaranteedNonEmpty, got %+v", ds)
		}
	})

	t.Run("deferred_only_invalidation_does_not_clobber_live", func(t *testing.T) {
		cp, ds := checkAuditSrc(t, `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Checked

flow checkA() -> Result<Unit, Error>
  read Cfg.a
  produces Checked
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow checkB() -> Result<Unit, Error>
  read Cfg.b
  produces Checked
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useChecked() requires Checked {}

flow run() -> Result<Unit, Error>
  read Cfg.a
  read Cfg.b
  write Cfg.a
{
  checkB()?
  let r = checkA()
  let _ = r
  emit Cfg.a.set("next")
  useChecked()
  return Ok(Unit)
}
`)
		if len(ds) != 0 {
			t.Fatalf("unexpected diagnostics: %+v", ds)
		}
		if len(cp.EmitInvalidatedTags) != 0 {
			t.Fatalf("expected no live EmitInvalidatedTags when only deferred r overlaps write, got %+v", cp.EmitInvalidatedTags)
		}
		foundDef := false
		for _, winv := range cp.EmitWriteInvalidations {
			if len(winv.LiveFull) > 0 || len(winv.LivePrune) > 0 {
				t.Fatalf("expected only deferred invalidation, got %+v", winv)
			}
			for _, slot := range winv.Deferred {
				if slot.VarName == "r" && slot.Base == "Checked" {
					foundDef = true
				}
			}
		}
		if !foundDef {
			t.Fatalf("expected deferred invalidation for (r, Checked), got %+v", cp.EmitWriteInvalidations)
		}
	})

	t.Run("selective_live_prune_for_parameterized_tag", func(t *testing.T) {
		cp, ds := checkAuditSrc(t, `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Verified(id: string)

flow verifyA(id: string) -> Result<Unit, Error>
  read Cfg.a
  produces Verified(id)
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow verifyB(id: string) -> Result<Unit, Error>
  read Cfg.b
  produces Verified(id)
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useVerified(id: string) requires Verified(id) {}

flow run(x: string, y: string) -> Result<Unit, Error>
  read Cfg.a
  read Cfg.b
  write Cfg.a
{
  verifyA(x)?
  verifyB(y)?
  emit Cfg.a.set("changed")
  useVerified(y)
  return Ok(Unit)
}
`)
		if len(ds) != 0 {
			t.Fatalf("unexpected diagnostics: %+v", ds)
		}
		foundPrune := false
		for _, winv := range cp.EmitWriteInvalidations {
			if len(winv.LiveFull) != 0 {
				t.Fatalf("expected selective prune instead of full clear, got %+v", winv)
			}
			deps := winv.LivePrune["Verified"]
			if len(deps) == 1 && deps[0] == "Cfg.a" {
				foundPrune = true
			}
		}
		if !foundPrune {
			t.Fatalf("expected LivePrune[Verified]=[Cfg.a], got %+v", cp.EmitWriteInvalidations)
		}
	})

	t.Run("selective_live_prune_in_loop_when_other_producer_in_body", func(t *testing.T) {
		cp, ds := checkAuditSrc(t, `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Verified(id: string)

flow verifyA(id: string) -> Result<Unit, Error>
  read Cfg.a
  produces Verified(id)
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow verifyB(id: string) -> Result<Unit, Error>
  read Cfg.b
  produces Verified(id)
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useVerified(id: string) requires Verified(id) {}

flow run(items: List<string>, x: string, y: string) -> Result<Unit, Error>
  read Cfg.a
  read Cfg.b
  write Cfg.a
{
  verifyA(x)?
  for _ in items {
    emit Cfg.a.set("next")
    verifyB(y)?
    useVerified(y)
  }
  return Ok(Unit)
}
`)
		if len(ds) != 0 {
			t.Fatalf("unexpected diagnostics: %+v", ds)
		}
		foundPrune := false
		for _, winv := range cp.EmitWriteInvalidations {
			if len(winv.LiveFull) != 0 {
				t.Fatalf("expected loop emit to use selective LivePrune, got %+v", winv)
			}
			if deps := winv.LivePrune["Verified"]; len(deps) == 1 && deps[0] == "Cfg.a" {
				foundPrune = true
			}
		}
		if !foundPrune {
			t.Fatalf("expected loop emit LivePrune[Verified]=[Cfg.a], got %+v", cp.EmitWriteInvalidations)
		}
	})

	t.Run("discard_and_unbound_calls_have_no_deferred_target", func(t *testing.T) {
		cp, ds := checkAuditSrc(t, `
tag Ticket

flow prod() -> Result<Unit, Error> produces Ticket {
  return Ok(Unit)
}

flow run() -> Result<Unit, Error> {
  let _ = prod()
  return prod()
}
`)
		if len(ds) != 0 {
			t.Fatalf("unexpected diagnostics: %+v", ds)
		}
		if len(cp.CallDeferredTarget) != 0 {
			t.Fatalf("expected no CallDeferredTarget for _ or unbound return call, got %+v", cp.CallDeferredTarget)
		}
	})
}

func TestAuditG3ValKeyNotCopiedAcrossCoercionOrNarrowing(t *testing.T) {
	t.Run("let_unbox_named_does_not_copy_valKey", func(t *testing.T) {
		_, ds := checkAuditSrc(t, `
type UserId = string
tag Checked(v: string)

flow verifyStr(v: string) produces Checked(v) {}
flow useStr(v: string) requires Checked(v) {}

flow bad(u: UserId) {
  let s: string = u
  verifyStr(u)
  useStr(s)
}
`)
		if !hasAuditDiag(ds, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER when copying valKey across CoerceUnboxNamed in let, got %+v", ds)
		}
	})

	t.Run("let_narrowed_option_does_not_copy_valKey", func(t *testing.T) {
		_, ds := checkAuditSrc(t, `
tag CheckedOpt(v: string?)
tag CheckedStr(v: string)

flow verifyStr(v: string) produces CheckedStr(v) {}
flow useStr(v: string) requires CheckedStr(v) {}

flow bad(opt: string?) {
  if opt != None {
    let s: string = opt
    verifyStr(opt)
    useStr(s)
  }
}
`)
		if !hasAuditDiag(ds, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER when copying valKey across narrowed option unwrap in let, got %+v", ds)
		}
	})

	t.Run("assign_coercion_does_not_copy_valKey", func(t *testing.T) {
		_, ds := checkAuditSrc(t, `
type UserId = string
tag Checked(v: string)

flow verifyStr(v: string) produces Checked(v) {}
flow useStr(v: string) requires Checked(v) {}

flow bad(u: UserId) {
  var s: string = "init"
  s = u
  verifyStr(u)
  useStr(s)
}
`)
		if !hasAuditDiag(ds, "E_FLOW_ORDER") {
			t.Fatalf("expected E_FLOW_ORDER when copying valKey across CoerceUnboxNamed in assign, got %+v", ds)
		}
	})

	t.Run("plain_uncoerced_alias_keeps_valKey", func(t *testing.T) {
		_, ds := checkAuditSrc(t, `
tag Checked(v: string)

flow verifyStr(v: string) produces Checked(v) {}
flow useStr(v: string) requires Checked(v) {}

flow good(a: string) {
  let b = a
  var c = ""
  c = b
  verifyStr(a)
  useStr(c)
}
`)
		if len(ds) != 0 {
			t.Fatalf("expected plain uncoerced alias to preserve valKey, got %+v", ds)
		}
	})
}

func TestAuditG4EqualityFallbackRestricted(t *testing.T) {
	badCases := []struct {
		name string
		src  string
		code string
	}{
		{
			name: "distinct_structs",
			src:  "struct A { x: int }\nstruct B { x: int }\nfn f(a: A, b: B) -> bool { return a == b }",
			code: "E_OP_TYPE",
		},
		{
			name: "distinct_options",
			src:  "fn f(a: int?, b: string?) -> bool { return a == b }",
			code: "E_OP_TYPE",
		},
		{
			name: "distinct_results",
			src:  "fn f(a: Result<int, Error>, b: Result<string, Error>) -> bool { return a == b }",
			code: "E_OP_TYPE",
		},
		{
			name: "distinct_named",
			src:  "type UserId = string\ntype OrderId = string\nfn f(u: UserId, o: OrderId) -> bool { return u == o }",
			code: "E_NOMINAL_MISMATCH",
		},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			_, ds := checkAuditSrc(t, tc.src)
			if !hasAuditDiag(ds, tc.code) {
				t.Fatalf("expected %s, got %+v", tc.code, ds)
			}
		})
	}

	_, ds := checkAuditSrc(t, `
type UserId = string
type Port = int where 1..65535
struct A { x: int }
fn ok(u: UserId, p: Port, a1: A, a2: A, o1: int?, o2: int?) -> bool {
  return u == "alice" && "bob" != u && p == 8080 && a1 == a2 && o1 == o2
}
`)
	if len(ds) != 0 {
		t.Fatalf("expected compatible equality comparisons to succeed, got %+v", ds)
	}
}

func TestAuditG5FormatExprPrecedenceAndAssociativity(t *testing.T) {
	ident := func(n string) *ast.IdentExpr { return &ast.IdentExpr{Name: n} }
	bin := func(op string, x, y ast.Expr) *ast.BinaryExpr { return &ast.BinaryExpr{Op: op, X: x, Y: y} }

	cases := []struct {
		expr ast.Expr
		want string
	}{
		{bin("-", ident("a"), bin("+", ident("b"), ident("c"))), "a - (b + c)"},
		{bin("-", ident("a"), bin("-", ident("b"), ident("c"))), "a - (b - c)"},
		{bin("+", ident("a"), bin("+", ident("b"), ident("c"))), "a + (b + c)"},
		{bin("/", ident("a"), bin("*", ident("b"), ident("c"))), "a / (b * c)"},
		{bin("*", ident("a"), bin("*", ident("b"), ident("c"))), "a * (b * c)"},
		{bin("&&", ident("a"), bin("&&", ident("b"), ident("c"))), "a && b && c"},
		{bin("||", ident("a"), bin("||", ident("b"), ident("c"))), "a || b || c"},
		{bin("-", bin("-", ident("a"), ident("b")), ident("c")), "a - b - c"},
		{bin("+", bin("+", ident("a"), ident("b")), ident("c")), "a + b + c"},
	}
	for _, tc := range cases {
		if got := ast.FormatExpr(tc.expr); got != tc.want {
			t.Errorf("FormatExpr got %q, want %q", got, tc.want)
		}
	}
}

func TestAuditP2FailClosedFFIAndTagProves(t *testing.T) {
	allowed := [][2]string{
		{"time", "Time"},
		{"time", "Duration"},
		{"net/netip", "Addr"},
		{"net/netip", "AddrPort"},
		{"net/netip", "Prefix"},
	}
	for _, pair := range allowed {
		if !isAllowedImmutableOpaqueValue(pair[0], pair[1]) {
			t.Errorf("expected %s.%s to be allowlisted", pair[0], pair[1])
		}
	}
	for _, pair := range [][2]string{
		{"encoding/csv", "Reader"},
		{"math/rand", "Rand"},
		{"bytes", "Buffer"},
		{"net/url", "URL"},
	} {
		if isAllowedImmutableOpaqueValue(pair[0], pair[1]) {
			t.Errorf("expected %s.%s to be rejected by allowlist", pair[0], pair[1])
		}
		_, ds := checkAuditSrc(t, `opaque type X = "`+pair[0]+`".`+pair[1])
		if !hasAuditDiag(ds, "E_FFI_OPAQUE_MUTABLE") {
			t.Errorf("expected E_FFI_OPAQUE_MUTABLE for %s.%s, got %+v", pair[0], pair[1], ds)
		}
	}

	for _, pkg := range []string{
		"syscall/js", "runtime", "runtime/debug", "runtime/cgo",
		"sync", "sync/atomic", "internal", "internal/abi",
	} {
		_, ds := checkAuditSrc(t, `extern fn "`+pkg+`".Foo() as foo`)
		if !hasAuditDiag(ds, "E_FFI_PKG") {
			t.Errorf("expected E_FFI_PKG for extern pkg %q, got %+v", pkg, ds)
		}
	}
	if _, ds := checkAuditSrc(t, `extern fn os.Getenv(k: string) -> string as getEnv`); len(ds) != 0 {
		t.Fatalf("expected os.Getenv to remain allowed, got %+v", ds)
	}

	// Tag proves int64 literal bounds
	_, dsOver := checkAuditSrc(t, `
schema S @ "s.json" { n: int }
tag Big proves (S.n == 9223372036854775808)
`)
	if !hasAuditDiag(dsOver, "E_OVERFLOW") {
		t.Fatalf("expected E_OVERFLOW in tag proves for >MaxInt64, got %+v", dsOver)
	}
	_, dsUnder := checkAuditSrc(t, `
schema S @ "s.json" { n: int }
tag Small proves (S.n == -9223372036854775809)
`)
	if !hasAuditDiag(dsUnder, "E_OVERFLOW") {
		t.Fatalf("expected E_OVERFLOW in tag proves for <MinInt64, got %+v", dsUnder)
	}
	_, dsBound := checkAuditSrc(t, `
schema S @ "s.json" { n: int }
tag Bounds proves (S.n >= -9223372036854775808 && S.n <= 9223372036854775807)
`)
	if len(dsBound) != 0 {
		t.Fatalf("expected exact int64 bounds in tag proves to pass, got %+v", dsBound)
	}

	// Tag proves equality compatibility
	_, dsBadEq := checkAuditSrc(t, `
type UserId = string
type OrderId = string
tag Bad(u: UserId, o: OrderId) proves (u == o)
`)
	if !hasAuditDiag(dsBadEq, "E_TAG_PROOF_TYPE") {
		t.Fatalf("expected E_TAG_PROOF_TYPE for UserId == OrderId in tag proves, got %+v", dsBadEq)
	}
	_, dsBadStruct := checkAuditSrc(t, `
struct A { x: int }
struct B { x: int }
tag Bad(a: A, b: B) proves (a == b)
`)
	if !hasAuditDiag(dsBadStruct, "E_TAG_PROOF_TYPE") {
		t.Fatalf("expected E_TAG_PROOF_TYPE for struct A == struct B in tag proves, got %+v", dsBadStruct)
	}
	_, dsBadList := checkAuditSrc(t, `
tag Bad(a: List<int>, b: List<int>) proves (a == b)
`)
	if !hasAuditDiag(dsBadList, "E_TAG_PROOF_TYPE") {
		t.Fatalf("expected E_TAG_PROOF_TYPE for List<int> == List<int> in tag proves, got %+v", dsBadList)
	}
	_, dsGoodNamed := checkAuditSrc(t, `
type Env = "prod" | "dev"
schema Service @ "svc.json" { env: Env }
tag IsProd proves (Service.env == "prod")
`)
	if len(dsGoodNamed) != 0 {
		t.Fatalf("expected Service.env == \"prod\" in tag proves to pass, got %+v", dsGoodNamed)
	}
}

func TestAuditP6HardeningFixes(t *testing.T) {
	// 1. valKey assigned in ForInStmt and all three bindPattern arms.
	_, ds := checkAuditSrc(t, `
tag Seen(s: string)
tag SeenErr(e: Error)

flow mark(s: string) produces Seen(s) {}
flow use(s: string) requires Seen(s) {}
flow markErr(e: Error) produces SeenErr(e) {}
flow useErr(e: Error) requires SeenErr(e) {}

flow run(items: List<string>, opt: string?, res: Result<string, Error>) {
  for item in items {
    mark(item)
    use(item)
  }
  match opt {
    Some(v) => {
      mark(v)
      use(v)
    }
    None => {}
  }
  match res {
    Ok(okv) => {
      mark(okv)
      use(okv)
    }
    Err(errv) => {
      markErr(errv)
      useErr(errv)
    }
  }
}
`)
	if len(ds) != 0 {
		t.Fatalf("expected ForInStmt and bindPattern bindings to receive fresh valKeys, got %+v", ds)
	}

	// 2. parseUnary depth guard prevents unbounded recursion.
	deepBang := "fn f() -> bool { return " + strings.Repeat("!", 400) + "true }"
	if _, pdiags := parser.ParseSource("deep.ire", deepBang); len(pdiags) == 0 {
		t.Fatalf("expected parse depth error for deeply nested unary '!'")
	}
	deepNeg := "fn f() -> int { return " + strings.Repeat("-", 400) + "1 }"
	if _, pdiags := parser.ParseSource("deep_neg.ire", deepNeg); len(pdiags) == 0 {
		t.Fatalf("expected parse depth error for deeply nested unary '-'")
	}

	// 3. Option<Unit> rejected with E_OPT_UNIT.
	_, dsOptUnit := checkAuditSrc(t, `fn f(x: Option<Unit>) {}`)
	if !hasAuditDiag(dsOptUnit, "E_OPT_UNIT") {
		t.Fatalf("expected E_OPT_UNIT for Option<Unit>, got %+v", dsOptUnit)
	}

	// 4. CheckFloat unconditionally rejects NaN and Inf.
	unconstrained := &types.Type{Kind: types.KNamed, Name: "Num", Base: types.KFloat}
	for _, bad := range []float64{math.NaN(), math.Inf(1), math.Inf(-1)} {
		if ok, _ := unconstrained.CheckFloat(bad); ok {
			t.Fatalf("expected CheckFloat(%v) to fail for unconstrained float64 named type", bad)
		}
	}
	if ok, reason := unconstrained.CheckFloat(42.5); !ok {
		t.Fatalf("expected CheckFloat(42.5) to pass, got %s", reason)
	}

	// 5. Reject unsupported narrow element integer width hints on extern List/Map (including Option/Result).
	badExterns := []string{
		`extern pure fn bytes.Count(xs: List<int32>) -> int as bad1`,
		`extern pure fn bytes.Count(xs: List<rune>) -> int as bad2`,
		`extern pure fn bytes.Count(xs: List<uint8>) -> int as bad3`,
		`extern pure fn bytes.Count(xs: List<byte>) -> int as bad4`,
		`extern pure fn bytes.Count(m: Map<string, int32>) -> int as bad5`,
		`extern pure fn bytes.Count(m: Map<string, byte>) -> int as bad6`,
		`extern pure fn bytes.Count() -> List<int32> as bad7`,
		`extern pure fn bytes.Count() -> Result<List<rune>, Error> from error as bad8`,
		`extern pure fn bytes.Count() -> Option<Map<string, uint8>> from bool as bad9`,
		`extern pure fn bytes.Count() -> List<byte>? from bool as bad10`,
		`extern pure fn bytes.Count(xs: List<int> as int32) -> int as bad11`,
	}
	for _, src := range badExterns {
		_, eds := checkAuditSrc(t, src)
		if !hasAuditDiag(eds, "E_FFI_TYPE") {
			t.Errorf("expected E_FFI_TYPE for %q, got %+v", src, eds)
		}
	}
	goodExterns := []string{
		`extern pure fn strings.Count(xs: List<int>) -> int as ok1`,
		`extern pure fn strings.Count(xs: List<int64>) -> int as ok2`,
		`extern pure fn strings.Count(m: Map<string, int>) -> int as ok3`,
		`extern pure fn strings.Count(m: Map<string, int64>) -> int as ok4`,
		`extern pure fn strings.Count() -> Result<List<int64>, Error> from error as ok5`,
		`extern pure fn strings.Count(x: int32) -> int as ok6`,
	}
	for _, src := range goodExterns {
		_, eds := checkAuditSrc(t, src)
		if len(eds) != 0 {
			t.Errorf("expected %q to pass, got %+v", src, eds)
		}
	}
}
