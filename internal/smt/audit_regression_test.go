package smt

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/types"
)

func TestS1StringOrderingRequiresBoundedBelowMaxRune(t *testing.T) {
	z3 := requireZ3(t)
	maxChar := string(rune(0x2FFFF))
	src := fmt.Sprintf(`
type OneChar = string where len(1..1)
tag IsMax(s: OneChar) proves (s == "%s")
flow check(s: OneChar) -> Result<Unit, Error>
  produces IsMax(s)
{
  if s >= "%s" {
    return Ok(unit())
  }
  return Err(error("too small"))
}
`, maxChar, maxChar)
	cp := checkInlineIRE(t, src)
	results := CheckTagProofs(context.Background(), cp, z3)
	if len(results) != 1 {
		t.Fatalf("expected 1 tag proof result, got %d: %+v", len(results), results)
	}
	if results[0].Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED for unbounded string ordering at U+2FFFF, got %+v", results[0])
	}
}

func TestS1BoundedStringOrderingAndPropagation(t *testing.T) {
	z3 := requireZ3(t)

	// Bounded params + concatenation + let + assign + if-phi + emit set all stay strictly below U+2FFFF.
	boundedSrc := `
type Lower = string where pattern("^[a-z]+$")
schema S @ "s.json" {
  cur: string
}
tag PickedBD proves (S.cur == "bd")
flow check(a: Lower, flag: bool) -> Result<Unit, Error>
  read S.cur
  write S.cur
  produces PickedBD
{
  var x: string = "a"
  if flag {
    x = "b"
  } else {
    x = "c"
  }
  let y: string = x + "d"
  emit S.cur.set(y)
  if S.cur.get()? < "cd" && a < "{" {
    return Ok(unit())
  }
  return Err(error("no"))
}
`
	cp := checkInlineIRE(t, boundedSrc)
	res := CheckTagProofs(context.Background(), cp, z3)
	if len(res) != 1 || res[0].Status != "PROVED" {
		t.Fatalf("expected PROVED for bounded string propagation, got %+v", res)
	}

	// Mixing an unbounded branch into an if-phi must drop boundedness and fail closed.
	mixedPhiSrc := `
type Lower = string where pattern("^[a-z]+$")
tag Small(s: string) proves (s == "a")
flow check(a: Lower, u: string, flag: bool) -> Result<Unit, Error>
  produces Small(u)
{
  var x: string = a
  if flag {
    x = u
  }
  if x < "m" {
    return Ok(unit())
  }
  return Err(error("no"))
}
`
	cp2 := checkInlineIRE(t, mixedPhiSrc)
	res2 := CheckTagProofs(context.Background(), cp2, z3)
	if len(res2) != 1 || res2[0].Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED when phi merges unbounded string, got %+v", res2)
	}

	// Vacuity checker rejects ordering on unbounded string parameter.
	oneCharType := &types.Type{
		Kind:        types.KNamed,
		Name:        "OneChar",
		Base:        types.KString,
		Constraints: []ast.Constraint{{Kind: "len", MinInt: 1, MaxInt: 1}},
	}
	lowerType := &types.Type{
		Kind:        types.KNamed,
		Name:        "Lower",
		Base:        types.KString,
		Constraints: []ast.Constraint{{Kind: "pattern", Arg: `^[a-z]+$`}},
	}
	mkVacCP := func(tagName string, pt *types.Type, op, lit string) *checker.CheckedProgram {
		id := &ast.IdentExpr{Name: "s"}
		pred := &ast.BinaryExpr{Op: op, X: id, Y: &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitString, Str: lit}}}
		return &checker.CheckedProgram{
			TagDecls:      map[string]*ast.TagDecl{tagName: {Name: tagName, Proves: pred}},
			TagParamNames: map[string][]string{tagName: {"s"}},
			TagParamTypes: map[string][]*types.Type{tagName: {pt}},
			IdentSymID:    map[*ast.IdentExpr]int{},
			ExprTypes:     map[ast.Expr]*types.Type{id: pt},
			Consts:        map[string]*checker.ConstInfo{},
		}
	}
	vac := CheckPredicateVacuity(context.Background(), mkVacCP("AboveMax", oneCharType, "<=", string(rune(0x2FFFF))), "AboveMax", z3)
	if vac.Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED vacuity for unbounded string ordering, got %+v", vac)
	}

	// Vacuity checker allows ordering on positively bounded string parameter.
	vac4 := CheckPredicateVacuity(context.Background(), mkVacCP("BelowBrace", lowerType, "<", "{"), "BelowBrace", z3)
	if vac4.Status != "VACUOUS_TRUE" {
		t.Fatalf("expected VACUOUS_TRUE for strictly bounded ASCII lowercase < '{', got %+v", vac4)
	}

	// Concatenation with an unbounded string drops boundedness.
	concatUnbounded := `
tag Small(u: string) proves (u == "a")
flow check(u: string) -> Result<Unit, Error>
  produces Small(u)
{
  let x: string = "a" + u
  if x < "b" {
    return Ok(unit())
  }
  return Err(error("no"))
}
`
	cp5 := checkInlineIRE(t, concatUnbounded)
	res5 := CheckTagProofs(context.Background(), cp5, z3)
	if len(res5) != 1 || res5[0].Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED when concatenating unbounded string before ordering, got %+v", res5)
	}

	// Literal U+2FFFF is rejected as ordering operand even against a bounded string.
	maxLitSrc := `
type Lower = string where pattern("^[a-z]+$")
tag BelowMax(a: Lower) proves (a == "a")
flow check(a: Lower) -> Result<Unit, Error>
  produces BelowMax(a)
{
  if a < "` + string(rune(0x2FFFF)) + `" {
    return Ok(unit())
  }
  return Err(error("no"))
}
`
	cp6 := checkInlineIRE(t, maxLitSrc)
	res6 := CheckTagProofs(context.Background(), cp6, z3)
	if len(res6) != 1 || res6[0].Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED when literal U+2FFFF participates in ordering, got %+v", res6)
	}
}

func TestS1RegexWildcardAndNegatedClassRequireSiblingBound(t *testing.T) {
	for _, pat := range []string{`^.$`, `^(?s).$`, `^[^0-9]+$`} {
		if _, reason := regexToSMTLib(pat); reason == "" {
			t.Fatalf("expected standalone regexToSMTLib(%q) to fail closed", pat)
		}
	}

	// Without sibling bound, assumption polarity omits negated class and records unsupported.
	_, unsup := encodeStringConstraints("s", []ast.Constraint{
		{Kind: "pattern", Arg: `^[^0-9]+$`},
	}, false)
	if len(unsup) == 0 {
		t.Fatal("expected unsupported note for unguarded negated class")
	}

	// With anchored positive regex sibling bound, negated class and wildcards are allowed.
	for _, pat := range []string{`^[^0-9]+$`, `^.+$`, `^(?s).+$`} {
		expr, u := encodeStringConstraints("s", []ast.Constraint{
			{Kind: "pattern", Arg: `^[a-z0-9]+$`},
			{Kind: "pattern", Arg: pat},
		}, false)
		if len(u) != 0 || expr == "true" {
			t.Fatalf("expected sibling positive regex to allow %q, got expr=%q unsup=%v", pat, expr, u)
		}
	}

	// With len(0..0) or max_len(0), wildcard/negated class is also safely bounded.
	for _, c := range []ast.Constraint{
		{Kind: "len", MinInt: 0, MaxInt: 0},
		{Kind: "max_len", MaxInt: 0},
	} {
		expr, u := encodeStringConstraints("s", []ast.Constraint{
			c,
			{Kind: "pattern", Arg: `^[^0-9]*$`},
		}, false)
		if len(u) != 0 || expr == "true" {
			t.Fatalf("expected %+v to allow negated class, got expr=%q unsup=%v", c, expr, u)
		}
	}

	// Unanchored sibling positive regex does NOT prove bound.
	_, uUnanchored := encodeStringConstraints("s", []ast.Constraint{
		{Kind: "pattern", Arg: `[a-z]+`},
		{Kind: "pattern", Arg: `^[^0-9]+$`},
	}, false)
	if len(uUnanchored) == 0 {
		t.Fatal("expected unanchored sibling regex NOT to unlock negated class")
	}

	// Goal polarity must never relax wildcards/negated classes.
	_, uGoal := encodeStringConstraints("s", []ast.Constraint{
		{Kind: "pattern", Arg: `^[a-z0-9]+$`},
		{Kind: "pattern", Arg: `^[^0-9]+$`},
	}, true)
	if len(uGoal) == 0 {
		t.Fatal("expected goal polarity to keep rejecting negated class")
	}
}

func TestS1BoundedStrSymsHavocAndIfSchemaMerge(t *testing.T) {
	fe := &flowEncoder{
		useNativeStrings: true,
		boundedStrSyms:   map[string]bool{"b": true},
	}
	if mergedIteBounded("cond", true, false) {
		t.Fatal("mergedIteBounded(cond, true, false) must be false")
	}
	if !mergedIteBounded("cond", true, true) {
		t.Fatal("mergedIteBounded(cond, true, true) must be true")
	}
	if !mergedIteBounded("true", true, false) {
		t.Fatal("mergedIteBounded(true, true, false) must be true")
	}
	if mergedIteBounded("false", true, false) {
		t.Fatal("mergedIteBounded(false, true, false) must be false")
	}
	if !fe.isBoundedStr("b") || fe.isBoundedStr("u") {
		t.Fatal("unexpected initial boundedStrSyms state")
	}
}

func TestP3EvalProvesBuiltinShortCircuitStrictness(t *testing.T) {
	cp := &checker.CheckedProgram{
		IdentSymID: make(map[*ast.IdentExpr]int),
		Consts:     make(map[string]*checker.ConstInfo),
	}
	st := &bState{
		vars:   make(map[int]symVal),
		schema: make(map[string]symVal),
	}
	unknownExpr := &ast.IdentExpr{Name: "opaque_flag"}
	falseExpr := &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitBool, Bool: false}}
	trueExpr := &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitBool, Bool: true}}

	andExpr := &ast.BinaryExpr{Op: "&&", X: unknownExpr, Y: falseExpr}
	if got := evalProvesBuiltin(cp, andExpr, nil, st); got != triUnknown {
		t.Fatalf("expected unknown && false == triUnknown, got %v", got)
	}
	orExpr := &ast.BinaryExpr{Op: "||", X: unknownExpr, Y: trueExpr}
	if got := evalProvesBuiltin(cp, orExpr, nil, st); got != triUnknown {
		t.Fatalf("expected unknown || true == triUnknown, got %v", got)
	}
	// Known left side still short-circuits.
	if got := evalProvesBuiltin(cp, &ast.BinaryExpr{Op: "&&", X: falseExpr, Y: unknownExpr}, nil, st); got != triFalse {
		t.Fatalf("expected false && unknown == triFalse, got %v", got)
	}
	if got := evalProvesBuiltin(cp, &ast.BinaryExpr{Op: "||", X: trueExpr, Y: unknownExpr}, nil, st); got != triTrue {
		t.Fatalf("expected true || unknown == triTrue, got %v", got)
	}
}

func TestP3ShadowedLenOkErrRejected(t *testing.T) {
	lenID := &ast.IdentExpr{Name: "len"}
	okID := &ast.IdentExpr{Name: "Ok"}
	errID := &ast.IdentExpr{Name: "Err"}
	strLit := &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitString, Str: "abc"}}

	lenCall := &ast.CallExpr{Fun: lenID, Args: []ast.Expr{strLit}}
	okCall := &ast.CallExpr{Fun: okID, Args: []ast.Expr{strLit}}
	errCall := &ast.CallExpr{Fun: errID, Args: []ast.Expr{strLit}}

	cpBuiltin := &checker.CheckedProgram{
		IdentSymID: map[*ast.IdentExpr]int{},
		ExprTypes:  map[ast.Expr]*types.Type{strLit: types.TString},
	}
	if _, ok := matchStringLenCall(cpBuiltin, lenCall); !ok {
		t.Fatal("expected unshadowed len to match")
	}
	if !isOkConstructor(cpBuiltin, okCall) || !isErrConstructor(cpBuiltin, errCall) {
		t.Fatal("expected unshadowed Ok/Err to match")
	}

	cpShadowed := &checker.CheckedProgram{
		IdentSymID: map[*ast.IdentExpr]int{
			lenID: 11,
			okID:  12,
			errID: 13,
		},
		ExprTypes: map[ast.Expr]*types.Type{strLit: types.TString},
	}
	if _, ok := matchStringLenCall(cpShadowed, lenCall); ok {
		t.Fatal("expected shadowed len (IdentSymID != 0) to be rejected")
	}
	if isOkConstructor(cpShadowed, okCall) {
		t.Fatal("expected shadowed Ok (IdentSymID != 0) to be rejected")
	}
	if isErrConstructor(cpShadowed, errCall) {
		t.Fatal("expected shadowed Err (IdentSymID != 0) to be rejected")
	}
}

func checkOverlapSchemaIRE(t *testing.T, src string) *checker.CheckedProgram {
	t.Helper()
	f, pds := parser.ParseSource("overlap.ire", src)
	if len(pds) > 0 {
		t.Fatalf("unexpected parse diagnostics: %+v", pds)
	}
	cp, cds := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cds) == 0 {
		t.Fatal("expected E_SCHEMA_OVERLAP diagnostic for overlapping schema paths")
	}
	for _, d := range cds {
		if d.Code != "E_SCHEMA_OVERLAP" {
			t.Fatalf("unexpected checker diagnostic (expected only E_SCHEMA_OVERLAP): %+v", d)
		}
	}
	if cp.Core == nil {
		t.Fatal("expected Core IR to be built even with E_SCHEMA_OVERLAP")
	}
	if verrs := checker.ValidateCoreProgram(cp, cp.Core); len(verrs) > 0 {
		t.Fatalf("ValidateCoreProgram failed: %v", verrs)
	}
	return cp
}

func TestP3EmitSetHavocsOverlappingSchemaCoreIR(t *testing.T) {
	// Control case: setting S.cfg.mode without overwriting parent S.cfg proves ModeSafe via builtin path.
	cleanSrc := `
schema S @ "s.json" {
  cfg: string
  cfg.mode: string
}
tag ModeSafe proves (S.cfg.mode == "safe")
flow overwrite() -> Result<Unit, Error>
  read S.cfg.mode
  write S.cfg.mode
  produces ModeSafe
{
  emit S.cfg.mode.set("safe")
  return Ok(unit())
}
`
	cpClean := checkOverlapSchemaIRE(t, cleanSrc)
	fiClean := cpClean.Funcs["overwrite"]
	tdClean := cpClean.TagDecls["ModeSafe"]
	if triRes, _, _ := tryBuiltinTagProof(cpClean, fiClean, tdClean.Proves, nil); triRes != triTrue {
		t.Fatalf("control case expected builtin triTrue when only S.cfg.mode is set, got %v", triRes)
	}

	// Overlapping parent write S.cfg must havoc child S.cfg.mode in both builtin and SMT encoders.
	overlapSrc := `
schema S @ "s.json" {
  cfg: string
  cfg.mode: string
}
tag ModeSafe proves (S.cfg.mode == "safe")
flow overwrite() -> Result<Unit, Error>
  read S.cfg.mode
  write S.cfg.mode, S.cfg
  produces ModeSafe
{
  emit S.cfg.mode.set("safe")
  emit S.cfg.set("replaced")
  return Ok(unit())
}
`
	cpOverlap := checkOverlapSchemaIRE(t, overlapSrc)
	fiOverlap := cpOverlap.Funcs["overwrite"]
	tdOverlap := cpOverlap.TagDecls["ModeSafe"]
	if triRes, _, _ := tryBuiltinTagProof(cpOverlap, fiOverlap, tdOverlap.Proves, nil); triRes == triTrue {
		t.Fatal("builtin evaluator failed to havoc overlapping S.cfg.mode on EmitSet S.cfg")
	}
	u, _, unsupNotes, reason := encodeFlowTagProof(cpOverlap, fiOverlap, tdOverlap, nil)
	if reason != "" {
		t.Fatalf("encodeFlowTagProof unexpected reason: %s", reason)
	}
	hasHavocDecl := false
	for _, decl := range u.Decls {
		if strings.Contains(decl, "havoc_S_cfg_mode") {
			hasHavocDecl = true
			break
		}
	}
	if !hasHavocDecl {
		t.Fatalf("expected SMT encoder to introduce havoc_S_cfg_mode declaration, got decls: %v", u.Decls)
	}
	hasHavocNote := false
	for _, note := range unsupNotes {
		if strings.Contains(note, "schema write havoc") {
			hasHavocNote = true
			break
		}
	}
	if !hasHavocNote {
		t.Fatalf("expected unsupported note recording schema write havoc, got: %v", unsupNotes)
	}
}

func TestP3EmitSetHavocsOverlappingSchemaAndPreservesPrev(t *testing.T) {
	z3 := requireZ3(t)
	src := `
schema S @ "s.json" {
  cfg: string
  cfg.mode: string
}
tag ModeSafe proves (S.cfg.mode == "safe")
flow overwrite(flag: bool) -> Result<Unit, Error>
  read S.cfg.mode
  write S.cfg
  produces ModeSafe
{
  if S.cfg.mode.get()? == "safe" {
    if flag {
      emit S.cfg.set("replaced")
    }
    return Ok(unit())
  }
  return Err(error("unsafe"))
}
`
	cpCond := checkOverlapSchemaIRE(t, src)
	resCond := CheckTagProofs(context.Background(), cpCond, z3)
	if len(resCond) != 1 || resCond[0].Status == "PROVED" {
		t.Fatalf("expected overlapping emit set S.cfg to invalidate S.cfg.mode, got %+v", resCond)
	}

	// Direct sequential overwrite of S.cfg after setting S.cfg.mode on both builtin and SMT paths.
	seqSrc := `
schema S @ "s.json" {
  cfg: string
  cfg.mode: string
}
tag ModeSafe proves (S.cfg.mode == "safe")
flow overwrite() -> Result<Unit, Error>
  read S.cfg.mode
  write S.cfg.mode, S.cfg
  produces ModeSafe
{
  emit S.cfg.mode.set("safe")
  emit S.cfg.set("replaced")
  return Ok(unit())
}
`
	cpSeq := checkOverlapSchemaIRE(t, seqSrc)
	fiSeq := cpSeq.Funcs["overwrite"]
	tdSeq := cpSeq.TagDecls["ModeSafe"]
	if triRes, _, _ := tryBuiltinTagProof(cpSeq, fiSeq, tdSeq.Proves, nil); triRes == triTrue {
		t.Fatal("builtin evaluator failed to havoc overlapping S.cfg.mode on EmitSet S.cfg")
	}
	u, _, _, reason := encodeFlowTagProof(cpSeq, fiSeq, tdSeq, nil)
	if reason != "" {
		t.Fatalf("encodeFlowTagProof unexpected reason: %s", reason)
	}
	if fr := CheckUnit(context.Background(), z3, u); fr.Status == "PROVED" {
		t.Fatalf("SMT encoder failed to havoc overlapping S.cfg.mode on EmitSet S.cfg: %+v", fr)
	}

	// Conditional emit set on S.mode preserves S.mode's previous value on the inactive branch.
	srcPrev := `
schema S @ "s.json" {
  mode: string
}
tag ModeSafe proves (S.mode == "safe")
flow keep_or_set(flag: bool) -> Result<Unit, Error>
  read S.mode
  write S.mode
  produces ModeSafe
{
  if S.mode.get()? == "safe" {
    if flag {
      emit S.mode.set("safe")
    }
    return Ok(unit())
  }
  return Err(error("unsafe"))
}
`
	cpPrev := checkInlineIRE(t, srcPrev)
	resPrev := CheckTagProofs(context.Background(), cpPrev, z3)
	if len(resPrev) != 1 || resPrev[0].Status != "PROVED" {
		t.Fatalf("expected conditional emit set preserving prev to stay PROVED, got %+v", resPrev)
	}
}

func TestP3SampleTypeModelsOptionOrderAndAttemptCap(t *testing.T) {
	tmp := t.TempDir()
	logPath := filepath.Join(tmp, "calls.log")
	mock := buildMockExecutable(t, tmp, "sample-mock", fmt.Sprintf(`package main

import (
	"fmt"
	"io"
	"os"
	"strings"
)

func main() {
	inBytes, _ := io.ReadAll(os.Stdin)
	in := string(inBytes)
	f, _ := os.OpenFile(%q, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0644)
	if f != nil {
		_, _ = f.WriteString("CALL\n")
		_ = f.Close()
	}
	if strings.Contains(in, "(get-value") {
		optIdx := strings.Index(in, "(set-option :produce-models true)")
		logicIdx := strings.Index(in, "(set-logic ")
		if optIdx < 0 || logicIdx < 0 || optIdx > logicIdx {
			fmt.Println("(error \"set-option must precede set-logic\")")
			return
		}
		// Always return an unparseable/surrogate string so formatted model is skipped and attempt cap triggers.
		fmt.Println("sat")
		fmt.Println("((v \"\\u{d800}\"))")
		return
	}
	fmt.Println("sat")
}
`, logPath))

	status, models, detail := SampleTypeModels(context.Background(), mock, types.TString, 1)
	if status != "SAT" || len(models) != 0 {
		t.Fatalf("unexpected SampleTypeModels result: status=%q models=%v detail=%q", status, models, detail)
	}
	rawLog, err := os.ReadFile(logPath)
	if err != nil {
		t.Fatal(err)
	}
	calls := len(strings.Split(strings.TrimSpace(string(rawLog)), "\n"))
	// 1 initial check-sat + max(1*4, 8) = 8 sampling attempts = 9 total calls.
	if calls != 9 {
		t.Fatalf("expected 1 initial check + 8 capped sampling attempts (9 calls), got %d", calls)
	}
}

func TestP3SMTGoHardening(t *testing.T) {
	// 1. matchCanonicalSolver tightening.
	valid := [][2]string{
		{"z3", "z3"},
		{"z3.exe", "z3"},
		{"Z3.EXE", "z3"},
		{"z3-4.13.0", "z3"},
		{"z3.5.4", "z3"},
		{"cvc5-1.2.0", "cvc5"},
	}
	for _, tc := range valid {
		if !matchCanonicalSolver(tc[0], tc[1]) {
			t.Errorf("expected matchCanonicalSolver(%q, %q) == true", tc[0], tc[1])
		}
	}
	invalid := [][2]string{
		{"z3-fake", "z3"},
		{"z3-stub", "z3"},
		{"cvc5.sh", "cvc5"},
		{"z3.sh", "z3"},
		{"z3-", "z3"},
		{"z3.", "z3"},
		{"z3..1", "z3"},
	}
	for _, tc := range invalid {
		if matchCanonicalSolver(tc[0], tc[1]) {
			t.Errorf("expected matchCanonicalSolver(%q, %q) == false", tc[0], tc[1])
		}
	}

	// 2. sanitizeIdent _u escaping injectivity while preserving plain ASCII names.
	if got := sanitizeIdent("plain_ident_1"); got != "plain_ident_1" {
		t.Fatalf("expected plain_ident_1 unchanged, got %q", got)
	}
	nonASCII := "α"
	san := sanitizeIdent(nonASCII)
	if sanitizeIdent(san) == san {
		t.Fatalf("expected sanitizeIdent to be injective against forged hash suffix %q", san)
	}
	if sanitizeIdent("a_ub") == sanitizeIdent("a_uub") {
		t.Fatal("expected distinct outputs for a_ub and a_uub")
	}

	// 3. unescapeSMTString and formatSMTValue reject UTF-16 surrogates.
	for _, raw := range []string{`"\u{d800}"`, `"\u{dfff}"`, `"\ud800"`, `"\udc01"`} {
		if s, ok := unescapeSMTString(raw); ok {
			t.Fatalf("expected unescapeSMTString(%s) to fail, got %q", raw, s)
		}
		if s, ok := formatSMTValue(raw, "String"); ok {
			t.Fatalf("expected formatSMTValue(%s, String) to fail, got %q", raw, s)
		}
		if s, ok := decodeSMTStringLiteral(raw); ok {
			t.Fatalf("expected decodeSMTStringLiteral(%s) to fail, got %q", raw, s)
		}
	}
	if s, ok := unescapeSMTString(`"hi\u{21}""x"`); !ok || s != `hi!"x` {
		t.Fatalf("unexpected valid unescapeSMTString result: %q ok=%v", s, ok)
	}

	// 4. ReturnStmt calls e.unsup when typeConstraintExpr returns !ok.
	retType := &types.Type{
		Kind:        types.KNamed,
		Name:        "WeirdInt",
		Base:        types.KInt,
		Constraints: []ast.Constraint{{Kind: "custom_unsupported"}},
	}
	retExpr := &ast.LitExpr{Lit: ast.Literal{Kind: ast.LitInt, Int: 1}}
	enc := &encoder{
		cp:        &checker.CheckedProgram{},
		fi:        &checker.FuncInfo{Return: retType},
		hasRetVal: true,
		retSort:   "(_ BitVec 64)",
		symSort:   map[int]string{},
		reasonSet: map[string]bool{},
	}
	st := &state{vars: map[int]string{}, temps: map[string]string{}, retVal: bv64(0), returned: "false"}
	enc.encodeCoreStmts([]checker.CoreStmt{{
		Op:   checker.CoreOpReturn,
		Pos:  retExpr.GetPos(),
		Args: []checker.CoreAtom{{Kind: checker.CoreAtomLit, Lit: retExpr.Lit, Type: types.TInt}},
	}}, "true", st)
	if len(enc.reasons) == 0 {
		t.Fatal("expected unsupported return type constraint to record encoder reason")
	}

	// 5. Incremental sat with get-value error sexp must fail closed to UNVERIFIED.
	tmp := t.TempDir()
	fakeZ3 := buildMockExecutable(t, tmp, "z3-9.9.9", `package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"
)

func main() {
	sc := bufio.NewScanner(os.Stdin)
	for sc.Scan() {
		ln := strings.TrimSpace(sc.Text())
		switch {
		case ln == "(check-sat)":
			fmt.Println("sat")
		case strings.HasPrefix(ln, "(get-value"):
			fmt.Println("(error \"model is not available\")")
		case ln == "(exit)":
			return
		}
	}
}
`)
	u := &FuncUnit{
		Name:       "f",
		Supported:  true,
		ParamNames: []string{"x"},
		ParamSMT:   []string{"param_x"},
		ParamTypes: []string{"(_ BitVec 64)"},
		Decls:      []string{"(declare-const param_x (_ BitVec 64))"},
		VCs:        []VC{{ID: "vc_1", Formula: "false"}},
	}
	fr := CheckUnit(context.Background(), fakeZ3, u)
	if fr.Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED when incremental get-value returns error, got %+v", fr)
	}

	// 6. One-shot sat with get-value error sexp must fail closed to UNVERIFIED.
	fakeOneShot := buildMockExecutable(t, tmp, "oneshot-err", `package main

import (
	"fmt"
	"io"
	"os"
	"strings"
)

func main() {
	b, _ := io.ReadAll(os.Stdin)
	if strings.Contains(string(b), "(get-value") {
		fmt.Println("sat")
		fmt.Println("(error \"no model\")")
		return
	}
	fmt.Println("sat")
}
`)
	fr2 := CheckUnit(context.Background(), fakeOneShot, u)
	if fr2.Status != "UNVERIFIED" {
		t.Fatalf("expected UNVERIFIED when one-shot get-value returns error, got %+v", fr2)
	}

	// 7. runOneShotQuery caps output and times out quickly even if canceled.
	tctx, cancel := context.WithTimeout(context.Background(), 200*time.Millisecond)
	defer cancel()
	start := time.Now()
	_, _, _ = runOneShotQuery(tctx, "/bin/sh", []string{"-c", "sleep 5"}, "")
	if time.Since(start) > 4*time.Second {
		t.Fatalf("runOneShotQuery took too long after cancel: %v", time.Since(start))
	}
}

func TestP3ProofLockStrictAndPolicyAndBackslash(t *testing.T) {
	u := &FuncUnit{
		Name:      "f",
		Supported: true,
		VCs:       []VC{{ID: "vc_1", Kind: "overflow", Op: "+", Formula: "true"}},
	}
	s0, s1 := 0, 1
	cases := []struct {
		name    string
		results []FuncResult
	}{
		{
			name: "version_conflict",
			results: []FuncResult{
				{Name: "f", SolverVersion: "Z3 4.12.0", Results: []VCResult{{ID: "vc_1", Status: "PROVED"}}},
				{Name: "g", SolverVersion: "Z3 4.13.0"},
			},
		},
		{
			name: "flags_conflict",
			results: []FuncResult{
				{Name: "f", SolverFlags: []string{"-in", "-smt2"}, Results: []VCResult{{ID: "vc_1", Status: "PROVED"}}},
				{Name: "g", SolverFlags: []string{"-smt2"}},
			},
		},
		{
			name: "seed_conflict",
			results: []FuncResult{
				{Name: "f", SolverSeed: &s0, Results: []VCResult{{ID: "vc_1", Status: "PROVED"}}},
				{Name: "g", SolverSeed: &s1},
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := BuildProofLockFromResultsStrict("z3", []*FuncUnit{u}, tc.results); err == nil {
				t.Fatalf("expected strict proof lock build error for %s", tc.name)
			}
			pl := BuildProofLockFromResults("z3", []*FuncUnit{u}, tc.results)
			if len(pl.Entries) != 0 {
				t.Fatalf("expected empty lock on conflict for 1-return helper, got %+v", pl)
			}
		})
	}

	// Backslash path normalization in solver basename.
	pl, err := BuildProofLockFromResultsStrict(`C:\tools\bin\z3.exe`, []*FuncUnit{u}, []FuncResult{
		{Name: "f", SolverVersion: "Z3 4.13.0", SolverFlags: []string{"-in", "-smt2"}, SolverSeed: &s0, Results: []VCResult{{ID: "vc_1", Status: "PROVED"}}},
	})
	if err != nil {
		t.Fatalf("unexpected strict error: %v", err)
	}
	if pl.Solver != "z3.exe" {
		t.Fatalf("expected normalized solver basename z3.exe, got %q", pl.Solver)
	}

	// ApplyProofLockWithPolicy enforces solver provenance policy.
	z3 := requireZ3(t)
	cp := checkInlineIRE(t, `
type Small = int where 0..10
fn add(a: Small, b: Small) -> int {
  return a + b
}
`)
	lock, err := BuildProofLock(context.Background(), cp, z3)
	if err != nil {
		t.Fatalf("BuildProofLock: %v", err)
	}
	lockBytes, err := json.Marshal(lock)
	if err != nil {
		t.Fatal(err)
	}
	lockPath := filepath.Join(t.TempDir(), "proof.lock.json")
	if err := os.WriteFile(lockPath, lockBytes, 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := ApplyProofLockWithPolicy(cp, lockPath, ProofLockPolicy{AllowedSolvers: []string{"cvc5"}}); err == nil {
		t.Fatal("expected ApplyProofLockWithPolicy to reject disallowed solver")
	}
	if _, err := ApplyProofLockWithPolicy(cp, lockPath, ProofLockPolicy{AllowedSolvers: []string{"z3"}}); err != nil {
		t.Fatalf("expected ApplyProofLockWithPolicy to accept z3, got %v", err)
	}
}
