package checker

import (
	"fmt"
	"math"
	"sort"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/interval"
	"probatio-ire/internal/types"
)

type CoerceKind int

const (
	CoerceNone CoerceKind = iota
	CoerceBoxNamed
	CoerceUnboxNamed
	CoerceWrapSome
	CoerceBoxAndSome
	CoerceUnwrapNarrowed
	CoerceIntToFloat
	CoerceEmptyList
	CoerceEmptyMap
)

type Coercion struct {
	Kind   CoerceKind
	Target *types.Type
}

type ConstVal struct {
	Kind  ast.LitKind
	Str   string
	Int   int64
	Float float64
	Bool  bool
}

type SchemaField struct {
	Path     string
	Type     *types.Type
	Optional bool
	Pos      ast.Pos
}

type SchemaInfo struct {
	Name     string
	File     string
	Pos      ast.Pos
	Fields   []SchemaField
	FieldMap map[string]SchemaField
}

type ConstInfo struct {
	Name  string
	Type  *types.Type
	Decl  *ast.ConstDecl
	Value *ConstVal
}

type ExternInfo struct {
	Decl       *ast.ExternDecl
	Params     []*types.Type
	Return     *types.Type
	FromStdlib bool
}

type FuncInfo struct {
	Decl     *ast.FuncDecl
	Params   []*types.Type
	Return   *types.Type
	Reads    []string // canonical "Schema" or "Schema.a.b"
	Writes   []string
	Requires []string
	Consumes []string
	Produces []string
}

type SchemaReadInfo struct {
	Schema    string
	Key       string
	FieldType *types.Type
	Origin    string
}

type SchemaViewInfo struct {
	Schema string
	Allow  []string
	Origin string
}

type EmitInfo struct {
	Schema    string
	Kind      ast.EmitKind
	Key       string
	FieldType *types.Type
	Allow     []string
	Origin    string
}

type InvariantInfo struct {
	Decl     *ast.InvariantDecl
	ExprText string
	Schemas  []string
	OldReads []string
	NewReads []string
}

// TypeWidenInfo records a statically verified zero-cost explicit widen from From to To.
type TypeWidenInfo struct {
	From *types.Type
	To   *types.Type
}

type CheckedProgram struct {
	Program          *ast.Program
	Types            map[string]*types.Type
	TypeOrder        []string
	AcceptCounts     map[string]int
	RejectCounts     map[string]int
	Structs          map[string]*types.Type
	StructOrder      []string
	Opaques          map[string]*types.Type
	OpaqueOrder      []string
	OpaqueFromStdlib map[string]bool
	Schemas          map[string]*SchemaInfo
	SchemaOrder      []string
	Tags             map[string]bool
	TagParams        map[string]string
	TagParamNames    map[string][]string
	TagParamTypes    map[string][]*types.Type
	TagDecls         map[string]*ast.TagDecl
	TagProves        map[string]ast.Expr
	TagProvesText    map[string]string
	TagProvesReads   map[string][]string
	TagParents       map[string][]string // base tag -> sorted direct parent base tags (`scoped under`)
	TagDescendants   map[string][]string // base tag -> sorted transitive descendant base tags
	TagOrder         []string
	Terminals        [][]string
	Invariants       map[string]*InvariantInfo
	InvariantOrder   []string
	Consts           map[string]*ConstInfo
	ConstOrder       []string
	Externs          map[string]*ExternInfo
	ExternOrder      []string
	Funcs            map[string]*FuncInfo
	FuncOrder        []string
	CallGraph        map[string][]string

	ExprTypes              map[ast.Expr]*types.Type
	Coercions              map[ast.Expr]Coercion
	NarrowedIdents         map[*ast.IdentExpr]*types.Type
	SchemaReads            map[*ast.CallExpr]*SchemaReadInfo
	SchemaViews            map[*ast.CallExpr]*SchemaViewInfo
	EmitInfos              map[*ast.EmitStmt]*EmitInfo
	TypeParses             map[*ast.CallExpr]*types.Type
	TypeWidens             map[*ast.CallExpr]*TypeWidenInfo
	TryKinds               map[*ast.TryExpr]types.Kind
	MatchValueMode         map[*ast.MatchExpr]bool
	VarTypes               map[any]*types.Type
	PendingTags            map[*ast.CallExpr][]string
	EmitInvalidatedTags    map[*ast.EmitStmt][]string
	CallInvalidatedTags    map[*ast.CallExpr][]string
	CallConsumedTags       map[*ast.CallExpr][]string
	FuncDeferredTags       map[string][]DeferredTagSlot
	CallDeferredTarget     map[*ast.CallExpr][]DeferredTagSlot
	CallClearedDeferred    map[*ast.CallExpr][]DeferredTagSlot
	AssignClearedDeferred  map[*ast.AssignStmt][]DeferredTagSlot
	TryTransferredTags     map[*ast.TryExpr][]DeferredTagSlot
	MatchTransferredTags   map[*ast.MatchExpr][]DeferredTagSlot
	EmitWriteInvalidations map[*ast.EmitStmt]*WriteInvalidation
	CallWriteInvalidations map[*ast.CallExpr]*WriteInvalidation
	ProvedSafeOps          map[ast.Expr]bool
	CheckedOps             []ArithCheckRecord
	ExprIntervals          map[ast.Expr]interval.Interval
	IdentSymID             map[*ast.IdentExpr]int
	DeclSymID              map[any]int
	AssignSymID            map[*ast.AssignStmt]int
	Core                   *CoreProgram
	arithCertFuncs         map[string]*ArithCertFunc
}

func unionStrings(a, b []string) []string {
	seen := make(map[string]bool, len(a)+len(b))
	var out []string
	for _, s := range a {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	for _, s := range b {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	sort.Strings(out)
	return out
}

type sym struct {
	id              int
	valKey          string
	typ             *types.Type
	mutable         bool
	narrowedNonNone bool
	narrowedNone    bool
	constVal        *ConstVal
	nonEmpty        bool
	excludes        map[string]bool
	okTags          []tagFact // proof tags gained once this Result variable is matched as Ok(...)
}

func (s sym) clone() sym {
	cp := s
	if s.excludes != nil {
		cp.excludes = make(map[string]bool, len(s.excludes))
		for k, v := range s.excludes {
			cp.excludes[k] = v
		}
	}
	if s.okTags != nil {
		cp.okTags = make([]tagFact, len(s.okTags))
		for i, tf := range s.okTags {
			cp.okTags[i] = tf.clone()
		}
	}
	return cp
}

type scope struct {
	vars           map[string]sym
	tags           map[string]tagFact
	invalidated    map[string]string // base tag -> write target that invalidated it
	consumed       map[string]string // factKey -> consumer flow name
	consumedBase   map[string]string // base tag -> consumer flow name
	consumedInLoop map[string]string // factKey/base -> consumer flow name inside loop
}

func newScope() *scope {
	return &scope{
		vars:           make(map[string]sym),
		tags:           make(map[string]tagFact),
		invalidated:    make(map[string]string),
		consumed:       make(map[string]string),
		consumedBase:   make(map[string]string),
		consumedInLoop: make(map[string]string),
	}
}

func (sc *scope) clone() *scope {
	cp := newScope()
	for k, v := range sc.vars {
		cp.vars[k] = v.clone()
	}
	for k, v := range sc.tags {
		cp.tags[k] = v.clone()
	}
	for k, v := range sc.invalidated {
		cp.invalidated[k] = v
	}
	for k, v := range sc.consumed {
		cp.consumed[k] = v
	}
	for k, v := range sc.consumedBase {
		cp.consumedBase[k] = v
	}
	for k, v := range sc.consumedInLoop {
		cp.consumedInLoop[k] = v
	}
	return cp
}

func (sc *scope) clearTagLoss(fk, base string) {
	delete(sc.invalidated, base)
	delete(sc.consumed, fk)
	delete(sc.consumedBase, base)
	delete(sc.consumedInLoop, fk)
	delete(sc.consumedInLoop, base)
}

func constValEqual(a, b *ConstVal) bool {
	if a == nil || b == nil || a.Kind != b.Kind {
		return false
	}
	switch a.Kind {
	case ast.LitString:
		return a.Str == b.Str
	case ast.LitInt:
		return a.Int == b.Int
	case ast.LitFloat:
		return a.Float == b.Float && !math.IsNaN(a.Float)
	case ast.LitBool:
		return a.Bool == b.Bool
	}
	return false
}

func intersectStrings(lists [][]string) []string {
	if len(lists) == 0 || len(lists[0]) == 0 {
		return nil
	}
	if len(lists) == 1 {
		return append([]string(nil), lists[0]...)
	}
	seenAt := make(map[string]int, len(lists[0]))
	for _, item := range lists[0] {
		seenAt[item] = 0
	}
	for i := 1; i < len(lists); i++ {
		prev := i - 1
		matched := 0
		for _, x := range lists[i] {
			if st, ok := seenAt[x]; ok && st == prev {
				seenAt[x] = i
				matched++
			}
		}
		if matched == 0 {
			return nil
		}
	}
	want := len(lists) - 1
	var out []string
	for _, item := range lists[0] {
		if seenAt[item] == want {
			out = append(out, item)
		}
	}
	return out
}

func symInBranch(o *scope, name string, orig sym) (sym, bool) {
	os, ok := o.vars[name]
	if !ok || os.id != orig.id {
		// Inner branch shadowed `name` with a distinct lexical binding, leaving outer untouched
		// unless the outer binding was mutated prior to shadowing (conservatively clear mutable facts).
		if orig.mutable {
			cleared := orig.clone()
			cleared.narrowedNonNone = false
			cleared.narrowedNone = false
			cleared.constVal = nil
			cleared.nonEmpty = false
			cleared.excludes = nil
			cleared.okTags = nil
			cleared.valKey = ""
			return cleared, true
		}
		return orig, true
	}
	return os, true
}

func (sc *scope) intersectFrom(others []*scope, nextKey func() string) {
	if len(others) == 0 {
		return
	}
	for k, cur := range sc.vars {
		allNonNone := true
		allNone := true
		allNonEmpty := true
		first, _ := symInBranch(others[0], k, cur)
		sharedConst := first.constVal
		sharedValKey := first.valKey
		var tagLists [][]tagFact
		for i, o := range others {
			os, _ := symInBranch(o, k, cur)
			if !os.narrowedNonNone {
				allNonNone = false
			}
			if !os.narrowedNone {
				allNone = false
			}
			if !os.nonEmpty {
				allNonEmpty = false
			}
			if i > 0 && !constValEqual(sharedConst, os.constVal) {
				sharedConst = nil
			}
			if i > 0 && (sharedValKey == "" || os.valKey != sharedValKey) {
				sharedValKey = ""
			}
			tagLists = append(tagLists, os.okTags)
		}
		cur.narrowedNonNone = allNonNone
		cur.narrowedNone = allNone
		cur.nonEmpty = allNonEmpty
		cur.constVal = sharedConst
		if sharedValKey == "" && nextKey != nil {
			sharedValKey = nextKey()
		}
		cur.valKey = sharedValKey
		cur.okTags = intersectTagFacts(tagLists)
		if len(first.excludes) > 0 {
			inter := make(map[string]bool)
			for lit := range first.excludes {
				present := true
				for _, o := range others[1:] {
					os, _ := symInBranch(o, k, cur)
					if !os.excludes[lit] {
						present = false
						break
					}
				}
				if present {
					inter[lit] = true
				}
			}
			cur.excludes = inter
		} else {
			cur.excludes = nil
		}
		sc.vars[k] = cur
	}
	newTags := make(map[string]tagFact)
	for fk, tf := range others[0].tags {
		merged := tf.clone()
		all := true
		for _, o := range others[1:] {
			otf, ok := o.tags[fk]
			if !ok {
				all = false
				break
			}
			merged.readDeps = unionStrings(merged.readDeps, otf.readDeps)
			merged.originDeps = unionStrings(merged.originDeps, otf.originDeps)
			merged.borrowed = merged.borrowed || otf.borrowed
		}
		if all {
			newTags[fk] = merged
		}
	}
	sc.tags = newTags
	newInv := make(map[string]string)
	for _, o := range others {
		for b, w := range o.invalidated {
			if _, exists := newInv[b]; !exists {
				newInv[b] = w
			}
		}
	}
	sc.invalidated = newInv
	mergeStrMap := func(pick func(*scope) map[string]string) map[string]string {
		out := make(map[string]string)
		for _, o := range others {
			for k, val := range pick(o) {
				if _, exists := out[k]; !exists {
					out[k] = val
				}
			}
		}
		return out
	}
	sc.consumed = mergeStrMap(func(o *scope) map[string]string { return o.consumed })
	sc.consumedBase = mergeStrMap(func(o *scope) map[string]string { return o.consumedBase })
	sc.consumedInLoop = mergeStrMap(func(o *scope) map[string]string { return o.consumedInLoop })
}

// replaceWith merges surviving state from a single nested scope strictly for
// bindings that already existed in sc (same lexical sym.id), preventing inner
// declarations from escaping or shadowing outer bindings' flow facts.
func (sc *scope) replaceWith(other *scope, nextKey func() string) {
	sc.intersectFrom([]*scope{other}, nextKey)
}

type envChecker struct {
	cp           *CheckedProgram
	diags        []diag.Diagnostic
	curFn        *FuncInfo
	inLoop       int
	synthSeq     int
	varSeq       int
	valSeq       int
	seenCall     map[string]map[string]bool
	pendingFacts map[*ast.CallExpr][]tagFact
}

func (ec *envChecker) nextValKey() string {
	ec.valSeq++
	return fmt.Sprintf("v#%d", ec.valSeq)
}

func (ec *envChecker) exprValKey(e ast.Expr, sc *scope) string {
	if e == nil {
		return ""
	}
	if id, ok := e.(*ast.IdentExpr); ok {
		if s, exists := sc.vars[id.Name]; exists {
			return s.valKey
		}
		if _, isConst := ec.cp.Consts[id.Name]; isConst {
			if cv, ok := ec.evalConst(id, sc); ok && cv != nil {
				return constValKey(cv)
			}
		}
		return ""
	}
	if cv, ok := ec.evalConst(e, sc); ok && cv != nil {
		return constValKey(cv)
	}
	return ""
}

func constValKey(cv *ConstVal) string {
	switch cv.Kind {
	case ast.LitString:
		return fmt.Sprintf("lit:s:%q", cv.Str)
	case ast.LitInt:
		return fmt.Sprintf("lit:i:%d", cv.Int)
	case ast.LitFloat:
		if math.IsNaN(cv.Float) {
			return "lit:f:nan"
		}
		return fmt.Sprintf("lit:f:%016x", math.Float64bits(cv.Float))
	case ast.LitBool:
		return fmt.Sprintf("lit:b:%t", cv.Bool)
	}
	return ""
}

// Check resolves, type-checks, runs accept/reject self-tests, and validates
// capabilities and proof tags across the entire parsed program.
func Check(prog *ast.Program) (*CheckedProgram, []diag.Diagnostic) {
	cp := &CheckedProgram{
		Program:                prog,
		Types:                  make(map[string]*types.Type),
		AcceptCounts:           make(map[string]int),
		RejectCounts:           make(map[string]int),
		Structs:                make(map[string]*types.Type),
		Opaques:                make(map[string]*types.Type),
		OpaqueFromStdlib:       make(map[string]bool),
		Schemas:                make(map[string]*SchemaInfo),
		Tags:                   make(map[string]bool),
		Invariants:             make(map[string]*InvariantInfo),
		Consts:                 make(map[string]*ConstInfo),
		Externs:                make(map[string]*ExternInfo),
		Funcs:                  make(map[string]*FuncInfo),
		CallGraph:              make(map[string][]string),
		ExprTypes:              make(map[ast.Expr]*types.Type),
		Coercions:              make(map[ast.Expr]Coercion),
		NarrowedIdents:         make(map[*ast.IdentExpr]*types.Type),
		SchemaReads:            make(map[*ast.CallExpr]*SchemaReadInfo),
		SchemaViews:            make(map[*ast.CallExpr]*SchemaViewInfo),
		EmitInfos:              make(map[*ast.EmitStmt]*EmitInfo),
		TypeParses:             make(map[*ast.CallExpr]*types.Type),
		TypeWidens:             make(map[*ast.CallExpr]*TypeWidenInfo),
		TryKinds:               make(map[*ast.TryExpr]types.Kind),
		MatchValueMode:         make(map[*ast.MatchExpr]bool),
		VarTypes:               make(map[any]*types.Type),
		TagParams:              make(map[string]string),
		TagParamNames:          make(map[string][]string),
		TagParamTypes:          make(map[string][]*types.Type),
		TagDecls:               make(map[string]*ast.TagDecl),
		TagProves:              make(map[string]ast.Expr),
		TagProvesText:          make(map[string]string),
		TagProvesReads:         make(map[string][]string),
		TagParents:             make(map[string][]string),
		TagDescendants:         make(map[string][]string),
		PendingTags:            make(map[*ast.CallExpr][]string),
		EmitInvalidatedTags:    make(map[*ast.EmitStmt][]string),
		CallInvalidatedTags:    make(map[*ast.CallExpr][]string),
		CallConsumedTags:       make(map[*ast.CallExpr][]string),
		FuncDeferredTags:       make(map[string][]DeferredTagSlot),
		CallDeferredTarget:     make(map[*ast.CallExpr][]DeferredTagSlot),
		CallClearedDeferred:    make(map[*ast.CallExpr][]DeferredTagSlot),
		AssignClearedDeferred:  make(map[*ast.AssignStmt][]DeferredTagSlot),
		TryTransferredTags:     make(map[*ast.TryExpr][]DeferredTagSlot),
		MatchTransferredTags:   make(map[*ast.MatchExpr][]DeferredTagSlot),
		EmitWriteInvalidations: make(map[*ast.EmitStmt]*WriteInvalidation),
		CallWriteInvalidations: make(map[*ast.CallExpr]*WriteInvalidation),
		ProvedSafeOps:          make(map[ast.Expr]bool),
		ExprIntervals:          make(map[ast.Expr]interval.Interval),
		IdentSymID:             make(map[*ast.IdentExpr]int),
		DeclSymID:              make(map[any]int),
		AssignSymID:            make(map[*ast.AssignStmt]int),
	}
	ec := &envChecker{cp: cp, seenCall: make(map[string]map[string]bool), pendingFacts: make(map[*ast.CallExpr][]tagFact)}
	ec.collectNames(prog)
	ec.resolveDeclarations(prog)
	ec.runAcceptRejectTests(prog)
	ec.checkConsts(prog)
	ec.checkTagProvesContracts()
	ec.checkInvariantDecls()
	ec.checkFuncBodies(prog)
	cp.Core = BuildCoreProgram(cp)
	runIntervalAnalysis(cp, &ec.diags)
	diag.Sort(ec.diags)
	return cp, ec.diags
}

func (ec *envChecker) err(pos ast.Pos, code, rule string, cat diag.Category, symName, hint, format string, args ...any) {
	ec.diags = append(ec.diags, diag.Diagnostic{
		File:     pos.File,
		Line:     pos.Line,
		Col:      pos.Col,
		Code:     code,
		Rule:     rule,
		Category: cat,
		Symbol:   symName,
		Message:  fmt.Sprintf(format, args...),
		Hint:     hint,
	})
}

// --- Helpers ---

func (ec *envChecker) symName() string {
	if ec.curFn != nil {
		return ec.curFn.Decl.Name
	}
	return ""
}

func (ec *envChecker) recordEdge(callee string) {
	if ec.curFn == nil {
		return
	}
	from := ec.curFn.Decl.Name
	set, ok := ec.seenCall[from]
	if !ok {
		set = make(map[string]bool)
		ec.seenCall[from] = set
	}
	if !set[callee] {
		set[callee] = true
		ec.cp.CallGraph[from] = append(ec.cp.CallGraph[from], callee)
	}
}

func flattenSchemaChain(e ast.Expr, schemas map[string]*SchemaInfo) (*SchemaInfo, string, bool) {
	var parts []string
	cur := e
	for {
		fe, ok := cur.(*ast.FieldExpr)
		if !ok {
			break
		}
		parts = append(parts, fe.Field)
		cur = fe.X
	}
	id, ok := cur.(*ast.IdentExpr)
	if !ok || len(parts) == 0 {
		return nil, "", false
	}
	sc, exists := schemas[id.Name]
	if !exists {
		return nil, "", false
	}
	for i, j := 0, len(parts)-1; i < j; i, j = i+1, j-1 {
		parts[i], parts[j] = parts[j], parts[i]
	}
	return sc, strings.Join(parts, "."), true
}

func isNoneExpr(e ast.Expr) bool {
	id, ok := e.(*ast.IdentExpr)
	return ok && id.Name == "None"
}

func isSomeExpr(e ast.Expr) bool {
	c, ok := e.(*ast.CallExpr)
	if !ok {
		return false
	}
	id, ok := c.Fun.(*ast.IdentExpr)
	return ok && id.Name == "Some"
}

func litToConst(l ast.Literal) *ConstVal {
	return &ConstVal{Kind: l.Kind, Str: l.Str, Int: l.Int, Float: l.Float, Bool: l.Bool}
}

func constMatchesUnion(u *types.Type, cv *ConstVal) bool {
	if cv.Kind == ast.LitString {
		ok, _ := u.CheckString(cv.Str)
		return ok
	}
	if cv.Kind == ast.LitInt {
		ok, _ := u.CheckInt(cv.Int)
		return ok
	}
	return false
}

func formatConstVal(cv *ConstVal) string {
	return types.FormatLiteral(ast.Literal{Kind: cv.Kind, Str: cv.Str, Int: cv.Int, Float: cv.Float, Bool: cv.Bool})
}

func litMatchesPrimitive(lk ast.LitKind, pk types.Kind) bool {
	return (lk == ast.LitString && pk == types.KString) ||
		(lk == ast.LitInt && pk == types.KInt) ||
		(lk == ast.LitFloat && pk == types.KFloat) ||
		(lk == ast.LitBool && pk == types.KBool)
}

func capString(c ast.CapRef) string {
	if c.Key == "" {
		return c.Schema
	}
	return c.Schema + "." + c.Key
}

func splitCap(s string) (string, string) {
	if idx := strings.IndexByte(s, '.'); idx >= 0 {
		return s[:idx], s[idx+1:]
	}
	return s, ""
}

func capCovers(granted []string, schema, key string) bool {
	for _, g := range granted {
		gs, gk := splitCap(g)
		if gs != schema {
			continue
		}
		if gk == "" || key == gk || (key != "" && strings.HasPrefix(key, gk+".")) {
			return true
		}
	}
	return false
}

func schemaWriteKeys(granted []string, schema string) []string {
	var out []string
	found := false
	for _, g := range granted {
		gs, gk := splitCap(g)
		if gs != schema {
			continue
		}
		found = true
		out = append(out, gk)
	}
	if !found {
		return nil
	}
	return out
}

func formatCaps(caps []string) string {
	if len(caps) == 0 {
		return "none"
	}
	return strings.Join(caps, ", ")
}

func isSchemaSupportedType(t *types.Type) bool {
	if t.Kind == types.KOption {
		t = t.Elem
	}
	switch t.Kind {
	case types.KString, types.KInt, types.KFloat, types.TBool.Kind, types.KNamed:
		return true
	}
	return false
}

func isBuiltinTypeName(name string) bool {
	switch name {
	case "Unit", "string", "int", "float64", "bool", "bytes", "uint64", "Error", "JsonVal", "JsonView", "List", "Map", "Result", "Option":
		return true
	}
	return false
}

func isBuiltinValueName(name string) bool {
	switch name {
	case "Some", "None", "Ok", "Err", "error", "unit", "len", "toString",
		"bytesFromString", "bytesToString", "bytesEqual", "uint64FromInt", "uint64ToInt",
		"jsonStr", "jsonInt", "jsonFloat", "jsonBool", "jsonNull",
		"print", "envArg", "envArgs", "true", "false":
		return true
	}
	return false
}

func (ec *envChecker) nextSymID() int {
	ec.varSeq++
	return ec.varSeq
}

func (ec *envChecker) unwrapIfNarrowed(expr ast.Expr, got *types.Type, sc *scope) *types.Type {
	if got != nil && got.Kind == types.KOption && sc != nil {
		if id, ok := expr.(*ast.IdentExpr); ok {
			if s, exists := sc.vars[id.Name]; exists && s.narrowedNonNone {
				ec.cp.NarrowedIdents[id] = got.Elem
				return got.Elem
			}
		}
	}
	return got
}

func isScalarEqualityKind(k types.Kind) bool {
	return k == types.KString || k == types.KInt || k == types.KFloat || k == types.KBool
}

func isNamedBaseScalarCompat(lt, rt *types.Type) bool {
	if lt == nil || rt == nil {
		return false
	}
	if lt.Kind == types.KNamed && rt.Kind != types.KNamed {
		return isScalarEqualityKind(lt.Base) && rt.Kind == lt.Base
	}
	if rt.Kind == types.KNamed && lt.Kind != types.KNamed {
		return isScalarEqualityKind(rt.Base) && lt.Kind == rt.Base
	}
	return false
}

func isComparableType(t *types.Type) bool {
	if t == nil {
		return true
	}
	switch t.Kind {
	case types.KInvalid, types.KUnit, types.KString, types.KInt, types.KUint64, types.KFloat, types.KBool, types.KError, types.KNamed:
		return true
	case types.KOption, types.KResult:
		return isComparableType(t.Elem)
	case types.KStruct:
		for _, f := range t.Fields {
			if !isComparableType(f.Type) {
				return false
			}
		}
		return true
	case types.KList, types.KMap, types.KJsonVal, types.KJsonView:
		return false
	}
	return false
}
