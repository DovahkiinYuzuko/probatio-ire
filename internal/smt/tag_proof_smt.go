package smt

import (
	"fmt"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"sort"
	"strings"
)

type coreTempMeta struct {
	schemaCap   string
	isOk        bool
	isErr       bool
	strLenArg   string
	intConst    int64
	hasIntConst bool
}

type flowEncoder struct {
	cp               *checker.CheckedProgram
	fi               *checker.FuncInfo
	td               *ast.TagDecl
	paramSubst       map[string]string
	useNativeStrings bool
	usesBV           bool
	seq              int
	vcSeq            int
	decls            []string
	assumptions      []string
	vcs              []VC
	paramNames       []string
	paramSMT         []string
	paramTypes       []string
	strIDs           map[string]int64
	strDecode        map[string]map[int64]string
	idToStr          map[int64]string
	nextStrID        int64
	symSort          map[int]string
	paramSyms        map[string]string
	paramSort        map[string]string
	paramTypeMap     map[string]*types.Type
	curAct           string
	boundedStrSyms   map[string]bool
	unsupportedNotes []string
	unsupportedSet   map[string]bool
	reason           string
}

func (e *flowEncoder) withAct(act string, fn func()) {
	prev := e.curAct
	e.curAct = act
	defer func() { e.curAct = prev }()
	fn()
}

func (e *flowEncoder) assertUnderCurAct(cond string) {
	if cond == "" || cond == "true" {
		return
	}
	if e.curAct == "" || e.curAct == "true" {
		e.assumptions = append(e.assumptions, fmt.Sprintf("(assert %s)", cond))
		return
	}
	if e.curAct == "false" {
		return
	}
	e.assumptions = append(e.assumptions, fmt.Sprintf("(assert (=> %s %s))", e.curAct, cond))
}

type flowState struct {
	vars     map[int]string
	schema   map[string]string
	temps    map[string]string
	tempMeta map[string]coreTempMeta
	returned string
}

func (s *flowState) clone() *flowState {
	c := &flowState{
		vars:     make(map[int]string, len(s.vars)),
		schema:   make(map[string]string, len(s.schema)),
		temps:    make(map[string]string, len(s.temps)),
		tempMeta: make(map[string]coreTempMeta, len(s.tempMeta)),
		returned: s.returned,
	}
	for k, v := range s.vars {
		c.vars[k] = v
	}
	for k, v := range s.schema {
		c.schema[k] = v
	}
	for k, v := range s.temps {
		c.temps[k] = v
	}
	for k, v := range s.tempMeta {
		c.tempMeta[k] = v
	}
	return c
}

func (e *flowEncoder) intOpDef(op, l, r string) string {
	var fn string
	switch op {
	case "+":
		fn = "add_ok"
	case "-":
		fn = "sub_ok"
	case "*":
		fn = "mul_ok"
	case "/":
		fn = "div_ok"
	case "%":
		fn = "mod_ok"
	default:
		return ""
	}
	if e.useNativeStrings {
		e.usesBV = true
	}
	return fmt.Sprintf("(%s %s %s)", fn, l, r)
}

func (e *flowEncoder) provesExprType(expr ast.Expr) *types.Type {
	if t := exprType(e.cp, expr); t != nil {
		return t
	}
	if id, ok := expr.(*ast.IdentExpr); ok {
		if flowParam, exists := e.paramSubst[id.Name]; exists {
			if pt := e.paramTypeMap[flowParam]; pt != nil {
				return pt
			}
		}
	}
	return nil
}

func smtImplies(a, b string) string {
	if a == "false" || b == "true" {
		return "true"
	}
	if a == "true" {
		return b
	}
	if b == "false" {
		return smtNot(a)
	}
	return fmt.Sprintf("(=> %s %s)", a, b)
}

func (e *flowEncoder) fail(msg string) {
	if e.reason == "" {
		e.reason = msg
	}
}

func (e *flowEncoder) noteUnsupported(msg string) {
	if msg == "" {
		return
	}
	if e.unsupportedSet == nil {
		e.unsupportedSet = make(map[string]bool)
	}
	if e.unsupportedSet[msg] {
		return
	}
	e.unsupportedSet[msg] = true
	e.unsupportedNotes = append(e.unsupportedNotes, msg)
}

func (e *flowEncoder) internStr(s string) string {
	id, ok := e.strIDs[s]
	if !ok {
		e.nextStrID++
		id = e.nextStrID
		e.strIDs[s] = id
		e.idToStr[id] = s
	}
	return bv64(id)
}

func (e *flowEncoder) markBoundedStr(sym string, bounded bool) {
	if !bounded || sym == "" {
		return
	}
	if e.boundedStrSyms == nil {
		e.boundedStrSyms = make(map[string]bool)
	}
	e.boundedStrSyms[sym] = true
}

func (e *flowEncoder) isBoundedStr(sym string) bool {
	return e.boundedStrSyms[sym]
}

func mergedIteBounded(cond string, thenB, elseB bool) bool {
	switch cond {
	case "true":
		return thenB
	case "false":
		return elseB
	default:
		return thenB && elseB
	}
}

func (e *flowEncoder) strLit(s string) string {
	if e.useNativeStrings {
		lit, ok := smtStringLiteral(s)
		if !ok {
			e.fail("string literal contains code point outside SMT-LIB2 Unicode range (U+0000..U+2FFFF)")
			return `""`
		}
		if stringStrictlyBelowMaxSMT(s) {
			e.markBoundedStr(lit, true)
		}
		return lit
	}
	return e.internStr(s)
}

func (e *flowEncoder) intLit(v int64) string {
	if e.useNativeStrings {
		e.usesBV = true
	}
	return bv64(v)
}

func (e *flowEncoder) sortOf(t *types.Type) (string, bool, bool) {
	if t == nil {
		return "", false, false
	}
	switch t.PrimitiveKind() {
	case types.KInt:
		if e.useNativeStrings {
			e.usesBV = true
		}
		return "(_ BitVec 64)", false, true
	case types.KBool:
		return "Bool", false, true
	case types.KString:
		if e.useNativeStrings {
			return "String", true, true
		}
		return "(_ BitVec 64)", true, true
	default:
		return "", false, false
	}
}

func (e *flowEncoder) constraintOf(sym string, t *types.Type) string {
	if t == nil {
		return "true"
	}
	if t.Kind == types.KNamed && t.Base == types.KString {
		if t.IsUnion {
			if len(t.Literals) == 0 {
				if e.useNativeStrings {
					return "false"
				}
				return "true"
			}
			var parts []string
			for _, l := range t.Literals {
				parts = append(parts, fmt.Sprintf("(= %s %s)", sym, e.strLit(l.Str)))
			}
			if len(parts) == 1 {
				return parts[0]
			}
			return "(or " + strings.Join(parts, " ") + ")"
		}
		if e.useNativeStrings && len(t.Constraints) > 0 {
			expr, unsup := encodeStringConstraints(sym, t.Constraints, false)
			for _, r := range unsup {
				e.noteUnsupported(r)
			}
			return expr
		}
	}
	if c, ok := typeConstraintExpr(sym, t); ok {
		if e.useNativeStrings && c != "true" && t.Base == types.KInt {
			e.usesBV = true
		}
		return c
	}
	return "true"
}

func (e *flowEncoder) fresh(prefix, sortName, expr string) string {
	e.seq++
	nm := fmt.Sprintf("%s_%d", prefix, e.seq)
	e.decls = append(e.decls, fmt.Sprintf("(declare-const %s %s)", nm, sortName))
	if expr != "" {
		e.assumptions = append(e.assumptions, fmt.Sprintf("(assert (= %s %s))", nm, expr))
	}
	return nm
}

func (e *flowEncoder) ensureSchema(st *flowState, capPath string) (string, *types.Type) {
	scName, keyPath, _ := strings.Cut(capPath, ".")
	sc := e.cp.Schemas[scName]
	if sc == nil {
		e.fail("unknown schema " + scName)
		return "", nil
	}
	fld, ok := sc.FieldMap[keyPath]
	if !ok {
		e.fail("unknown schema field " + capPath)
		return "", nil
	}
	if sym, exists := st.schema[capPath]; exists {
		return sym, fld.Type
	}
	sortName, isStr, ok := e.sortOf(fld.Type)
	if !ok {
		e.fail(fmt.Sprintf("unsupported schema field type %s for %s", fld.Type.String(), capPath))
		return "", nil
	}
	sym := e.fresh("schema_"+sanitizeIdent(capPath), sortName, "")
	if c := e.constraintOf(sym, fld.Type); c != "true" {
		e.assertUnderCurAct(c)
	}
	if e.useNativeStrings && isStr && typeProvesBoundedBelowMaxSMT(fld.Type) {
		e.markBoundedStr(sym, true)
	}
	e.paramNames = append(e.paramNames, capPath)
	e.paramSMT = append(e.paramSMT, sym)
	e.paramTypes = append(e.paramTypes, sortName)
	if isStr && !e.useNativeStrings {
		e.strDecode[capPath] = e.idToStr
	}
	st.schema[capPath] = sym
	return sym, fld.Type
}

func encodeFlowTagProof(cp *checker.CheckedProgram, fi *checker.FuncInfo, td *ast.TagDecl, paramSubst map[string]string) (*FuncUnit, map[string]map[int64]string, []string, string) {
	fe := &flowEncoder{
		cp:               cp,
		fi:               fi,
		td:               td,
		paramSubst:       paramSubst,
		useNativeStrings: flowNeedsNativeStrings(cp, fi, td),
		strIDs:           make(map[string]int64),
		idToStr:          make(map[int64]string),
		strDecode:        make(map[string]map[int64]string),
		symSort:          make(map[int]string),
		paramSyms:        make(map[string]string),
		paramSort:        make(map[string]string),
		paramTypeMap:     make(map[string]*types.Type),
		curAct:           "true",
		boundedStrSyms:   make(map[string]bool),
		unsupportedSet:   make(map[string]bool),
	}
	st := &flowState{
		vars:     make(map[int]string),
		schema:   make(map[string]string),
		temps:    make(map[string]string),
		tempMeta: make(map[string]coreTempMeta),
		returned: "false",
	}
	// Pre-declare all schema fields referenced by `proves` so branching merges share the initial symbol.
	for _, ref := range cp.TagProvesReads[td.Name] {
		fe.ensureSchema(st, ref)
		if fe.reason != "" {
			return nil, nil, fe.unsupportedNotes, fe.reason
		}
	}
	for i := range fi.Decl.Params {
		p := &fi.Decl.Params[i]
		pt := fi.Params[i]
		sortName, isStr, ok := fe.sortOf(pt)
		if !ok {
			// Only fail if actually referenced by the predicate or flow body encoding.
			continue
		}
		nm := "param_" + sanitizeIdent(p.Name)
		fe.decls = append(fe.decls, fmt.Sprintf("(declare-const %s %s)", nm, sortName))
		if c := fe.constraintOf(nm, pt); c != "true" {
			fe.assumptions = append(fe.assumptions, fmt.Sprintf("(assert %s)", c))
		}
		if fe.useNativeStrings && isStr && typeProvesBoundedBelowMaxSMT(pt) {
			fe.markBoundedStr(nm, true)
		}
		fe.paramNames = append(fe.paramNames, p.Name)
		fe.paramSMT = append(fe.paramSMT, nm)
		fe.paramTypes = append(fe.paramTypes, sortName)
		if isStr && !fe.useNativeStrings {
			fe.strDecode[p.Name] = fe.idToStr
		}
		fe.paramSyms[p.Name] = nm
		fe.paramSort[p.Name] = sortName
		fe.paramTypeMap[p.Name] = pt
		if sid, has := cp.DeclSymID[p]; has {
			st.vars[sid] = nm
			fe.symSort[sid] = sortName
		}
	}

	isResult := fi.Return != nil && fi.Return.Kind == types.KResult
	if cp.Core == nil || cp.Core.Funcs[fi.Decl.Name] == nil {
		return nil, nil, fe.unsupportedNotes, "missing Core IR for flow " + fi.Decl.Name
	}
	fe.encodeCoreStmts(cp.Core.Funcs[fi.Decl.Name].Body, "true", st, isResult)
	if fe.reason != "" {
		return nil, nil, fe.unsupportedNotes, fe.reason
	}
	if !isResult {
		act := smtAnd("true", smtNot(st.returned))
		if act != "false" {
			fe.emitTagVC(fi.Decl.Pos, act, st)
		}
	}
	if fe.reason != "" {
		return nil, nil, fe.unsupportedNotes, fe.reason
	}
	logic := ""
	if fe.useNativeStrings {
		if fe.usesBV {
			logic = "ALL"
		} else {
			logic = "QF_SLIA"
		}
	}
	u := &FuncUnit{
		Name:        fi.Decl.Name + "::" + td.Name,
		Supported:   true,
		ParamNames:  fe.paramNames,
		ParamSMT:    fe.paramSMT,
		ParamTypes:  fe.paramTypes,
		Decls:       fe.decls,
		Assumptions: fe.assumptions,
		VCs:         fe.vcs,
		Logic:       logic,
	}
	return u, fe.strDecode, fe.unsupportedNotes, ""
}

func (e *flowEncoder) emitTagVC(pos ast.Pos, act string, st *flowState) {
	pred := e.encodeProves(e.td.Proves, st)
	if e.reason != "" {
		return
	}
	e.vcSeq++
	formula := pred
	if act != "true" {
		formula = fmt.Sprintf("(=> %s %s)", act, pred)
	}
	e.vcs = append(e.vcs, VC{
		ID:      fmt.Sprintf("%s_proves_%s_%d", e.fi.Decl.Name, e.td.Name, e.vcSeq),
		Kind:    "tag_proves",
		Op:      e.td.Name,
		File:    filepath.Base(pos.File),
		Line:    pos.Line,
		Col:     pos.Col,
		Formula: formula,
	})
}

func (e *flowEncoder) havocWrites(st *flowState, act string, writes []string) {
	e.havocWritesWithSkip(st, act, writes, "")
}

func (e *flowEncoder) havocWritesWithSkip(st *flowState, act string, writes []string, skipKey string) {
	var keys []string
	for k := range st.schema {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	havoced := false
	for _, w := range writes {
		for _, k := range keys {
			if k == skipKey {
				continue
			}
			if schemaCapOverlaps(w, k) {
				scName, keyPath, _ := strings.Cut(k, ".")
				fld := e.cp.Schemas[scName].FieldMap[keyPath]
				sortName, isStr, ok := e.sortOf(fld.Type)
				if !ok {
					continue
				}
				havoced = true
				hv := e.fresh("havoc_"+sanitizeIdent(k), sortName, "")
				if c := e.constraintOf(hv, fld.Type); c != "true" {
					e.withAct(act, func() { e.assertUnderCurAct(c) })
				}
				hvBounded := e.useNativeStrings && isStr && typeProvesBoundedBelowMaxSMT(fld.Type)
				e.markBoundedStr(hv, hvBounded)
				prev := st.schema[k]
				nextSym := e.fresh("sc_"+sanitizeIdent(k), sortName, fmt.Sprintf("(ite %s %s %s)", act, hv, prev))
				e.markBoundedStr(nextSym, mergedIteBounded(act, hvBounded, e.isBoundedStr(prev)))
				st.schema[k] = nextSym
			}
		}
	}
	if havoced {
		e.noteUnsupported("schema write havoc over-approximates modified state")
	}
}
