package smt

import (
	"fmt"
	"path/filepath"
	"sort"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

// --- Full QF_BV SMT encoder for flow `proves` contracts ---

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

func (e *flowEncoder) mergeBranchStates(act string, st *flowState, brConds []string, brStates []*flowState, rem string, elseSt *flowState) {
	// Merge vars
	var sids []int
	for sid := range st.vars {
		sids = append(sids, sid)
	}
	sort.Ints(sids)
	for _, sid := range sids {
		acc := elseSt.vars[sid]
		accBounded := e.isBoundedStr(acc)
		changed := acc != st.vars[sid]
		for i := len(brStates) - 1; i >= 0; i-- {
			bv := brStates[i].vars[sid]
			if bv != acc {
				changed = true
				acc = fmt.Sprintf("(ite %s %s %s)", brConds[i], bv, acc)
				accBounded = mergedIteBounded(brConds[i], e.isBoundedStr(bv), accBounded)
			}
		}
		if changed {
			phi := e.fresh("phi", e.symSort[sid], acc)
			e.markBoundedStr(phi, accBounded)
			st.vars[sid] = phi
		}
	}
	// Merge schema overlay
	keySet := make(map[string]bool)
	for k := range st.schema {
		keySet[k] = true
	}
	for k := range elseSt.schema {
		keySet[k] = true
	}
	for _, bs := range brStates {
		for k := range bs.schema {
			keySet[k] = true
		}
	}
	var skeys []string
	for k := range keySet {
		skeys = append(skeys, k)
	}
	sort.Strings(skeys)
	for _, k := range skeys {
		_, existed := st.schema[k]
		mergeAct := act
		if !existed {
			touch := "false"
			for i, bs := range brStates {
				if bs.schema[k] != "" {
					touch = smtOr(touch, brConds[i])
				}
			}
			if elseSt.schema[k] != "" {
				touch = smtOr(touch, rem)
			}
			mergeAct = smtAnd(act, touch)
		}
		var baseSym string
		var ft *types.Type
		e.withAct(mergeAct, func() {
			baseSym, ft = e.ensureSchema(st, k)
		})
		if !existed && mergeAct != "true" {
			delete(e.boundedStrSyms, baseSym)
		}
		sortName, _, ok := e.sortOf(ft)
		if !ok {
			continue
		}
		acc := elseSt.schema[k]
		if acc == "" {
			acc = baseSym
		}
		accBounded := e.isBoundedStr(acc)
		changed := acc != baseSym
		for i := len(brStates) - 1; i >= 0; i-- {
			bv := brStates[i].schema[k]
			if bv == "" {
				bv = baseSym
			}
			if bv != acc {
				changed = true
				acc = fmt.Sprintf("(ite %s %s %s)", brConds[i], bv, acc)
				accBounded = mergedIteBounded(brConds[i], e.isBoundedStr(bv), accBounded)
			}
		}
		if changed {
			phi := e.fresh("phisc_"+sanitizeIdent(k), sortName, acc)
			e.markBoundedStr(phi, accBounded)
			st.schema[k] = phi
		}
	}
	retAcc := elseSt.returned
	for i := len(brStates) - 1; i >= 0; i-- {
		if brStates[i].returned != retAcc {
			retAcc = fmt.Sprintf("(ite %s %s %s)", brConds[i], brStates[i].returned, retAcc)
		}
	}
	if retAcc != st.returned {
		st.returned = e.fresh("phiret", "Bool", retAcc)
	}
}

func (e *flowEncoder) encodeCoreMatchStmt(m *checker.CoreStmt, pc string, st *flowState, isResult bool) {
	if m == nil || e.reason != "" {
		return
	}
	if len(m.Args) == 0 {
		return
	}
	act := smtAnd(pc, smtNot(st.returned))
	if len(m.Arms) == 0 {
		return
	}
	subj := m.Args[0]
	subjType := subj.Type
	_, _, subjScalar := e.sortOf(subjType)
	allLitOrWild := subjScalar
	for i := range m.Arms {
		k := m.Arms[i].Pattern.Kind
		if k != ast.PatLiterals && k != ast.PatWildcard {
			allLitOrWild = false
			break
		}
	}

	var subjSym string
	if allLitOrWild {
		e.withAct(act, func() {
			subjSym, _ = e.encodeCoreAtom(subj, st, subjType)
		})
		if e.reason != "" {
			return
		}
	} else {
		e.noteUnsupported("match expression branch selection over-approximated")
	}

	rem := "true"
	var brConds []string
	var brStates []*flowState
	for i := range m.Arms {
		arm := &m.Arms[i]
		var tc string
		if allLitOrWild {
			switch arm.Pattern.Kind {
			case ast.PatWildcard:
				tc = rem
				rem = "false"
			case ast.PatLiterals:
				var parts []string
				for _, lit := range arm.Pattern.Literals {
					var lSMT string
					switch lit.Kind {
					case ast.LitInt:
						lSMT = e.intLit(lit.Int)
					case ast.LitBool:
						if lit.Bool {
							lSMT = "true"
						} else {
							lSMT = "false"
						}
					case ast.LitString:
						lSMT = e.strLit(lit.Str)
					}
					if e.reason != "" {
						return
					}
					if lSMT != "" {
						parts = append(parts, fmt.Sprintf("(= %s %s)", subjSym, lSMT))
					}
				}
				guard := "false"
				if len(parts) == 1 {
					guard = parts[0]
				} else if len(parts) > 1 {
					guard = "(or " + strings.Join(parts, " ") + ")"
				}
				tc = smtAnd(rem, guard)
				rem = smtAnd(rem, smtNot(guard))
			}
		} else {
			if i == len(m.Arms)-1 {
				tc = rem
				rem = "false"
			} else {
				sel := e.fresh("match_arm", "Bool", "")
				tc = smtAnd(rem, sel)
				rem = smtAnd(rem, smtNot(sel))
			}
		}

		bst := st.clone()
		armPC := smtAnd(pc, tc)
		armAct := smtAnd(armPC, smtNot(bst.returned))
		if arm.BindSym > 0 {
			if sortName, isStr, ok := e.sortOf(arm.BindType); ok {
				psym := e.fresh("pat_"+sanitizeIdent(arm.BindName), sortName, "")
				if c := e.constraintOf(psym, arm.BindType); c != "true" {
					e.withAct(armAct, func() { e.assertUnderCurAct(c) })
				}
				if e.useNativeStrings && isStr && typeProvesBoundedBelowMaxSMT(arm.BindType) {
					e.markBoundedStr(psym, true)
				}
				e.noteUnsupported("match pattern binding over-approximated")
				bst.vars[arm.BindSym] = psym
				e.symSort[arm.BindSym] = sortName
			}
		}
		if len(arm.Body) > 0 {
			e.encodeCoreStmts(arm.Body, armPC, bst, isResult)
			if e.reason != "" {
				return
			}
		}
		brConds = append(brConds, tc)
		brStates = append(brStates, bst)
	}
	if len(brStates) > 0 && rem == "false" {
		last := len(brStates) - 1
		e.mergeBranchStates(act, st, brConds[:last], brStates[:last], brConds[last], brStates[last])
	} else {
		e.mergeBranchStates(act, st, brConds, brStates, rem, st.clone())
	}
}

func (e *flowEncoder) encodeCoreStmts(stmts []checker.CoreStmt, pc string, st *flowState, isResult bool) {
	if e.reason != "" {
		return
	}
	prevAct := e.curAct
	defer func() { e.curAct = prevAct }()
	for i := range stmts {
		s := &stmts[i]
		act := smtAnd(pc, smtNot(st.returned))
		e.curAct = act
		switch s.Op {
		case checker.CoreOpBlock:
			e.encodeCoreStmts(s.Body, pc, st, isResult)

		case checker.CoreOpBind:
			if len(s.Args) != 1 {
				continue
			}
			dt := s.Type
			sortName, _, ok := e.sortOf(dt)
			if !ok {
				if s.Args[0].Kind == checker.CoreAtomTemp {
					if m, has := st.tempMeta[s.Args[0].Name]; has {
						_ = m
					}
				}
				continue
			}
			val, _ := e.encodeCoreAtom(s.Args[0], st, dt)
			if e.reason != "" {
				return
			}
			v := e.fresh("let_"+sanitizeIdent(s.Dest), sortName, val)
			e.markBoundedStr(v, e.isBoundedStr(val))
			if s.DestSym > 0 {
				st.vars[s.DestSym] = v
				e.symSort[s.DestSym] = sortName
			}

		case checker.CoreOpAssign:
			if len(s.Args) != 1 || s.DestSym <= 0 {
				continue
			}
			sortName, ok := e.symSort[s.DestSym]
			if !ok {
				continue
			}
			val, _ := e.encodeCoreAtom(s.Args[0], st, s.Type)
			if e.reason != "" {
				return
			}
			prev := st.vars[s.DestSym]
			nextSym := e.fresh("set_"+sanitizeIdent(s.Dest), sortName, fmt.Sprintf("(ite %s %s %s)", act, val, prev))
			e.markBoundedStr(nextSym, mergedIteBounded(act, e.isBoundedStr(val), e.isBoundedStr(prev)))
			st.vars[s.DestSym] = nextSym

		case checker.CoreOpUnary:
			if len(s.Args) != 1 || s.Dest == "" {
				continue
			}
			if s.Text == "!" {
				inner, _ := e.encodeCoreAtom(s.Args[0], st, s.Args[0].Type)
				st.temps[s.Dest] = smtNot(inner)
				continue
			}
			if s.Text == "-" {
				et := s.Args[0].Type
				if et == nil || et.PrimitiveKind() == types.KInt {
					inner, meta := e.encodeCoreAtom(s.Args[0], st, et)
					if e.useNativeStrings {
						e.usesBV = true
					}
					e.assertUnderCurAct(fmt.Sprintf("(neg_ok %s)", inner))
					st.temps[s.Dest] = fmt.Sprintf("(bvneg %s)", inner)
					if meta.hasIntConst && meta.intConst != -1<<63 {
						st.tempMeta[s.Dest] = coreTempMeta{intConst: -meta.intConst, hasIntConst: true}
					}
					continue
				}
			}
			st.temps[s.Dest] = e.freshNondet(s.Type)

		case checker.CoreOpBinary:
			if len(s.Args) != 2 || s.Dest == "" {
				continue
			}
			if e.useNativeStrings {
				if cmp, ok := e.tryEncodeCoreStrLenCmp(s.Text, s.Args[0], s.Args[1], st); ok {
					st.temps[s.Dest] = cmp
					continue
				}
			}
			lt := s.Args[0].Type
			rt := s.Args[1].Type
			l, _ := e.encodeCoreAtom(s.Args[0], st, lt)
			r, _ := e.encodeCoreAtom(s.Args[1], st, rt)
			if e.reason != "" {
				return
			}
			isStr := (lt != nil && lt.PrimitiveKind() == types.KString) || (rt != nil && rt.PrimitiveKind() == types.KString)
			if !isStr && (lt == nil || lt.PrimitiveKind() == types.KInt) {
				if opDef := e.intOpDef(s.Text, l, r); opDef != "" {
					e.assertUnderCurAct(opDef)
				}
			}
			st.temps[s.Dest] = e.encodeBinOp(s.Text, l, r, lt, rt)

		case checker.CoreOpShortCircuit:
			if len(s.Args) != 2 || s.Dest == "" {
				continue
			}
			l, _ := e.encodeCoreAtom(s.Args[0], st, types.TBool)
			if e.reason != "" {
				return
			}
			guard := l
			if s.Text == "||" {
				guard = smtNot(l)
			}
			rhsAct := smtAnd(act, guard)
			var beforeRHS map[string]bool
			if rhsAct != act {
				beforeRHS = make(map[string]bool, len(st.schema))
				for k := range st.schema {
					beforeRHS[k] = true
				}
			}
			e.withAct(rhsAct, func() {
				e.encodeCoreStmts(s.RHSPrep, smtAnd(pc, guard), st, isResult)
			})
			if e.reason != "" {
				return
			}
			if beforeRHS != nil {
				for k, sym := range st.schema {
					if !beforeRHS[k] {
						delete(e.boundedStrSyms, sym)
					}
				}
			}
			var r string
			e.withAct(rhsAct, func() {
				r, _ = e.encodeCoreAtom(s.Args[1], st, types.TBool)
			})
			if s.Text == "&&" {
				st.temps[s.Dest] = smtAnd(l, r)
			} else {
				st.temps[s.Dest] = smtOr(l, r)
			}

		case checker.CoreOpSchemaRead:
			if s.Dest != "" {
				st.tempMeta[s.Dest] = coreTempMeta{schemaCap: s.Schema + "." + s.Key}
			}

		case checker.CoreOpTry:
			if len(s.Args) != 1 || s.Dest == "" {
				continue
			}
			arg := s.Args[0]
			var capPath string
			if arg.Kind == checker.CoreAtomTemp {
				capPath = st.tempMeta[arg.Name].schemaCap
			} else if arg.Kind == checker.CoreAtomSchemaRead {
				capPath = arg.Schema + "." + arg.Key
			}
			if capPath != "" {
				sym, _ := e.ensureSchema(st, capPath)
				st.temps[s.Dest] = sym
				continue
			}
			e.noteUnsupported("fallible '?' expression may short-circuit with Err")
			if _, _, ok := e.sortOf(s.Type); ok {
				st.temps[s.Dest] = e.freshNondet(s.Type)
			}

		case checker.CoreOpCall:
			if s.CallKind == checker.CoreCallBuiltin {
				if e.useNativeStrings && s.Text == "len" && len(s.Args) == 1 && s.Args[0].Type != nil && s.Args[0].Type.PrimitiveKind() == types.KString {
					sSym, _ := e.encodeCoreAtom(s.Args[0], st, s.Args[0].Type)
					e.usesBV = true
					e.assertUnderCurAct(fmt.Sprintf("(<= (str.len %s) 9223372036854775807)", sSym))
					if s.Dest != "" {
						st.temps[s.Dest] = fmt.Sprintf("((_ int2bv 64) (str.len %s))", sSym)
						st.tempMeta[s.Dest] = coreTempMeta{strLenArg: sSym}
					}
					continue
				}
				if s.Text == "Ok" && s.Dest != "" {
					st.tempMeta[s.Dest] = coreTempMeta{isOk: true}
					continue
				}
				if s.Text == "Err" && s.Dest != "" {
					st.tempMeta[s.Dest] = coreTempMeta{isErr: true}
					continue
				}
			}
			if s.CallKind == checker.CoreCallFlow || s.IsFlowCall {
				if callee := e.cp.Funcs[s.Text]; callee != nil {
					e.havocWrites(st, act, callee.Writes)
				}
			}
			if s.Dest != "" {
				if _, _, ok := e.sortOf(s.Type); ok {
					st.temps[s.Dest] = e.freshNondet(s.Type)
				}
			}

		case checker.CoreOpEmit:
			if s.EmitKind == ast.EmitSet {
				capPath := s.Schema + "." + s.Key
				_, ft := e.ensureSchema(st, capPath)
				if e.reason != "" {
					return
				}
				sortName, _, ok := e.sortOf(ft)
				if !ok {
					e.havocWrites(st, act, []string{capPath})
					continue
				}
				var val string
				if len(s.Args) >= 1 {
					val, _ = e.encodeCoreAtom(s.Args[0], st, ft)
				}
				prev := st.schema[capPath]
				e.havocWritesWithSkip(st, act, []string{capPath}, capPath)
				nextSym := e.fresh("emit_"+sanitizeIdent(capPath), sortName, fmt.Sprintf("(ite %s %s %s)", act, val, prev))
				e.markBoundedStr(nextSym, mergedIteBounded(act, e.isBoundedStr(val), e.isBoundedStr(prev)))
				st.schema[capPath] = nextSym
			} else {
				e.havocWrites(st, act, []string{s.Schema})
			}

		case checker.CoreOpMatch:
			if s.ValueMode {
				e.fail("unsupported value-mode match expression in tag proof encoding")
				return
			}
			e.encodeCoreMatchStmt(s, pc, st, isResult)

		case checker.CoreOpReturn:
			isErrRet := false
			isOkRet := false
			if len(s.Args) == 1 && s.Args[0].Kind == checker.CoreAtomTemp {
				meta := st.tempMeta[s.Args[0].Name]
				isErrRet = meta.isErr
				isOkRet = meta.isOk
			}
			if !isResult || !isErrRet {
				if isResult && !isOkRet {
					e.noteUnsupported("opaque Result return expression may evaluate to Err")
				}
				e.emitTagVC(s.Pos, act, st)
			}
			st.returned = e.fresh("retf", "Bool", smtOr(st.returned, act))

		case checker.CoreOpIf:
			rem := "true"
			var brConds []string
			var brStates []*flowState
			var narrowCondSyms []string
			for _, br := range s.Branches {
				evalAct := smtAnd(act, rem)
				var beforeCond map[string]bool
				if evalAct != act {
					beforeCond = make(map[string]bool, len(st.schema))
					for k := range st.schema {
						beforeCond[k] = true
					}
				}
				var cExpr string
				e.withAct(evalAct, func() {
					e.encodeCoreStmts(br.Prep, smtAnd(pc, rem), st, isResult)
					if e.reason != "" {
						return
					}
					cExpr, _ = e.encodeCoreAtom(br.Cond, st, types.TBool)
				})
				if beforeCond != nil {
					for k, sym := range st.schema {
						if !beforeCond[k] {
							narrowCondSyms = append(narrowCondSyms, sym)
						}
					}
				}
				if e.reason != "" {
					return
				}
				cSym := e.fresh("cond", "Bool", cExpr)
				tc := smtAnd(rem, cSym)
				bst := st.clone()
				e.encodeCoreStmts(br.Body, smtAnd(pc, tc), bst, isResult)
				if e.reason != "" {
					return
				}
				brConds = append(brConds, tc)
				brStates = append(brStates, bst)
				rem = smtAnd(rem, smtNot(cSym))
			}
			elseSt := st.clone()
			if len(s.Else) > 0 {
				e.encodeCoreStmts(s.Else, smtAnd(pc, rem), elseSt, isResult)
				if e.reason != "" {
					return
				}
			}
			for _, sym := range narrowCondSyms {
				delete(e.boundedStrSyms, sym)
			}
			e.mergeBranchStates(act, st, brConds, brStates, rem, elseSt)

		case checker.CoreOpWhile:
			e.fail("unsupported statement *ast.WhileStmt in tag proof encoding")
			return

		case checker.CoreOpForIn:
			e.fail("unsupported statement *ast.ForInStmt in tag proof encoding")
			return

		case checker.CoreOpExpr:
			// Already evaluated in preceding ANF steps.

		default:
			if s.Dest != "" {
				if _, _, ok := e.sortOf(s.Type); ok {
					st.temps[s.Dest] = e.freshNondet(s.Type)
				}
			}
		}
		if e.reason != "" {
			return
		}
	}
}

func (e *flowEncoder) freshNondet(t *types.Type) string {
	sortName, isStr, ok := e.sortOf(t)
	if !ok {
		e.fail(fmt.Sprintf("unsupported expression type %v in flow tag proof", t))
		return "false"
	}
	sym := e.fresh("nondet", sortName, "")
	e.noteUnsupported("over-approximated expression as nondeterministic value")
	if c := e.constraintOf(sym, t); c != "true" {
		e.assertUnderCurAct(c)
	}
	if e.useNativeStrings && isStr && typeProvesBoundedBelowMaxSMT(t) {
		e.markBoundedStr(sym, true)
	}
	return sym
}

func (e *flowEncoder) encodeCoreAtom(a checker.CoreAtom, st *flowState, hint *types.Type) (string, coreTempMeta) {
	switch a.Kind {
	case checker.CoreAtomLit:
		switch a.Lit.Kind {
		case ast.LitInt:
			return e.intLit(a.Lit.Int), coreTempMeta{intConst: a.Lit.Int, hasIntConst: true}
		case ast.LitBool:
			if a.Lit.Bool {
				return "true", coreTempMeta{}
			}
			return "false", coreTempMeta{}
		case ast.LitString:
			return e.strLit(a.Lit.Str), coreTempMeta{}
		}
	case checker.CoreAtomSym:
		if sym, has := st.vars[a.SymID]; has {
			return sym, coreTempMeta{}
		}
	case checker.CoreAtomConst:
		if a.Const != nil {
			switch a.Const.Kind {
			case ast.LitInt:
				return e.intLit(a.Const.Int), coreTempMeta{intConst: a.Const.Int, hasIntConst: true}
			case ast.LitBool:
				if a.Const.Bool {
					return "true", coreTempMeta{}
				}
				return "false", coreTempMeta{}
			case ast.LitString:
				return e.strLit(a.Const.Str), coreTempMeta{}
			}
		}
	case checker.CoreAtomTemp:
		if sym, has := st.temps[a.Name]; has {
			return sym, st.tempMeta[a.Name]
		}
	}
	t := hint
	if t == nil {
		t = a.Type
	}
	return e.freshNondet(t), coreTempMeta{}
}

func (e *flowEncoder) encodeProves(expr ast.Expr, st *flowState) string {
	val, def := e.encodeProvesWithDef(expr, st)
	return smtAnd(val, def)
}

func (e *flowEncoder) encodeProvesWithDef(expr ast.Expr, st *flowState) (string, string) {
	switch x := expr.(type) {
	case *ast.LitExpr:
		switch x.Lit.Kind {
		case ast.LitInt:
			return e.intLit(x.Lit.Int), "true"
		case ast.LitBool:
			if x.Lit.Bool {
				return "true", "true"
			}
			return "false", "true"
		case ast.LitString:
			return e.strLit(x.Lit.Str), "true"
		}
	case *ast.IdentExpr:
		if flowParam, ok := e.paramSubst[x.Name]; ok {
			if sym, has := e.paramSyms[flowParam]; has {
				return sym, "true"
			}
			e.fail(fmt.Sprintf("unsupported tag parameter %q in proves predicate", x.Name))
			return "false", "true"
		}
		if sid, ok := e.cp.IdentSymID[x]; ok && sid > 0 {
			e.fail(fmt.Sprintf("unresolved local identifier %q in proves predicate", x.Name))
			return "false", "true"
		}
		if ci, ok := e.cp.Consts[x.Name]; ok && ci.Value != nil {
			switch ci.Value.Kind {
			case ast.LitInt:
				return e.intLit(ci.Value.Int), "true"
			case ast.LitBool:
				if ci.Value.Bool {
					return "true", "true"
				}
				return "false", "true"
			case ast.LitString:
				return e.strLit(ci.Value.Str), "true"
			}
		}
	case *ast.FieldExpr:
		if parts, ok := ast.FlattenFieldChain(x); ok && len(parts) >= 2 {
			if _, isSchema := e.cp.Schemas[parts[0]]; isSchema {
				sym, _ := e.ensureSchema(st, parts[0]+"."+strings.Join(parts[1:], "."))
				return sym, "true"
			}
		}
	case *ast.UnaryExpr:
		if x.Op == "!" {
			iv, id := e.encodeProvesWithDef(x.X, st)
			return smtNot(iv), id
		}
		if x.Op == "-" {
			et := e.provesExprType(x.X)
			if et != nil && et.PrimitiveKind() != types.KInt {
				e.fail(fmt.Sprintf("unsupported unary '-' operand type %s in proves predicate", et.String()))
				return "false", "true"
			}
			iv, id := e.encodeProvesWithDef(x.X, st)
			if e.useNativeStrings {
				e.usesBV = true
			}
			return fmt.Sprintf("(bvneg %s)", iv), smtAnd(id, fmt.Sprintf("(neg_ok %s)", iv))
		}
	case *ast.BinaryExpr:
		if x.Op == "&&" {
			lv, ld := e.encodeProvesWithDef(x.X, st)
			rv, rd := e.encodeProvesWithDef(x.Y, st)
			return smtAnd(lv, rv), smtAnd(ld, smtImplies(lv, rd))
		}
		if x.Op == "||" {
			lv, ld := e.encodeProvesWithDef(x.X, st)
			rv, rd := e.encodeProvesWithDef(x.Y, st)
			return smtOr(lv, rv), smtAnd(ld, smtImplies(smtNot(lv), rd))
		}
		lt := e.provesExprType(x.X)
		rt := e.provesExprType(x.Y)
		lv, ld := e.encodeProvesWithDef(x.X, st)
		rv, rd := e.encodeProvesWithDef(x.Y, st)
		def := smtAnd(ld, rd)
		isStr := (lt != nil && lt.PrimitiveKind() == types.KString) || (rt != nil && rt.PrimitiveKind() == types.KString)
		if !isStr && (lt == nil || lt.PrimitiveKind() == types.KInt) {
			if opDef := e.intOpDef(x.Op, lv, rv); opDef != "" {
				def = smtAnd(def, opDef)
			}
		}
		return e.encodeBinOp(x.Op, lv, rv, lt, rt), def
	}
	e.fail(fmt.Sprintf("unsupported proves expression %s", ast.FormatExpr(expr)))
	return "false", "true"
}

func (e *flowEncoder) encodeBinOp(op, l, r string, lt, rt *types.Type) string {
	if (lt != nil && lt.PrimitiveKind() == types.KString) || (rt != nil && rt.PrimitiveKind() == types.KString) {
		switch op {
		case "==":
			return fmt.Sprintf("(= %s %s)", l, r)
		case "!=":
			return fmt.Sprintf("(not (= %s %s))", l, r)
		case "+", "<", "<=", ">", ">=":
			if !e.useNativeStrings {
				e.fail(fmt.Sprintf("string operator %q requires native SMT string theory", op))
				return "false"
			}
			if op == "+" {
				expr := fmt.Sprintf("(str.++ %s %s)", l, r)
				if e.isBoundedStr(l) && e.isBoundedStr(r) {
					e.markBoundedStr(expr, true)
				}
				return expr
			}
			if !e.isBoundedStr(l) || !e.isBoundedStr(r) {
				e.fail(fmt.Sprintf("string ordering operator %q requires both operands to be proven strictly below U+2FFFF and disjoint from UTF-16 surrogates", op))
				return "false"
			}
			switch op {
			case "<":
				return fmt.Sprintf("(str.< %s %s)", l, r)
			case "<=":
				return fmt.Sprintf("(str.<= %s %s)", l, r)
			case ">":
				return fmt.Sprintf("(str.< %s %s)", r, l)
			case ">=":
				return fmt.Sprintf("(str.<= %s %s)", r, l)
			}
		default:
			e.fail(fmt.Sprintf("unsupported string operator %q in tag proof", op))
			return "false"
		}
	}
	if e.useNativeStrings {
		switch op {
		case "<", "<=", ">", ">=", "+", "-", "*", "/", "%":
			e.usesBV = true
		}
	}
	switch op {
	case "&&", "||", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/", "%":
		return encodeBinOp(op, l, r, lt)
	default:
		e.fail(fmt.Sprintf("unsupported binary operator %q in tag proof", op))
		return "false"
	}
}

func (e *flowEncoder) tryEncodeCoreStrLenCmp(op string, lhs, rhs checker.CoreAtom, st *flowState) (string, bool) {
	switch op {
	case "==", "!=", "<", "<=", ">", ">=":
	default:
		return "", false
	}
	strArgOf := func(a checker.CoreAtom) (string, bool) {
		if a.Kind == checker.CoreAtomTemp {
			if s := st.tempMeta[a.Name].strLenArg; s != "" {
				return s, true
			}
		}
		return "", false
	}
	constOf := func(a checker.CoreAtom) (int64, bool) {
		switch a.Kind {
		case checker.CoreAtomLit:
			if a.Lit.Kind == ast.LitInt {
				return a.Lit.Int, true
			}
		case checker.CoreAtomConst:
			if a.Const != nil && a.Const.Kind == ast.LitInt {
				return a.Const.Int, true
			}
		case checker.CoreAtomTemp:
			if m, ok := st.tempMeta[a.Name]; ok && m.hasIntConst {
				return m.intConst, true
			}
		}
		return 0, false
	}
	lArg, lIsLen := strArgOf(lhs)
	rArg, rIsLen := strArgOf(rhs)
	if !lIsLen && !rIsLen {
		return "", false
	}
	var lConst, rConst int64
	var ok bool
	if !lIsLen {
		lConst, ok = constOf(lhs)
		if !ok {
			return "", false
		}
	}
	if !rIsLen {
		rConst, ok = constOf(rhs)
		if !ok {
			return "", false
		}
	}
	var lSMT, rSMT string
	if lIsLen {
		lSMT = fmt.Sprintf("(str.len %s)", lArg)
	} else {
		lSMT = smtIntLit(lConst)
	}
	if rIsLen {
		rSMT = fmt.Sprintf("(str.len %s)", rArg)
	} else {
		rSMT = smtIntLit(rConst)
	}
	if op == "==" {
		return fmt.Sprintf("(= %s %s)", lSMT, rSMT), true
	}
	if op == "!=" {
		return fmt.Sprintf("(not (= %s %s))", lSMT, rSMT), true
	}
	return fmt.Sprintf("(%s %s %s)", op, lSMT, rSMT), true
}
