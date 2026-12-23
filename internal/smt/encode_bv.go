package smt

import (
	"crypto/sha256"
	"fmt"
	"math/big"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"sort"
	"strings"
)

func bv64(v int64) string {
	return fmt.Sprintf("#x%016x", uint64(v))
}

func smtSym(prefix string, id int) string {
	return fmt.Sprintf("%s_%d", prefix, id)
}

func isStringLiteralUnion(t *types.Type) bool {
	return t != nil && t.Kind == types.KNamed && t.Base == types.KString && t.IsUnion
}

func isBigRatType(t *types.Type) bool {
	return t != nil && t.Kind == types.KOpaque && t.GoPkg == "math/big" && t.GoType == "Rat"
}

func isResultBigRatType(t *types.Type) bool {
	return t != nil && t.Kind == types.KResult && isBigRatType(t.Elem)
}

func ratLitSMT(r *big.Rat) string {
	if r == nil || r.Sign() == 0 {
		return "0.0"
	}
	neg := r.Sign() < 0
	abs := new(big.Rat).Abs(r)
	num := abs.Num().String()
	den := abs.Denom().String()
	var body string
	if den == "1" {
		body = num + ".0"
	} else {
		body = fmt.Sprintf("(/ %s.0 %s.0)", num, den)
	}
	if neg {
		return fmt.Sprintf("(- %s)", body)
	}
	return body
}

func intRealLit(n *big.Int) string {
	if n.Sign() < 0 {
		return fmt.Sprintf("(- %s.0)", new(big.Int).Abs(n).String())
	}
	return n.String() + ".0"
}

// scaleRealSMT emits a syntactically strict SMT-LIB2 QF_LRA linear scaling
// expression (term * coeff) using only numeric literals as coefficients and
// positive integer literals as denominators (never symbol*symbol or nested `/`).
func scaleRealSMT(term string, coeff *big.Rat) string {
	if coeff == nil || coeff.Sign() == 0 {
		return "0.0"
	}
	num := coeff.Num()
	den := coeff.Denom() // always > 0 for big.Rat
	if den.Cmp(big.NewInt(1)) == 0 {
		if num.Cmp(big.NewInt(1)) == 0 {
			return term
		}
		if num.Cmp(big.NewInt(-1)) == 0 {
			return fmt.Sprintf("(- %s)", term)
		}
		return fmt.Sprintf("(* %s %s)", intRealLit(num), term)
	}
	if num.Cmp(big.NewInt(1)) == 0 {
		return fmt.Sprintf("(/ %s %s.0)", term, den.String())
	}
	if num.Cmp(big.NewInt(-1)) == 0 {
		return fmt.Sprintf("(/ (- %s) %s.0)", term, den.String())
	}
	return fmt.Sprintf("(/ (* %s %s) %s.0)", intRealLit(num), term, den.String())
}

func cloneBigRat(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	return new(big.Rat).Set(r)
}

func bigRatEqual(a, b *big.Rat) bool {
	if a == nil || b == nil {
		return false
	}
	return a.Cmp(b) == 0
}

type resultVal struct {
	ok       string // Bool SMT expr
	val      string // Real SMT expr
	constVal *big.Rat
}

type ratCmpPair struct {
	lhs string // Real SMT expr
	rhs string // Real SMT expr
}

type encoder struct {
	cp              *checker.CheckedProgram
	fi              *checker.FuncInfo
	seq             int
	vcSeq           int
	decls           []string
	assumptions     []string
	vcs             []VC
	reasons         []string
	reasonSet       map[string]bool
	symSort         map[int]string
	symType         map[int]*types.Type
	retSort         string
	hasRetVal       bool
	hasRetResult    bool
	usesBV          bool
	usesReal        bool
	strIDs          map[string]int64
	idToStr         map[int64]string
	nextStrID       int64
	paramEnumDecode map[string]map[int64]string
}

func (e *encoder) internStrLit(s string) int64 {
	if id, ok := e.strIDs[s]; ok {
		return id
	}
	id := e.nextStrID
	e.nextStrID++
	e.strIDs[s] = id
	e.idToStr[id] = s
	return id
}

func (e *encoder) registerStringUnion(t *types.Type) map[int64]string {
	if !isStringLiteralUnion(t) {
		return nil
	}
	dec := make(map[int64]string, len(t.Literals))
	for _, l := range t.Literals {
		id := e.internStrLit(l.Str)
		dec[id] = l.Str
	}
	return dec
}

func typeConstraintExpr(sym string, t *types.Type) (string, bool) {
	if t == nil {
		return "", false
	}
	if t.Kind == types.KInt || t.Kind == types.TBool.Kind {
		return "true", true
	}
	if t.Kind == types.KNamed && t.Base == types.KInt {
		if t.IsUnion {
			if len(t.Literals) == 0 {
				return "false", true
			}
			var parts []string
			for _, l := range t.Literals {
				parts = append(parts, fmt.Sprintf("(= %s %s)", sym, bv64(l.Int)))
			}
			if len(parts) == 1 {
				return parts[0], true
			}
			return "(or " + strings.Join(parts, " ") + ")", true
		}
		var parts []string
		for _, c := range t.Constraints {
			if c.Kind == "range" && !c.IsFloat {
				parts = append(parts, fmt.Sprintf("(and (bvsge %s %s) (bvsle %s %s))", sym, bv64(c.MinInt), sym, bv64(c.MaxInt)))
			} else {
				return "", false
			}
		}
		if len(parts) == 0 {
			return "true", true
		}
		if len(parts) == 1 {
			return parts[0], true
		}
		return "(and " + strings.Join(parts, " ") + ")", true
	}
	return "", false
}

func (e *encoder) typeConstraintExpr(sym string, t *types.Type) (string, bool) {
	if t == nil {
		return "", false
	}
	if isBigRatType(t) {
		return "true", true
	}
	if isStringLiteralUnion(t) {
		if len(t.Literals) == 0 {
			return "false", true
		}
		e.usesBV = true
		var parts []string
		for _, l := range t.Literals {
			parts = append(parts, fmt.Sprintf("(= %s %s)", sym, bv64(e.internStrLit(l.Str))))
		}
		if len(parts) == 1 {
			return parts[0], true
		}
		return "(or " + strings.Join(parts, " ") + ")", true
	}
	if t.Kind == types.KNamed && t.Base == types.KInt {
		e.usesBV = true
	}
	return typeConstraintExpr(sym, t)
}

func smtSort(t *types.Type) (string, bool) {
	if t == nil {
		return "", false
	}
	if isStringLiteralUnion(t) {
		return "(_ BitVec 64)", true
	}
	if isBigRatType(t) {
		return "Real", true
	}
	pk := t.PrimitiveKind()
	switch pk {
	case types.KInt:
		return "(_ BitVec 64)", true
	case types.KBool:
		return "Bool", true
	default:
		return "", false
	}
}

func defaultSortValue(sortName string) string {
	switch sortName {
	case "Bool":
		return "false"
	case "Real":
		return "0.0"
	default:
		return bv64(0)
	}
}

func (e *encoder) noteSort(sortName string) {
	switch sortName {
	case "(_ BitVec 64)":
		e.usesBV = true
	case "Real":
		e.usesReal = true
	}
}

func (e *encoder) unsup(msg string) {
	if !e.reasonSet[msg] {
		e.reasonSet[msg] = true
		e.reasons = append(e.reasons, msg)
	}
}

func (e *encoder) fresh(prefix, sortName, expr string) string {
	e.noteSort(sortName)
	e.seq++
	name := smtSym(prefix, e.seq)
	e.decls = append(e.decls, fmt.Sprintf("(declare-const %s %s)", name, sortName))
	if expr != "" {
		e.assumptions = append(e.assumptions, fmt.Sprintf("(assert (= %s %s))", name, expr))
	}
	return name
}

func (e *encoder) addVC(pos ast.Pos, kind, op, pathCond, pred string) {
	e.vcSeq++
	formula := pred
	if pathCond != "true" {
		formula = fmt.Sprintf("(=> %s %s)", pathCond, pred)
	}
	e.vcs = append(e.vcs, VC{
		ID:      fmt.Sprintf("%s_vc_%d", e.fi.Decl.Name, e.vcSeq),
		Kind:    kind,
		Op:      op,
		File:    filepath.Base(pos.File),
		Line:    pos.Line,
		Col:     pos.Col,
		Formula: formula,
	})
}

type state struct {
	vars          map[int]string
	temps         map[string]string
	resVars       map[int]resultVal
	resTemps      map[string]resultVal
	ratConstVars  map[int]*big.Rat
	ratConstTemps map[string]*big.Rat
	intConstVars  map[int]int64
	intConstTemps map[string]int64
	ratCmpTemps   map[string]ratCmpPair
	returned      string    // Bool SMT expr
	retVal        string    // SMT expr matching retSort
	retRes        resultVal // used when hasRetResult is true
}

func newState() *state {
	return &state{
		vars:          make(map[int]string),
		temps:         make(map[string]string),
		resVars:       make(map[int]resultVal),
		resTemps:      make(map[string]resultVal),
		ratConstVars:  make(map[int]*big.Rat),
		ratConstTemps: make(map[string]*big.Rat),
		intConstVars:  make(map[int]int64),
		intConstTemps: make(map[string]int64),
		ratCmpTemps:   make(map[string]ratCmpPair),
		returned:      "false",
		retRes:        resultVal{ok: "false", val: "0.0"},
	}
}

func (s *state) clone() *state {
	c := &state{
		vars:          make(map[int]string, len(s.vars)),
		temps:         make(map[string]string, len(s.temps)),
		resVars:       make(map[int]resultVal, len(s.resVars)),
		resTemps:      make(map[string]resultVal, len(s.resTemps)),
		ratConstVars:  make(map[int]*big.Rat, len(s.ratConstVars)),
		ratConstTemps: make(map[string]*big.Rat, len(s.ratConstTemps)),
		intConstVars:  make(map[int]int64, len(s.intConstVars)),
		intConstTemps: make(map[string]int64, len(s.intConstTemps)),
		ratCmpTemps:   make(map[string]ratCmpPair, len(s.ratCmpTemps)),
		returned:      s.returned,
		retVal:        s.retVal,
		retRes:        s.retRes,
	}
	for k, v := range s.vars {
		c.vars[k] = v
	}
	for k, v := range s.temps {
		c.temps[k] = v
	}
	for k, v := range s.resVars {
		c.resVars[k] = v
	}
	for k, v := range s.resTemps {
		c.resTemps[k] = v
	}
	for k, v := range s.ratConstVars {
		c.ratConstVars[k] = cloneBigRat(v)
	}
	for k, v := range s.ratConstTemps {
		c.ratConstTemps[k] = cloneBigRat(v)
	}
	for k, v := range s.intConstVars {
		c.intConstVars[k] = v
	}
	for k, v := range s.intConstTemps {
		c.intConstTemps[k] = v
	}
	for k, v := range s.ratCmpTemps {
		c.ratCmpTemps[k] = v
	}
	return c
}

func smtAnd(a, b string) string {
	if a == "true" {
		return b
	}
	if b == "true" {
		return a
	}
	if a == "false" || b == "false" {
		return "false"
	}
	return fmt.Sprintf("(and %s %s)", a, b)
}

func smtOr(a, b string) string {
	if a == "false" {
		return b
	}
	if b == "false" {
		return a
	}
	if a == "true" || b == "true" {
		return "true"
	}
	return fmt.Sprintf("(or %s %s)", a, b)
}

func smtNot(a string) string {
	if a == "true" {
		return "false"
	}
	if a == "false" {
		return "true"
	}
	return fmt.Sprintf("(not %s)", a)
}

func (s *state) activeCond(pc string) string {
	return smtAnd(pc, smtNot(s.returned))
}

// EmitFunction builds the SMT-LIB2 encoding for a named pure function.
func EmitFunction(cp *checker.CheckedProgram, fnName string) (*FuncUnit, error) {
	fi, ok := cp.Funcs[fnName]
	if !ok {
		return nil, fmt.Errorf("function %q not found", fnName)
	}
	unit := &FuncUnit{Name: fnName}
	if fi.Decl.IsFlow {
		unit.Supported = false
		unit.Reasons = []string{"effectful flow (use `probatio-ire prove` for state-transition verification)"}
		unit.Script = renderScript(unit)
		return unit, nil
	}
	enc := &encoder{
		cp:              cp,
		fi:              fi,
		reasonSet:       make(map[string]bool),
		symSort:         make(map[int]string),
		symType:         make(map[int]*types.Type),
		strIDs:          make(map[string]int64),
		idToStr:         make(map[int64]string),
		paramEnumDecode: make(map[string]map[int64]string),
	}
	st := newState()

	if fi.Return.Kind != types.KUnit {
		if isResultBigRatType(fi.Return) {
			enc.hasRetResult = true
			enc.usesReal = true
			st.retRes = resultVal{ok: "false", val: "0.0"}
		} else {
			rs, ok := smtSort(fi.Return)
			if !ok {
				enc.unsup(fmt.Sprintf("unsupported return type %s", fi.Return.String()))
			} else {
				enc.retSort = rs
				enc.hasRetVal = true
				enc.noteSort(rs)
				st.retVal = defaultSortValue(rs)
				if isStringLiteralUnion(fi.Return) {
					enc.registerStringUnion(fi.Return)
				}
			}
		}
	}

	for i := range fi.Decl.Params {
		p := &fi.Decl.Params[i]
		pt := fi.Params[i]
		sortName, ok := smtSort(pt)
		if !ok {
			enc.unsup(fmt.Sprintf("unsupported parameter %q of type %s", p.Name, pt.String()))
			continue
		}
		enc.noteSort(sortName)
		if dec := enc.registerStringUnion(pt); len(dec) > 0 {
			enc.paramEnumDecode[p.Name] = dec
		}
		pname := fmt.Sprintf("param_%s", sanitizeIdent(p.Name))
		enc.decls = append(enc.decls, fmt.Sprintf("(declare-const %s %s)", pname, sortName))
		unit.ParamNames = append(unit.ParamNames, p.Name)
		unit.ParamSMT = append(unit.ParamSMT, pname)
		unit.ParamTypes = append(unit.ParamTypes, sortName)
		if cond, ok := enc.typeConstraintExpr(pname, pt); ok && cond != "true" {
			enc.assumptions = append(enc.assumptions, fmt.Sprintf("(assert %s)", cond))
		} else if !ok {
			enc.unsup(fmt.Sprintf("unsupported constraint on parameter %q (%s)", p.Name, pt.String()))
		}
		if sid, has := cp.DeclSymID[p]; has {
			st.vars[sid] = pname
			enc.symSort[sid] = sortName
			enc.symType[sid] = pt
		}
	}

	if len(enc.reasons) == 0 {
		if cp.Core == nil || cp.Core.Funcs[fnName] == nil {
			enc.unsup("missing Core IR for function " + fnName)
		} else {
			enc.encodeCoreStmts(cp.Core.Funcs[fnName].Body, "true", st)
		}
	}
	if len(enc.reasons) > 0 {
		unit.Supported = false
		unit.Reasons = enc.reasons
		unit.Script = renderScript(unit)
		return unit, nil
	}
	unit.Supported = true
	unit.Decls = enc.decls
	unit.Assumptions = enc.assumptions
	unit.VCs = enc.vcs
	if len(enc.paramEnumDecode) > 0 {
		unit.ParamEnumDecode = enc.paramEnumDecode
	}
	switch {
	case enc.usesReal && !enc.usesBV:
		unit.Logic = "QF_LRA"
	case enc.usesReal && enc.usesBV:
		unit.Logic = "ALL"
	default:
		unit.Logic = ""
	}
	unit.Script = renderScript(unit)
	return unit, nil
}

// EmitProgram generates SMT-LIB2 units for all pure functions in deterministic order.
func EmitProgram(cp *checker.CheckedProgram) []*FuncUnit {
	var units []*FuncUnit
	for _, name := range cp.FuncOrder {
		fi := cp.Funcs[name]
		if fi == nil || fi.Decl.IsFlow {
			continue
		}
		u, err := EmitFunction(cp, name)
		if err == nil {
			units = append(units, u)
		}
	}
	return units
}

func sanitizeIdent(s string) string {
	escaped := strings.ReplaceAll(s, "_u", "_uu")
	var b strings.Builder
	modified := false
	for _, r := range escaped {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
			modified = true
		}
	}
	if modified {
		sum := sha256.Sum256([]byte(s))
		fmt.Fprintf(&b, "_u%x", sum[:4])
	}
	return b.String()
}

func (e *encoder) tryConstIntAtom(a checker.CoreAtom, st *state) (int64, bool) {
	switch a.Kind {
	case checker.CoreAtomLit:
		if a.Lit.Kind == ast.LitInt {
			return a.Lit.Int, true
		}
	case checker.CoreAtomConst:
		if a.Const != nil && a.Const.Kind == ast.LitInt {
			return a.Const.Int, true
		}
	case checker.CoreAtomSym:
		if v, ok := st.intConstVars[a.SymID]; ok {
			return v, true
		}
	case checker.CoreAtomTemp:
		if v, ok := st.intConstTemps[a.Name]; ok {
			return v, true
		}
	}
	return 0, false
}

func (e *encoder) tryConstRatAtom(a checker.CoreAtom, st *state) (*big.Rat, bool) {
	switch a.Kind {
	case checker.CoreAtomSym:
		if r, ok := st.ratConstVars[a.SymID]; ok && r != nil {
			return cloneBigRat(r), true
		}
	case checker.CoreAtomTemp:
		if r, ok := st.ratConstTemps[a.Name]; ok && r != nil {
			return cloneBigRat(r), true
		}
	}
	return nil, false
}

func (e *encoder) tryRatCmpAtom(a checker.CoreAtom, st *state) (ratCmpPair, bool) {
	if a.Kind == checker.CoreAtomTemp {
		if p, ok := st.ratCmpTemps[a.Name]; ok {
			return p, true
		}
	}
	return ratCmpPair{}, false
}

func (e *encoder) encodeCoreResultAtom(a checker.CoreAtom, st *state) (resultVal, bool) {
	switch a.Kind {
	case checker.CoreAtomSym:
		if rv, ok := st.resVars[a.SymID]; ok {
			return rv, true
		}
	case checker.CoreAtomTemp:
		if rv, ok := st.resTemps[a.Name]; ok {
			return rv, true
		}
	}
	e.unsup(fmt.Sprintf("unsupported Result<BigRat, Error> operand %s at line %d", a.String(), a.Pos.Line))
	return resultVal{}, false
}

func (e *encoder) encodeCoreStmts(stmts []checker.CoreStmt, pc string, st *state) {
	for i := range stmts {
		e.encodeCoreStmt(&stmts[i], pc, st)
		if len(e.reasons) > 0 {
			return
		}
	}
}

func (e *encoder) encodeCoreStmt(s *checker.CoreStmt, pc string, st *state) {
	act := st.activeCond(pc)
	switch s.Op {
	case checker.CoreOpBind:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid bind at line %d", s.Pos.Line))
			return
		}
		dt := s.Type
		if isResultBigRatType(dt) {
			rv, ok := e.encodeCoreResultAtom(s.Args[0], st)
			if !ok {
				return
			}
			okSym := e.fresh("let_ok_"+sanitizeIdent(s.Dest), "Bool", rv.ok)
			valSym := e.fresh("let_val_"+sanitizeIdent(s.Dest), "Real", rv.val)
			if s.DestSym > 0 {
				st.resVars[s.DestSym] = resultVal{ok: okSym, val: valSym, constVal: cloneBigRat(rv.constVal)}
				e.symType[s.DestSym] = dt
			}
			return
		}
		val := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		sortName, ok := smtSort(dt)
		if !ok {
			e.unsup(fmt.Sprintf("unsupported variable %q of type %s", s.Dest, dt.String()))
			return
		}
		v := e.fresh("let_"+sanitizeIdent(s.Dest), sortName, val)
		if s.DestSym > 0 {
			st.vars[s.DestSym] = v
			e.symSort[s.DestSym] = sortName
			e.symType[s.DestSym] = dt
			if r, ok := e.tryConstRatAtom(s.Args[0], st); ok {
				st.ratConstVars[s.DestSym] = r
			} else {
				delete(st.ratConstVars, s.DestSym)
			}
			if iv, ok := e.tryConstIntAtom(s.Args[0], st); ok {
				st.intConstVars[s.DestSym] = iv
			} else {
				delete(st.intConstVars, s.DestSym)
			}
		}

	case checker.CoreOpAssign:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid assign at line %d", s.Pos.Line))
			return
		}
		if s.DestSym <= 0 {
			e.unsup(fmt.Sprintf("unresolved assignment target %q", s.Dest))
			return
		}
		if isResultBigRatType(e.symType[s.DestSym]) {
			rv, ok := e.encodeCoreResultAtom(s.Args[0], st)
			if !ok {
				return
			}
			prev := st.resVars[s.DestSym]
			mergedOk := fmt.Sprintf("(ite %s %s %s)", act, rv.ok, prev.ok)
			mergedVal := fmt.Sprintf("(ite %s %s %s)", act, rv.val, prev.val)
			var nextConst *big.Rat
			if act == "true" {
				nextConst = cloneBigRat(rv.constVal)
			} else if bigRatEqual(rv.constVal, prev.constVal) {
				nextConst = cloneBigRat(rv.constVal)
			}
			st.resVars[s.DestSym] = resultVal{
				ok:       e.fresh("set_ok_"+sanitizeIdent(s.Dest), "Bool", mergedOk),
				val:      e.fresh("set_val_"+sanitizeIdent(s.Dest), "Real", mergedVal),
				constVal: nextConst,
			}
			return
		}
		val := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		sortName := e.symSort[s.DestSym]
		prev := st.vars[s.DestSym]
		merged := fmt.Sprintf("(ite %s %s %s)", act, val, prev)
		st.vars[s.DestSym] = e.fresh("set_"+sanitizeIdent(s.Dest), sortName, merged)
		if r, ok := e.tryConstRatAtom(s.Args[0], st); ok && act == "true" {
			st.ratConstVars[s.DestSym] = r
		} else {
			delete(st.ratConstVars, s.DestSym)
		}
		if iv, ok := e.tryConstIntAtom(s.Args[0], st); ok && act == "true" {
			st.intConstVars[s.DestSym] = iv
		} else {
			delete(st.intConstVars, s.DestSym)
		}

	case checker.CoreOpUnary:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid unary op at line %d", s.Pos.Line))
			return
		}
		inner := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		switch s.Text {
		case "!":
			st.temps[s.Dest] = smtNot(inner)
		case "-":
			t := s.Args[0].Type
			if t == nil || t.PrimitiveKind() != types.KInt {
				e.unsup(fmt.Sprintf("non-int negation at line %d", s.Pos.Line))
				return
			}
			e.usesBV = true
			e.addVC(s.Pos, "overflow", "-", act, fmt.Sprintf("(neg_ok %s)", inner))
			st.temps[s.Dest] = fmt.Sprintf("(bvneg %s)", inner)
		default:
			e.unsup(fmt.Sprintf("unsupported unary operator %q", s.Text))
		}

	case checker.CoreOpBinary:
		if len(s.Args) != 2 {
			e.unsup(fmt.Sprintf("invalid binary op at line %d", s.Pos.Line))
			return
		}
		// Lazy Real comparison optimization: keep `a.cmp(b) <op> 0` in pure QF_LRA without BitVec.
		if cmpExpr, ok := e.tryEncodeRatCmpBinary(s.Text, s.Args[0], s.Args[1], st); ok {
			st.temps[s.Dest] = cmpExpr
			return
		}
		l := e.encodeCoreAtom(s.Args[0], st)
		r := e.encodeCoreAtom(s.Args[1], st)
		if len(e.reasons) > 0 {
			return
		}
		lt := s.Args[0].Type
		rt := s.Args[1].Type
		if lt == nil {
			e.unsup(fmt.Sprintf("untyped expression at line %d", s.Pos.Line))
			return
		}
		pk := lt.PrimitiveKind()
		if pk == types.KBool {
			switch s.Text {
			case "==":
				st.temps[s.Dest] = fmt.Sprintf("(= %s %s)", l, r)
				return
			case "!=":
				st.temps[s.Dest] = fmt.Sprintf("(not (= %s %s))", l, r)
				return
			}
		}
		if isStringLiteralUnion(lt) || isStringLiteralUnion(rt) {
			switch s.Text {
			case "==":
				st.temps[s.Dest] = fmt.Sprintf("(= %s %s)", l, r)
				return
			case "!=":
				st.temps[s.Dest] = fmt.Sprintf("(not (= %s %s))", l, r)
				return
			}
		}
		if pk != types.KInt {
			e.unsup(fmt.Sprintf("unsupported operand type %s for %q at line %d", lt.String(), s.Text, s.Pos.Line))
			return
		}
		e.usesBV = true
		switch s.Text {
		case "+":
			e.addVC(s.Pos, "overflow", "+", act, fmt.Sprintf("(add_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvadd %s %s)", l, r)
		case "-":
			e.addVC(s.Pos, "overflow", "-", act, fmt.Sprintf("(sub_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvsub %s %s)", l, r)
		case "*":
			e.addVC(s.Pos, "overflow", "*", act, fmt.Sprintf("(mul_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvmul %s %s)", l, r)
		case "/":
			e.addVC(s.Pos, "div_zero_or_overflow", "/", act, fmt.Sprintf("(div_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvsdiv %s %s)", l, r)
		case "%":
			e.addVC(s.Pos, "div_zero_or_overflow", "%", act, fmt.Sprintf("(mod_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvsrem %s %s)", l, r)
		case "==":
			st.temps[s.Dest] = fmt.Sprintf("(= %s %s)", l, r)
		case "!=":
			st.temps[s.Dest] = fmt.Sprintf("(not (= %s %s))", l, r)
		case "<":
			st.temps[s.Dest] = fmt.Sprintf("(bvslt %s %s)", l, r)
		case "<=":
			st.temps[s.Dest] = fmt.Sprintf("(bvsle %s %s)", l, r)
		case ">":
			st.temps[s.Dest] = fmt.Sprintf("(bvsgt %s %s)", l, r)
		case ">=":
			st.temps[s.Dest] = fmt.Sprintf("(bvsge %s %s)", l, r)
		default:
			e.unsup(fmt.Sprintf("unsupported binary operator %q", s.Text))
		}

	case checker.CoreOpShortCircuit:
		if len(s.Args) != 2 {
			e.unsup(fmt.Sprintf("invalid short-circuit op at line %d", s.Pos.Line))
			return
		}
		l := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		guard := l
		if s.Text == "||" {
			guard = smtNot(l)
		}
		rhsPC := smtAnd(pc, guard)
		e.encodeCoreStmts(s.RHSPrep, rhsPC, st)
		if len(e.reasons) > 0 {
			return
		}
		r := e.encodeCoreAtom(s.Args[1], st)
		if len(e.reasons) > 0 {
			return
		}
		if s.Text == "&&" {
			st.temps[s.Dest] = smtAnd(l, r)
		} else {
			st.temps[s.Dest] = smtOr(l, r)
		}

	case checker.CoreOpCall:
		e.encodeCoreCall(s, act, st)

	case checker.CoreOpTry:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid try op at line %d", s.Pos.Line))
			return
		}
		if !isResultBigRatType(s.Args[0].Type) {
			e.unsup(fmt.Sprintf("unsupported try operand type %s at line %d", s.Args[0].Type.String(), s.Pos.Line))
			return
		}
		rv, ok := e.encodeCoreResultAtom(s.Args[0], st)
		if !ok {
			return
		}
		errPath := smtAnd(act, smtNot(rv.ok))
		if e.hasRetResult {
			st.retRes.ok = e.fresh("retok", "Bool", fmt.Sprintf("(ite %s false %s)", errPath, st.retRes.ok))
		}
		st.returned = e.fresh("retf", "Bool", smtOr(st.returned, errPath))
		st.temps[s.Dest] = rv.val
		if rv.constVal != nil {
			st.ratConstTemps[s.Dest] = cloneBigRat(rv.constVal)
		}

	case checker.CoreOpReturn:
		if len(s.Args) > 0 && e.hasRetResult {
			rv, ok := e.encodeCoreResultAtom(s.Args[0], st)
			if !ok {
				return
			}
			st.retRes.ok = e.fresh("retok", "Bool", fmt.Sprintf("(ite %s %s %s)", act, rv.ok, st.retRes.ok))
			st.retRes.val = e.fresh("retv", "Real", fmt.Sprintf("(ite %s %s %s)", act, rv.val, st.retRes.val))
		} else if len(s.Args) > 0 && e.hasRetVal {
			val := e.encodeCoreAtom(s.Args[0], st)
			if len(e.reasons) > 0 {
				return
			}
			if (e.fi.Return.Kind == types.KNamed && e.fi.Return.Base == types.KInt) || isStringLiteralUnion(e.fi.Return) {
				pred, ok := e.typeConstraintExpr(val, e.fi.Return)
				if !ok {
					e.unsup(fmt.Sprintf("unsupported return type constraint on %s at line %d", e.fi.Return.Name, s.Pos.Line))
					return
				}
				if pred != "true" {
					e.addVC(s.Pos, "return_range", e.fi.Return.Name, act, pred)
				}
			}
			st.retVal = e.fresh("retv", e.retSort, fmt.Sprintf("(ite %s %s %s)", act, val, st.retVal))
		}
		st.returned = e.fresh("retf", "Bool", smtOr(st.returned, act))

	case checker.CoreOpBlock:
		e.encodeCoreStmts(s.Body, pc, st)

	case checker.CoreOpIf:
		e.encodeCoreIf(s, pc, st)

	case checker.CoreOpMatch:
		e.encodeCoreMatch(s, pc, st)

	case checker.CoreOpWhile:
		e.unsup(fmt.Sprintf("while loop at line %d requires inductive invariant (not supported in SMT)", s.Pos.Line))

	case checker.CoreOpForIn:
		e.unsup(fmt.Sprintf("for-in loop at line %d is not supported in SMT", s.Pos.Line))

	case checker.CoreOpBranch:
		e.unsup(fmt.Sprintf("loop branch %q at line %d is not supported in SMT", s.Text, s.Pos.Line))

	case checker.CoreOpEmit:
		e.unsup("emit statement in pure fn")

	case checker.CoreOpExpr:
		e.unsup(fmt.Sprintf("expression statement at line %d is not supported in SMT", s.Pos.Line))

	default:
		e.unsup(fmt.Sprintf("unsupported operation at line %d", s.Pos.Line))
	}
}

func (e *encoder) tryEncodeRatCmpBinary(op string, a0, a1 checker.CoreAtom, st *state) (string, bool) {
	p, isL := e.tryRatCmpAtom(a0, st)
	if isL {
		if iv, ok := e.tryConstIntAtom(a1, st); ok && iv == 0 {
			return encodeRealCmp(op, p.lhs, p.rhs)
		}
	}
	p, isR := e.tryRatCmpAtom(a1, st)
	if isR {
		if iv, ok := e.tryConstIntAtom(a0, st); ok && iv == 0 {
			// 0 <op> cmp(lhs, rhs)  <=>  cmp(lhs, rhs) <flipped> 0
			return encodeRealCmp(flipCmpOp(op), p.lhs, p.rhs)
		}
	}
	return "", false
}

func flipCmpOp(op string) string {
	switch op {
	case "<":
		return ">"
	case "<=":
		return ">="
	case ">":
		return "<"
	case ">=":
		return "<="
	default:
		return op
	}
}

func encodeRealCmp(op, lhs, rhs string) (string, bool) {
	switch op {
	case "==":
		return fmt.Sprintf("(= %s %s)", lhs, rhs), true
	case "!=":
		return fmt.Sprintf("(not (= %s %s))", lhs, rhs), true
	case "<":
		return fmt.Sprintf("(< %s %s)", lhs, rhs), true
	case "<=":
		return fmt.Sprintf("(<= %s %s)", lhs, rhs), true
	case ">":
		return fmt.Sprintf("(> %s %s)", lhs, rhs), true
	case ">=":
		return fmt.Sprintf("(>= %s %s)", lhs, rhs), true
	default:
		return "", false
	}
}

func (e *encoder) encodeCoreCall(s *checker.CoreStmt, act string, st *state) {
	switch s.CallKind {
	case checker.CoreCallExtern:
		ext := e.cp.Externs[s.Text]
		if ext != nil && ext.Decl != nil && ext.Decl.GoPkg == "math/big" && ext.Decl.GoSymbol == "NewRat" && len(s.Args) == 2 {
			e.usesReal = true
			num, okNum := e.tryConstIntAtom(s.Args[0], st)
			den, okDen := e.tryConstIntAtom(s.Args[1], st)
			if !okNum || !okDen {
				// QF_LRA boundary: constructing a Real from symbolic int64 BitVec arguments
				// (especially with a symbolic denominator) crosses BV/Real and non-linear division.
				e.unsup(fmt.Sprintf("bigNewRat at line %d requires constant integer arguments in QF_LRA (symbolic conversion reserved for future QF_NRA / Lean 4)", s.Pos.Line))
				return
			}
			if den == 0 {
				e.addVC(s.Pos, "div_zero", "bigNewRat", act, "false")
				st.temps[s.Dest] = "0.0"
				return
			}
			r := big.NewRat(num, den)
			st.temps[s.Dest] = ratLitSMT(r)
			st.ratConstTemps[s.Dest] = r
			return
		}
		e.unsup(fmt.Sprintf("unsupported extern call %q at line %d", s.Text, s.Pos.Line))

	case checker.CoreCallTypeWiden:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid widen call at line %d", s.Pos.Line))
			return
		}
		if isStringLiteralUnion(s.TargetType) {
			e.registerStringUnion(s.TargetType)
		}
		v := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		st.temps[s.Dest] = v
		if iv, ok := e.tryConstIntAtom(s.Args[0], st); ok {
			st.intConstTemps[s.Dest] = iv
		}

	case checker.CoreCallMethod:
		if len(s.Args) == 2 && isBigRatType(s.Args[0].Type) {
			e.encodeBigRatMethod(s, act, st)
			return
		}
		e.unsup(fmt.Sprintf("unsupported method call %q at line %d", s.Text, s.Pos.Line))

	case checker.CoreCallBuiltin:
		switch s.Text {
		case "Ok":
			if isResultBigRatType(s.Type) && len(s.Args) == 1 {
				e.usesReal = true
				v := e.encodeCoreAtom(s.Args[0], st)
				if len(e.reasons) > 0 {
					return
				}
				rc, _ := e.tryConstRatAtom(s.Args[0], st)
				st.resTemps[s.Dest] = resultVal{ok: "true", val: v, constVal: rc}
				return
			}
		case "Err":
			if isResultBigRatType(s.Type) && len(s.Args) == 1 {
				e.usesReal = true
				st.resTemps[s.Dest] = resultVal{ok: "false", val: "0.0"}
				return
			}
		case "error":
			// Only used as payload for Err(...); no SMT value needed.
			st.temps[s.Dest] = ""
			return
		}
		e.unsup(fmt.Sprintf("unsupported builtin call %q at line %d", s.Text, s.Pos.Line))

	default:
		e.unsup(fmt.Sprintf("unsupported call %q at line %d", s.Text, s.Pos.Line))
	}
}

func (e *encoder) encodeBigRatMethod(s *checker.CoreStmt, _ string, st *state) {
	e.usesReal = true
	l := e.encodeCoreAtom(s.Args[0], st)
	r := e.encodeCoreAtom(s.Args[1], st)
	if len(e.reasons) > 0 {
		return
	}
	lc, lIsConst := e.tryConstRatAtom(s.Args[0], st)
	rc, rIsConst := e.tryConstRatAtom(s.Args[1], st)

	switch s.Text {
	case "add":
		st.temps[s.Dest] = fmt.Sprintf("(+ %s %s)", l, r)
		if lIsConst && rIsConst {
			st.ratConstTemps[s.Dest] = new(big.Rat).Add(lc, rc)
		}
	case "sub":
		st.temps[s.Dest] = fmt.Sprintf("(- %s %s)", l, r)
		if lIsConst && rIsConst {
			st.ratConstTemps[s.Dest] = new(big.Rat).Sub(lc, rc)
		}
	case "mul":
		// QF_LRA linearity boundary: at least one operand must be a known rational constant.
		// Symbolic * symbolic multiplication is non-linear (reserved for future QF_NRA / Lean 4).
		if !lIsConst && !rIsConst {
			e.unsup(fmt.Sprintf("non-linear BigRat multiplication (variable * variable) at line %d is outside QF_LRA; reserved for future QF_NRA / Lean 4", s.Pos.Line))
			return
		}
		if lIsConst && rIsConst {
			prod := new(big.Rat).Mul(lc, rc)
			st.temps[s.Dest] = ratLitSMT(prod)
			st.ratConstTemps[s.Dest] = prod
		} else if lIsConst {
			st.temps[s.Dest] = scaleRealSMT(r, lc)
		} else {
			st.temps[s.Dest] = scaleRealSMT(l, rc)
		}
	case "quo":
		// QF_LRA linearity boundary: divisor must be a known rational constant.
		// Symbolic division is non-linear (reserved for future QF_NRA / Lean 4).
		if !rIsConst {
			e.unsup(fmt.Sprintf("non-linear BigRat division (divisor is non-constant) at line %d is outside QF_LRA; reserved for future QF_NRA / Lean 4", s.Pos.Line))
			return
		}
		// BigRat.quo returns Result<BigRat, Error>; division by constant zero models the Err branch.
		if rc.Sign() == 0 {
			st.resTemps[s.Dest] = resultVal{ok: "false", val: "0.0"}
			return
		}
		if lIsConst {
			qConst := new(big.Rat).Quo(lc, rc)
			st.resTemps[s.Dest] = resultVal{ok: "true", val: ratLitSMT(qConst), constVal: qConst}
			return
		}
		inv := new(big.Rat).Inv(rc)
		st.resTemps[s.Dest] = resultVal{ok: "true", val: scaleRealSMT(l, inv)}
	case "cmp":
		// Defer BitVec materialization so `a.cmp(b) <op> 0` stays in pure QF_LRA.
		st.ratCmpTemps[s.Dest] = ratCmpPair{lhs: l, rhs: r}
	default:
		e.unsup(fmt.Sprintf("unsupported BigRat method %q at line %d", s.Text, s.Pos.Line))
	}
}

func (e *encoder) mergeStates(st *state, branchConds []string, branchStates []*state, elseSt *state) {
	// Merge normal variables existing in outer scope st in deterministic order.
	var sids []int
	for sid := range st.vars {
		sids = append(sids, sid)
	}
	sort.Ints(sids)
	for _, sid := range sids {
		acc := elseSt.vars[sid]
		changed := acc != st.vars[sid]
		for i := len(branchStates) - 1; i >= 0; i-- {
			bv := branchStates[i].vars[sid]
			if bv != acc {
				changed = true
				acc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], bv, acc)
			}
		}
		if changed {
			st.vars[sid] = e.fresh("phi", e.symSort[sid], acc)
		}
		// Preserve rational constant only if every branch agrees on the exact same constant.
		if rc, ok := elseSt.ratConstVars[sid]; ok {
			same := true
			for _, bst := range branchStates {
				if !bigRatEqual(bst.ratConstVars[sid], rc) {
					same = false
					break
				}
			}
			if same {
				st.ratConstVars[sid] = cloneBigRat(rc)
			} else {
				delete(st.ratConstVars, sid)
			}
		} else {
			delete(st.ratConstVars, sid)
		}
		if iv, ok := elseSt.intConstVars[sid]; ok {
			same := true
			for _, bst := range branchStates {
				if biv, bok := bst.intConstVars[sid]; !bok || biv != iv {
					same = false
					break
				}
			}
			if same {
				st.intConstVars[sid] = iv
			} else {
				delete(st.intConstVars, sid)
			}
		} else {
			delete(st.intConstVars, sid)
		}
	}

	// Merge Result<BigRat, Error> variables.
	var rsids []int
	for sid := range st.resVars {
		rsids = append(rsids, sid)
	}
	sort.Ints(rsids)
	for _, sid := range rsids {
		accOk := elseSt.resVars[sid].ok
		accVal := elseSt.resVars[sid].val
		changedOk := accOk != st.resVars[sid].ok
		changedVal := accVal != st.resVars[sid].val
		for i := len(branchStates) - 1; i >= 0; i-- {
			rv := branchStates[i].resVars[sid]
			if rv.ok != accOk {
				changedOk = true
				accOk = fmt.Sprintf("(ite %s %s %s)", branchConds[i], rv.ok, accOk)
			}
			if rv.val != accVal {
				changedVal = true
				accVal = fmt.Sprintf("(ite %s %s %s)", branchConds[i], rv.val, accVal)
			}
		}
		next := st.resVars[sid]
		if changedOk {
			next.ok = e.fresh("phiok", "Bool", accOk)
		}
		if changedVal {
			next.val = e.fresh("phival", "Real", accVal)
		}
		next.constVal = nil
		st.resVars[sid] = next
	}

	retAcc := elseSt.returned
	for i := len(branchStates) - 1; i >= 0; i-- {
		if branchStates[i].returned != retAcc {
			retAcc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], branchStates[i].returned, retAcc)
		}
	}
	if retAcc != st.returned {
		st.returned = e.fresh("phiret", "Bool", retAcc)
	}
	if e.hasRetVal {
		rvAcc := elseSt.retVal
		for i := len(branchStates) - 1; i >= 0; i-- {
			if branchStates[i].retVal != rvAcc {
				rvAcc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], branchStates[i].retVal, rvAcc)
			}
		}
		if rvAcc != st.retVal {
			st.retVal = e.fresh("phirv", e.retSort, rvAcc)
		}
	}
	if e.hasRetResult {
		okAcc := elseSt.retRes.ok
		valAcc := elseSt.retRes.val
		for i := len(branchStates) - 1; i >= 0; i-- {
			if branchStates[i].retRes.ok != okAcc {
				okAcc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], branchStates[i].retRes.ok, okAcc)
			}
			if branchStates[i].retRes.val != valAcc {
				valAcc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], branchStates[i].retRes.val, valAcc)
			}
		}
		if okAcc != st.retRes.ok {
			st.retRes.ok = e.fresh("phirvok", "Bool", okAcc)
		}
		if valAcc != st.retRes.val {
			st.retRes.val = e.fresh("phirvval", "Real", valAcc)
		}
	}
}

func (e *encoder) encodeCoreIf(ifSt *checker.CoreStmt, pc string, st *state) {
	remCond := "true"
	var branchConds []string
	var branchStates []*state

	for _, br := range ifSt.Branches {
		evalPC := smtAnd(pc, remCond)
		e.encodeCoreStmts(br.Prep, evalPC, st)
		if len(e.reasons) > 0 {
			return
		}
		cExpr := e.encodeCoreAtom(br.Cond, st)
		if len(e.reasons) > 0 {
			return
		}
		cSym := e.fresh("cond", "Bool", cExpr)
		thisCond := smtAnd(remCond, cSym)
		bst := st.clone()
		e.encodeCoreStmts(br.Body, smtAnd(pc, thisCond), bst)
		if len(e.reasons) > 0 {
			return
		}
		branchConds = append(branchConds, thisCond)
		branchStates = append(branchStates, bst)
		remCond = smtAnd(remCond, smtNot(cSym))
	}
	elseSt := st.clone()
	if len(ifSt.Else) > 0 {
		e.encodeCoreStmts(ifSt.Else, smtAnd(pc, remCond), elseSt)
		if len(e.reasons) > 0 {
			return
		}
	}
	e.mergeStates(st, branchConds, branchStates, elseSt)
}

func (e *encoder) encodeLitValue(l ast.Literal) (string, bool) {
	switch l.Kind {
	case ast.LitInt:
		e.usesBV = true
		return bv64(l.Int), true
	case ast.LitBool:
		if l.Bool {
			return "true", true
		}
		return "false", true
	case ast.LitString:
		e.usesBV = true
		return bv64(e.internStrLit(l.Str)), true
	default:
		return "", false
	}
}

func (e *encoder) encodeCoreMatch(mSt *checker.CoreStmt, pc string, st *state) {
	if len(mSt.Args) != 1 {
		e.unsup(fmt.Sprintf("invalid match at line %d", mSt.Pos.Line))
		return
	}
	subjAtom := mSt.Args[0]
	isResSubj := isResultBigRatType(subjAtom.Type)
	var subjExpr string
	var subjRes resultVal
	if isResSubj {
		var ok bool
		subjRes, ok = e.encodeCoreResultAtom(subjAtom, st)
		if !ok {
			return
		}
	} else {
		subjExpr = e.encodeCoreAtom(subjAtom, st)
		if len(e.reasons) > 0 {
			return
		}
	}

	remCond := "true"
	var armConds []string
	var armStates []*state
	var armVals []string
	var armResVals []resultVal
	var armRatConsts []*big.Rat
	valIsRes := mSt.ValueMode && isResultBigRatType(mSt.Type)

	for _, arm := range mSt.Arms {
		var patCond string
		switch arm.Pattern.Kind {
		case ast.PatWildcard:
			patCond = "true"
		case ast.PatLiterals:
			if isResSubj {
				e.unsup(fmt.Sprintf("literal pattern on Result at line %d", arm.Pos.Line))
				return
			}
			patCond = "false"
			for _, lit := range arm.Pattern.Literals {
				lv, ok := e.encodeLitValue(lit)
				if !ok {
					e.unsup(fmt.Sprintf("unsupported match literal pattern at line %d", arm.Pos.Line))
					return
				}
				patCond = smtOr(patCond, fmt.Sprintf("(= %s %s)", subjExpr, lv))
			}
		case ast.PatOk:
			if !isResSubj {
				e.unsup(fmt.Sprintf("Ok pattern on non-Result subject at line %d", arm.Pos.Line))
				return
			}
			patCond = subjRes.ok
		case ast.PatErr:
			if !isResSubj {
				e.unsup(fmt.Sprintf("Err pattern on non-Result subject at line %d", arm.Pos.Line))
				return
			}
			patCond = smtNot(subjRes.ok)
		default:
			e.unsup(fmt.Sprintf("unsupported match pattern kind at line %d", arm.Pos.Line))
			return
		}

		cSym := patCond
		if patCond != "true" && patCond != "false" {
			cSym = e.fresh("mcond", "Bool", patCond)
		}
		thisCond := smtAnd(remCond, cSym)
		astSt := st.clone()
		if arm.Pattern.Kind == ast.PatOk && arm.BindSym > 0 {
			astSt.vars[arm.BindSym] = subjRes.val
			e.symSort[arm.BindSym] = "Real"
			e.symType[arm.BindSym] = arm.BindType
			if subjRes.constVal != nil {
				astSt.ratConstVars[arm.BindSym] = cloneBigRat(subjRes.constVal)
			}
		}
		e.encodeCoreStmts(arm.Body, smtAnd(pc, thisCond), astSt)
		if len(e.reasons) > 0 {
			return
		}
		if mSt.ValueMode {
			if arm.Result == nil {
				e.unsup(fmt.Sprintf("value-mode match arm missing result at line %d", arm.Pos.Line))
				return
			}
			if valIsRes {
				rv, ok := e.encodeCoreResultAtom(*arm.Result, astSt)
				if !ok {
					return
				}
				armResVals = append(armResVals, rv)
			} else {
				v := e.encodeCoreAtom(*arm.Result, astSt)
				if len(e.reasons) > 0 {
					return
				}
				armVals = append(armVals, v)
				rc, _ := e.tryConstRatAtom(*arm.Result, astSt)
				armRatConsts = append(armRatConsts, rc)
			}
		}
		armConds = append(armConds, thisCond)
		armStates = append(armStates, astSt)
		remCond = smtAnd(remCond, smtNot(cSym))
	}

	elseSt := st.clone()
	e.mergeStates(st, armConds, armStates, elseSt)

	if mSt.ValueMode && len(armConds) > 0 {
		if valIsRes {
			okAcc := armResVals[len(armResVals)-1].ok
			valAcc := armResVals[len(armResVals)-1].val
			for i := len(armResVals) - 2; i >= 0; i-- {
				if armResVals[i].ok != okAcc {
					okAcc = fmt.Sprintf("(ite %s %s %s)", armConds[i], armResVals[i].ok, okAcc)
				}
				if armResVals[i].val != valAcc {
					valAcc = fmt.Sprintf("(ite %s %s %s)", armConds[i], armResVals[i].val, valAcc)
				}
			}
			st.resTemps[mSt.Dest] = resultVal{
				ok:  e.fresh("mres_ok", "Bool", okAcc),
				val: e.fresh("mres_val", "Real", valAcc),
			}
		} else {
			resSort, ok := smtSort(mSt.Type)
			if !ok {
				e.unsup(fmt.Sprintf("unsupported match result type %s at line %d", mSt.Type.String(), mSt.Pos.Line))
				return
			}
			acc := armVals[len(armVals)-1]
			for i := len(armVals) - 2; i >= 0; i-- {
				if armVals[i] != acc {
					acc = fmt.Sprintf("(ite %s %s %s)", armConds[i], armVals[i], acc)
				}
			}
			st.temps[mSt.Dest] = e.fresh("mval", resSort, acc)
			if len(armRatConsts) > 0 && armRatConsts[0] != nil {
				same := true
				for i := 1; i < len(armRatConsts); i++ {
					if !bigRatEqual(armRatConsts[i], armRatConsts[0]) {
						same = false
						break
					}
				}
				if same {
					st.ratConstTemps[mSt.Dest] = cloneBigRat(armRatConsts[0])
				}
			}
		}
	}
}

func (e *encoder) encodeCoreAtom(a checker.CoreAtom, st *state) string {
	switch a.Kind {
	case checker.CoreAtomLit:
		if v, ok := e.encodeLitValue(a.Lit); ok {
			return v
		}
		e.unsup(fmt.Sprintf("unsupported literal at line %d", a.Pos.Line))
		return ""
	case checker.CoreAtomSym:
		if sym, has := st.vars[a.SymID]; has {
			return sym
		}
		e.unsup(fmt.Sprintf("unsupported identifier %q at line %d", a.Name, a.Pos.Line))
		return ""
	case checker.CoreAtomConst:
		if a.Const != nil {
			switch a.Const.Kind {
			case ast.LitInt:
				e.usesBV = true
				return bv64(a.Const.Int)
			case ast.LitBool:
				if a.Const.Bool {
					return "true"
				}
				return "false"
			case ast.LitString:
				e.usesBV = true
				return bv64(e.internStrLit(a.Const.Str))
			}
		}
		e.unsup(fmt.Sprintf("unsupported identifier %q at line %d", a.Name, a.Pos.Line))
		return ""
	case checker.CoreAtomTemp:
		if sym, has := st.temps[a.Name]; has {
			return sym
		}
		if p, isCmp := st.ratCmpTemps[a.Name]; isCmp {
			// Materialize deferred BigRat.cmp result into signed 64-bit BitVec (-1, 0, 1).
			e.usesBV = true
			return fmt.Sprintf("(ite (< %s %s) %s (ite (= %s %s) %s %s))",
				p.lhs, p.rhs, bv64(-1), p.lhs, p.rhs, bv64(0), bv64(1))
		}
		e.unsup(fmt.Sprintf("unsupported temporary %q at line %d", a.Name, a.Pos.Line))
		return ""
	default:
		e.unsup(fmt.Sprintf("unsupported operand %s at line %d", a.String(), a.Pos.Line))
		return ""
	}
}
