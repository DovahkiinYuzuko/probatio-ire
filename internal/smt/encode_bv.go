package smt

import (
	"crypto/sha256"
	"fmt"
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

func typeConstraintExpr(sym string, t *types.Type) (string, bool) {
	if t == nil {
		return "", false
	}
	if t.Kind == types.KInt {
		return "true", true
	}
	if t.Kind == types.TBool.Kind {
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

func smtSort(t *types.Type) (string, bool) {
	if t == nil {
		return "", false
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

type encoder struct {
	cp          *checker.CheckedProgram
	fi          *checker.FuncInfo
	seq         int
	vcSeq       int
	decls       []string
	assumptions []string
	vcs         []VC
	reasons     []string
	reasonSet   map[string]bool
	symSort     map[int]string
	symType     map[int]*types.Type
	retSort     string
	hasRetVal   bool
}

func (e *encoder) unsup(msg string) {
	if !e.reasonSet[msg] {
		e.reasonSet[msg] = true
		e.reasons = append(e.reasons, msg)
	}
}

func (e *encoder) fresh(prefix, sortName, expr string) string {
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
	vars     map[int]string
	temps    map[string]string
	returned string // Bool SMT expr
	retVal   string // SMT expr matching retSort
}

func (s *state) clone() *state {
	c := &state{
		vars:     make(map[int]string, len(s.vars)),
		temps:    make(map[string]string, len(s.temps)),
		returned: s.returned,
		retVal:   s.retVal,
	}
	for k, v := range s.vars {
		c.vars[k] = v
	}
	for k, v := range s.temps {
		c.temps[k] = v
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
		cp:        cp,
		fi:        fi,
		reasonSet: make(map[string]bool),
		symSort:   make(map[int]string),
		symType:   make(map[int]*types.Type),
	}
	st := &state{vars: make(map[int]string), temps: make(map[string]string), returned: "false"}

	if fi.Return.Kind != types.KUnit {
		rs, ok := smtSort(fi.Return)
		if !ok {
			enc.unsup(fmt.Sprintf("unsupported return type %s", fi.Return.String()))
		} else {
			enc.retSort = rs
			enc.hasRetVal = true
			if rs == "Bool" {
				st.retVal = "false"
			} else {
				st.retVal = bv64(0)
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
		pname := fmt.Sprintf("param_%s", sanitizeIdent(p.Name))
		enc.decls = append(enc.decls, fmt.Sprintf("(declare-const %s %s)", pname, sortName))
		unit.ParamNames = append(unit.ParamNames, p.Name)
		unit.ParamSMT = append(unit.ParamSMT, pname)
		unit.ParamTypes = append(unit.ParamTypes, sortName)
		if cond, ok := typeConstraintExpr(pname, pt); ok && cond != "true" {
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
		val := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		dt := s.Type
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
		}

	case checker.CoreOpAssign:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid assign at line %d", s.Pos.Line))
			return
		}
		val := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		if s.DestSym <= 0 {
			e.unsup(fmt.Sprintf("unresolved assignment target %q", s.Dest))
			return
		}
		sortName := e.symSort[s.DestSym]
		prev := st.vars[s.DestSym]
		merged := fmt.Sprintf("(ite %s %s %s)", act, val, prev)
		st.vars[s.DestSym] = e.fresh("set_"+sanitizeIdent(s.Dest), sortName, merged)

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
		l := e.encodeCoreAtom(s.Args[0], st)
		r := e.encodeCoreAtom(s.Args[1], st)
		if len(e.reasons) > 0 {
			return
		}
		lt := s.Args[0].Type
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
		if pk != types.KInt {
			e.unsup(fmt.Sprintf("unsupported operand type %s for %q at line %d", lt.String(), s.Text, s.Pos.Line))
			return
		}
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

	case checker.CoreOpReturn:
		if len(s.Args) > 0 && e.hasRetVal {
			val := e.encodeCoreAtom(s.Args[0], st)
			if len(e.reasons) > 0 {
				return
			}
			if e.fi.Return.Kind == types.KNamed && e.fi.Return.Base == types.KInt {
				pred, ok := typeConstraintExpr(val, e.fi.Return)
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

	case checker.CoreOpWhile:
		e.unsup(fmt.Sprintf("while loop at line %d requires inductive invariant (not supported in QF_BV)", s.Pos.Line))

	case checker.CoreOpForIn:
		e.unsup(fmt.Sprintf("for-in loop at line %d is not supported in QF_BV", s.Pos.Line))

	case checker.CoreOpBranch:
		e.unsup(fmt.Sprintf("loop branch %q at line %d is not supported in QF_BV", s.Text, s.Pos.Line))

	case checker.CoreOpEmit:
		e.unsup("emit statement in pure fn")

	case checker.CoreOpExpr:
		e.unsup(fmt.Sprintf("expression statement at line %d is not supported in QF_BV", s.Pos.Line))

	default:
		e.unsup(fmt.Sprintf("unsupported operation at line %d", s.Pos.Line))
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

	// Merge only variables existing in outer scope st in deterministic order.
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
}

func (e *encoder) encodeCoreAtom(a checker.CoreAtom, st *state) string {
	switch a.Kind {
	case checker.CoreAtomLit:
		switch a.Lit.Kind {
		case ast.LitInt:
			return bv64(a.Lit.Int)
		case ast.LitBool:
			if a.Lit.Bool {
				return "true"
			}
			return "false"
		default:
			e.unsup(fmt.Sprintf("unsupported literal at line %d", a.Pos.Line))
			return ""
		}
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
				return bv64(a.Const.Int)
			case ast.LitBool:
				if a.Const.Bool {
					return "true"
				}
				return "false"
			}
		}
		e.unsup(fmt.Sprintf("unsupported identifier %q at line %d", a.Name, a.Pos.Line))
		return ""
	case checker.CoreAtomTemp:
		if sym, has := st.temps[a.Name]; has {
			return sym
		}
		e.unsup(fmt.Sprintf("unsupported temporary %q at line %d", a.Name, a.Pos.Line))
		return ""
	default:
		e.unsup(fmt.Sprintf("unsupported operand %s at line %d", a.String(), a.Pos.Line))
		return ""
	}
}
