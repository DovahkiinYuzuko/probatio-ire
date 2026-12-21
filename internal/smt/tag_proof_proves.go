package smt

import (
	"fmt"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"strings"
)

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
