package checker

import (
	"fmt"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/types"
)

// --- Match checking (exhaustiveness, dead cases, Result Ok proof tags) ---

func matchHasOptionPatterns(m *ast.MatchExpr) bool {
	for _, arm := range m.Arms {
		if arm.Pattern.Kind == ast.PatSome || arm.Pattern.Kind == ast.PatNone {
			return true
		}
	}
	return false
}

func (ec *envChecker) checkMatchStmt(m *ast.MatchExpr, sc *scope) bool {
	ec.cp.MatchValueMode[m] = false
	subjT, priorExcludes, okTags := ec.inspectMatchSubject(m, sc)
	ec.verifyMatchPatterns(m, subjT, priorExcludes)
	var live []*scope
	allTerm := len(m.Arms) > 0
	subjName, subjValKey := matchSubjectIdent(m.Subject, sc)
	for i := range m.Arms {
		arm := &m.Arms[i]
		asc := sc.clone()
		ec.bindPattern(arm, subjT, okTags, asc)
		if arm.Pattern.Kind == ast.PatOk && subjName != "" {
			if ss, exists := sc.vars[subjName]; exists && ss.id > 0 && len(ss.okTags) > 0 {
				var transferred []DeferredTagSlot
				for _, tf := range ss.okTags {
					transferred = appendDeferredSlot(transferred, DeferredTagSlot{SymID: ss.id, VarName: subjName, Base: tf.base})
				}
				ec.cp.MatchTransferredTags[m] = mergeDeferredSlots(ec.cp.MatchTransferredTags[m], transferred)
			}
			clearPendingOkTags(asc, subjName, subjValKey)
		}
		term := false
		if arm.Body != nil {
			term = ec.checkBlock(arm.Body, asc)
		} else {
			t := ec.checkExpr(arm.Expr, nil, asc)
			if t.Kind == types.KResult {
				ec.err(arm.Expr.GetPos(), "E_UNHANDLED_RESULT", "error-handling", diag.CatCodeFix, ec.symName(), "", "unhandled Result value in match arm")
			}
		}
		if !term {
			allTerm = false
			live = append(live, asc)
		}
	}
	if !allTerm && len(live) > 0 {
		sc.intersectFrom(live, ec.nextValKey)
	}
	return allTerm
}

func (ec *envChecker) checkMatchValue(m *ast.MatchExpr, expected *types.Type, sc *scope) *types.Type {
	subjT, priorExcludes, okTags := ec.inspectMatchSubject(m, sc)
	ec.verifyMatchPatterns(m, subjT, priorExcludes)
	resT := expected
	if resT != nil && resT.Kind == types.KUnit {
		ec.cp.MatchValueMode[m] = false
	} else {
		ec.cp.MatchValueMode[m] = true
	}
	var live []*scope
	allTerm := len(m.Arms) > 0
	// Pre-scan for empty `{}` arm when expected type is Map<string, V> (BUG-28).
	if resT != nil && resT.Kind == types.KMap {
		for i := range m.Arms {
			if m.Arms[i].Body != nil && len(m.Arms[i].Body.Stmts) == 0 && m.Arms[i].Expr == nil {
				m.Arms[i].Expr = &ast.MapLitExpr{Pos: m.Arms[i].Body.Pos}
				m.Arms[i].Body = nil
			}
		}
	}
	subjName, subjValKey := matchSubjectIdent(m.Subject, sc)
	var nonTermBlockArms []*ast.MatchArm
	hasMutExprArm := false
	for i := range m.Arms {
		arm := &m.Arms[i]
		asc := sc.clone()
		ec.bindPattern(arm, subjT, okTags, asc)
		if arm.Pattern.Kind == ast.PatOk && subjName != "" {
			if ss, exists := sc.vars[subjName]; exists && ss.id > 0 && len(ss.okTags) > 0 {
				var transferred []DeferredTagSlot
				for _, tf := range ss.okTags {
					transferred = appendDeferredSlot(transferred, DeferredTagSlot{SymID: ss.id, VarName: subjName, Base: tf.base})
				}
				ec.cp.MatchTransferredTags[m] = mergeDeferredSlots(ec.cp.MatchTransferredTags[m], transferred)
			}
			clearPendingOkTags(asc, subjName, subjValKey)
		}
		if arm.Body != nil {
			term := ec.checkBlock(arm.Body, asc)
			if !term {
				allTerm = false
				live = append(live, asc)
				nonTermBlockArms = append(nonTermBlockArms, arm)
			}
			continue
		}
		allTerm = false
		at := ec.checkExpr(arm.Expr, resT, asc)
		if len(ExprMutatedSyms(ec.cp, arm.Expr)) > 0 || IsStmtModeUnitMatch(ec.cp, arm.Expr) {
			hasMutExprArm = true
		}
		if resT == nil && at.Kind != types.KInvalid {
			resT = at
			if resT.Kind == types.KUnit {
				ec.cp.MatchValueMode[m] = false
			}
		}
		live = append(live, asc)
	}
	isUnitResult := (resT != nil && resT.Kind == types.KUnit) || (resT == nil && !allTerm)
	if isUnitResult && (len(nonTermBlockArms) > 0 || hasMutExprArm) {
		ec.cp.MatchValueMode[m] = false
		ec.err(m.Pos, "E_MATCH_STMT_IN_EXPR", "syntax", diag.CatCodeFix, ec.symName(),
			"Lift this `match` out of the expression into a standalone statement",
			"statement-mode Unit `match` cannot be used inside an expression")
	} else if ec.cp.MatchValueMode[m] {
		for _, arm := range nonTermBlockArms {
			ec.err(arm.Pos, "E_MATCH_ARM", "type", diag.CatCodeFix, ec.symName(),
				"Use an expression arm `pat => value` when using match as a value",
				"block arm in value-producing match must return from the enclosing function")
		}
	}
	if !allTerm && len(live) > 0 {
		sc.intersectFrom(live, ec.nextValKey)
	}
	if resT == nil {
		if allTerm {
			return types.TUnit
		}
		return types.TInvalid
	}
	return resT
}

func (ec *envChecker) inspectMatchSubject(m *ast.MatchExpr, sc *scope) (*types.Type, map[string]bool, []tagFact) {
	subj := m.Subject
	st := ec.checkExpr(subj, nil, sc)
	var excludes map[string]bool
	var okTags []tagFact
	if id, ok := subj.(*ast.IdentExpr); ok {
		if s, exists := sc.vars[id.Name]; exists {
			excludes = s.excludes
			okTags = s.okTags
			if st.Kind == types.KOption && s.narrowedNonNone && !matchHasOptionPatterns(m) {
				ec.cp.NarrowedIdents[id] = st.Elem
				st = st.Elem
			}
		}
	} else if call, ok := subj.(*ast.CallExpr); ok {
		okTags = ec.pendingFacts[call]
	}
	return st, excludes, okTags
}

func (ec *envChecker) bindPattern(arm *ast.MatchArm, subjT *types.Type, okTags []tagFact, asc *scope) {
	pat := arm.Pattern
	switch pat.Kind {
	case ast.PatSome:
		var et *types.Type = types.TInvalid
		if subjT.Kind == types.KOption {
			et = subjT.Elem
		}
		ec.cp.VarTypes[arm] = et
		if pat.Bind != "" && pat.Bind != "_" {
			sid := ec.nextSymID()
			ec.cp.DeclSymID[arm] = sid
			asc.vars[pat.Bind] = sym{id: sid, valKey: ec.nextValKey(), typ: et}
		}
	case ast.PatOk:
		var et *types.Type = types.TInvalid
		if subjT.Kind == types.KResult {
			et = subjT.Elem
		}
		ec.cp.VarTypes[arm] = et
		if pat.Bind != "" && pat.Bind != "_" {
			sid := ec.nextSymID()
			ec.cp.DeclSymID[arm] = sid
			asc.vars[pat.Bind] = sym{id: sid, valKey: ec.nextValKey(), typ: et}
		}
		if len(okTags) > 0 {
			skip := make(map[string]bool, len(okTags))
			bases := make([]string, 0, len(okTags))
			for _, tf := range okTags {
				skip[tf.base] = true
				bases = append(bases, tf.base)
			}
			ec.cascadeInvalidateDependents(asc, unionStrings(nil, bases), func(parent string) string {
				return fmt.Sprintf("parent tag %q was re-issued", parent)
			}, skip)
			for _, tf := range okTags {
				asc.tags[tf.factKey] = tf.clone()
				asc.clearTagLoss(tf.factKey, tf.base)
			}
		}
	case ast.PatErr:
		ec.cp.VarTypes[arm] = types.TError
		if pat.Bind != "" && pat.Bind != "_" {
			sid := ec.nextSymID()
			ec.cp.DeclSymID[arm] = sid
			asc.vars[pat.Bind] = sym{id: sid, valKey: ec.nextValKey(), typ: types.TError}
		}
	}
}

func (ec *envChecker) verifyMatchPatterns(m *ast.MatchExpr, subjT *types.Type, priorExcludes map[string]bool) {
	if subjT.Kind == types.KInvalid {
		return
	}
	hasWildcard := false
	seenLit := make(map[string]bool)
	for ex := range priorExcludes {
		seenLit[ex] = true
	}
	seenSome, seenNone, seenOk, seenErr := false, false, false, false
	seenTrue, seenFalse := false, false

	validUnion := make(map[string]bool)
	if subjT.Kind == types.KNamed && subjT.IsUnion {
		for _, l := range subjT.Literals {
			validUnion[types.FormatLiteral(l)] = true
		}
	}

	for _, arm := range m.Arms {
		p := arm.Pattern
		if hasWildcard {
			ec.err(arm.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(), "Remove unreachable arms after `_`", "unreachable match arm after wildcard `_`")
			continue
		}
		switch p.Kind {
		case ast.PatWildcard:
			alreadyFull := false
			switch {
			case subjT.Kind == types.KOption && seenSome && seenNone:
				alreadyFull = true
			case subjT.Kind == types.KResult && seenOk && seenErr:
				alreadyFull = true
			case subjT.Kind == types.KBool && seenTrue && seenFalse:
				alreadyFull = true
			case subjT.Kind == types.KNamed && subjT.IsUnion && len(validUnion) > 0:
				alreadyFull = true
				for k := range validUnion {
					if !seenLit[k] {
						alreadyFull = false
						break
					}
				}
			}
			if alreadyFull {
				ec.err(arm.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(), "Remove redundant wildcard `_` arm", "unreachable wildcard `_` arm: all cases are already covered")
			}
			hasWildcard = true
		case ast.PatSome:
			if subjT.Kind != types.KOption {
				ec.err(p.Pos, "E_BAD_PATTERN", "type", diag.CatCodeFix, ec.symName(), "", "pattern Some(...) only matches Option types, got %s", subjT.String())
			} else if seenSome {
				ec.err(p.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(), "", "duplicate Some(...) arm in match")
			}
			seenSome = true
		case ast.PatNone:
			if subjT.Kind != types.KOption {
				ec.err(p.Pos, "E_BAD_PATTERN", "type", diag.CatCodeFix, ec.symName(), "", "pattern None only matches Option types, got %s", subjT.String())
			} else if seenNone {
				ec.err(p.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(), "", "duplicate None arm in match")
			}
			seenNone = true
		case ast.PatOk:
			if subjT.Kind != types.KResult {
				ec.err(p.Pos, "E_BAD_PATTERN", "type", diag.CatCodeFix, ec.symName(), "", "pattern Ok(...) only matches Result types, got %s", subjT.String())
			} else if seenOk {
				ec.err(p.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(), "", "duplicate Ok(...) arm in match")
			}
			seenOk = true
		case ast.PatErr:
			if subjT.Kind != types.KResult {
				ec.err(p.Pos, "E_BAD_PATTERN", "type", diag.CatCodeFix, ec.symName(), "", "pattern Err(...) only matches Result types, got %s", subjT.String())
			} else if seenErr {
				ec.err(p.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(), "", "duplicate Err(...) arm in match")
			}
			seenErr = true
		case ast.PatLiterals:
			pk := subjT.PrimitiveKind()
			for _, lit := range p.Literals {
				if !litMatchesPrimitive(lit.Kind, pk) {
					ec.err(lit.Pos, "E_BAD_PATTERN", "type", diag.CatCodeFix, ec.symName(), "", "pattern literal %s does not match subject type %s", types.FormatLiteral(lit), subjT.String())
					continue
				}
				key := types.FormatLiteral(lit)
				if subjT.Kind == types.KNamed && subjT.IsUnion && !validUnion[key] {
					ec.err(lit.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(),
						fmt.Sprintf("Valid values for %s are %s", subjT.Name, subjT.DescribeRule()),
						"impossible match arm %s for union %s", key, subjT.Name)
					continue
				}
				if seenLit[key] {
					ec.err(lit.Pos, "E_DEAD_CASE", "dead-case", diag.CatCodeFix, ec.symName(), "", "duplicate or already-excluded match arm %s", key)
					continue
				}
				seenLit[key] = true
				if pk == types.TBool.Kind {
					if lit.Bool {
						seenTrue = true
					} else {
						seenFalse = true
					}
				}
			}
		}
	}

	if hasWildcard {
		return
	}
	switch {
	case subjT.Kind == types.KNamed && subjT.IsUnion:
		var missing []string
		for _, l := range subjT.Literals {
			k := types.FormatLiteral(l)
			if !seenLit[k] {
				missing = append(missing, k)
			}
		}
		if len(missing) > 0 {
			ec.err(m.Pos, "E_NON_EXHAUSTIVE", "exhaustiveness", diag.CatCodeFix, ec.symName(),
				"Add match arm(s) for "+strings.Join(missing, ", "),
				"non-exhaustive match on %s: missing %s", subjT.Name, strings.Join(missing, ", "))
		}
	case subjT.Kind == types.KOption:
		var missing []string
		if !seenSome {
			missing = append(missing, "Some(_)")
		}
		if !seenNone {
			missing = append(missing, "None")
		}
		if len(missing) > 0 {
			ec.err(m.Pos, "E_NON_EXHAUSTIVE", "exhaustiveness", diag.CatCodeFix, ec.symName(), "",
				"non-exhaustive match on %s: missing %s", subjT.String(), strings.Join(missing, ", "))
		}
	case subjT.Kind == types.KResult:
		var missing []string
		if !seenOk {
			missing = append(missing, "Ok(_)")
		}
		if !seenErr {
			missing = append(missing, "Err(_)")
		}
		if len(missing) > 0 {
			ec.err(m.Pos, "E_NON_EXHAUSTIVE", "exhaustiveness", diag.CatCodeFix, ec.symName(), "",
				"non-exhaustive match on %s: missing %s", subjT.String(), strings.Join(missing, ", "))
		}
	case subjT.Kind == types.KBool:
		var missing []string
		if !seenTrue {
			missing = append(missing, "true")
		}
		if !seenFalse {
			missing = append(missing, "false")
		}
		if len(missing) > 0 {
			ec.err(m.Pos, "E_NON_EXHAUSTIVE", "exhaustiveness", diag.CatCodeFix, ec.symName(), "",
				"non-exhaustive match on bool: missing %s", strings.Join(missing, ", "))
		}
	default:
		ec.err(m.Pos, "E_NON_EXHAUSTIVE", "exhaustiveness", diag.CatCodeFix, ec.symName(),
			"Add a fallback wildcard arm `_ => ...`",
			"non-exhaustive match on open type %s", subjT.String())
	}
}

// --- Narrowing ---

func (ec *envChecker) applyCondNarrowing(cond ast.Expr, thenSc, elseSc *scope) {
	if ue, ok := cond.(*ast.UnaryExpr); ok && ue.Op == "!" {
		ec.applyCondNarrowing(ue.X, elseSc, thenSc)
		return
	}
	be, ok := cond.(*ast.BinaryExpr)
	if !ok {
		return
	}
	mutY := ExprMutatedSyms(ec.cp, be.Y)
	if be.Op == "&&" {
		ec.applyCondNarrowing(be.X, thenSc, elseSc.clone())
		stripNarrowingForSyms(thenSc, mutY)
		ec.applyCondNarrowing(be.Y, thenSc, elseSc.clone())
		return
	}
	if be.Op == "||" {
		ec.applyCondNarrowing(be.X, thenSc.clone(), elseSc)
		stripNarrowingForSyms(elseSc, mutY)
		ec.applyCondNarrowing(be.Y, thenSc.clone(), elseSc)
		return
	}
	if be.Op != "==" && be.Op != "!=" {
		return
	}
	if name, ok := matchIdentNone(be.X, be.Y); ok {
		if s, exists := thenSc.vars[name]; exists && mutY[s.id] {
			return
		}
		if s, exists := thenSc.vars[name]; exists {
			es := elseSc.vars[name]
			if be.Op == "!=" {
				s.narrowedNonNone, s.narrowedNone = true, false
				es.narrowedNonNone, es.narrowedNone = false, true
			} else {
				s.narrowedNonNone, s.narrowedNone = false, true
				es.narrowedNonNone, es.narrowedNone = true, false
			}
			thenSc.vars[name] = s
			elseSc.vars[name] = es
		}
		return
	}
	if name, litKey, cv, ok := matchIdentLit(be.X, be.Y); ok {
		if s, exists := thenSc.vars[name]; exists {
			if mutY[s.id] {
				return
			}
			es := elseSc.vars[name]
			if be.Op == "==" {
				s.constVal = cv
				addExcl(&es, litKey)
			} else {
				addExcl(&s, litKey)
				es.constVal = cv
			}
			thenSc.vars[name] = s
			elseSc.vars[name] = es
		}
	}
}

func matchIdentNone(a, b ast.Expr) (string, bool) {
	if id, ok := a.(*ast.IdentExpr); ok && isNoneExpr(b) {
		return id.Name, true
	}
	if id, ok := b.(*ast.IdentExpr); ok && isNoneExpr(a) {
		return id.Name, true
	}
	return "", false
}

func matchIdentLit(a, b ast.Expr) (string, string, *ConstVal, bool) {
	if id, ok := a.(*ast.IdentExpr); ok {
		if le, ok := b.(*ast.LitExpr); ok && (le.Lit.Kind == ast.LitString || le.Lit.Kind == ast.LitInt) {
			return id.Name, types.FormatLiteral(le.Lit), litToConst(le.Lit), true
		}
	}
	if id, ok := b.(*ast.IdentExpr); ok {
		if le, ok := a.(*ast.LitExpr); ok && (le.Lit.Kind == ast.LitString || le.Lit.Kind == ast.LitInt) {
			return id.Name, types.FormatLiteral(le.Lit), litToConst(le.Lit), true
		}
	}
	return "", "", nil, false
}

func addExcl(s *sym, key string) {
	if s.excludes == nil {
		s.excludes = make(map[string]bool)
	}
	s.excludes[key] = true
}

func stripNarrowingForSyms(sc *scope, syms map[int]bool) {
	if len(syms) == 0 {
		return
	}
	for name, s := range sc.vars {
		if !syms[s.id] {
			continue
		}
		s.narrowedNonNone = false
		s.narrowedNone = false
		s.constVal = nil
		s.nonEmpty = false
		s.excludes = nil
		sc.vars[name] = s
	}
}
