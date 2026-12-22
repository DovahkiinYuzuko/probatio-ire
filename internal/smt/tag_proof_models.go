package smt

import (
	"context"
	"fmt"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

// PredicateVacuity reports whether a tag's `proves` predicate is contingent,
// always true (vacuous), or unsatisfiable under its parameter and schema domains.
type PredicateVacuity struct {
	Status string // "CONTINGENT", "VACUOUS_TRUE", "UNSAT", "UNINHABITED_DOMAIN", "UNVERIFIED"
	Detail string
}

// CheckPredicateVacuity queries the external SMT solver to classify a tag's `proves` expression.
func CheckPredicateVacuity(ctx context.Context, cp *checker.CheckedProgram, tagName, solverBin string) PredicateVacuity {
	if cp == nil || solverBin == "" {
		return PredicateVacuity{Status: "UNVERIFIED", Detail: "solver not configured"}
	}
	td := cp.TagDecls[tagName]
	if td == nil || td.Proves == nil {
		return PredicateVacuity{Status: "UNVERIFIED", Detail: "tag has no proves predicate"}
	}
	pnames := cp.TagParamNames[tagName]
	ptypes := cp.TagParamTypes[tagName]
	paramSubst := make(map[string]string, len(pnames))
	useStr := false
	for _, pt := range ptypes {
		if typeHasStringConstraints(pt) {
			useStr = true
		}
	}
	dummyFI := &checker.FuncInfo{Decl: &ast.FuncDecl{Name: "_audit_" + tagName}, Params: ptypes}
	if flowNeedsNativeStrings(cp, dummyFI, td) {
		useStr = true
	}
	fe := &flowEncoder{
		cp:               cp,
		fi:               dummyFI,
		td:               td,
		paramSubst:       paramSubst,
		useNativeStrings: useStr,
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
	for _, ref := range cp.TagProvesReads[tagName] {
		fe.ensureSchema(st, ref)
		if fe.reason != "" {
			return PredicateVacuity{Status: "UNVERIFIED", Detail: fe.reason}
		}
	}
	for i, pn := range pnames {
		var pt *types.Type
		if i < len(ptypes) {
			pt = ptypes[i]
		}
		if pt == nil && i < len(td.Params) && td.Params[i].Type != nil {
			pt = resolveAuditTypeName(cp, td.Params[i].Type.Name)
		}
		paramSubst[pn] = pn
		sortName, isStr, ok := fe.sortOf(pt)
		if !ok {
			continue
		}
		nm := "param_" + sanitizeIdent(pn)
		fe.decls = append(fe.decls, fmt.Sprintf("(declare-const %s %s)", nm, sortName))
		if c := fe.constraintOf(nm, pt); c != "true" {
			fe.assertUnderCurAct(c)
		}
		if fe.useNativeStrings && isStr && typeProvesBoundedBelowMaxSMT(pt) {
			fe.markBoundedStr(nm, true)
		}
		fe.paramSyms[pn] = nm
		fe.paramSort[pn] = sortName
		fe.paramTypeMap[pn] = pt
	}
	pred := fe.encodeProves(td.Proves, st)
	if fe.reason != "" {
		return PredicateVacuity{Status: "UNVERIFIED", Detail: fe.reason}
	}
	logic := ""
	if fe.useNativeStrings {
		if fe.usesBV {
			logic = "ALL"
		} else {
			logic = "QF_SLIA"
		}
	}
	detail := strings.Join(fe.unsupportedNotes, "; ")
	kind, specFlags, _, incremental := solverSpec(solverBin)
	var runCheck func(id, formula string) string
	if incremental {
		baseUnit := &FuncUnit{
			Name:        "audit::" + tagName,
			Supported:   true,
			Decls:       fe.decls,
			Assumptions: fe.assumptions,
			Logic:       logic,
		}
		header := renderUnitHeader(baseUnit, kind)
		pool := poolFromContext(ctx, solverBin)
		var sess *incrementalSession
		defer func() {
			if sess != nil {
				if pool != nil {
					pool.Release(sess, false)
				} else {
					sess.closeGraceful()
				}
			}
		}()
		runCheck = func(id, formula string) string {
			if ctx.Err() != nil {
				return "UNVERIFIED"
			}
			if sess == nil {
				var err error
				if pool != nil {
					sess, err = pool.Acquire(ctx, header)
				} else {
					sess, err = startIncrementalSession(solverBin, specFlags, header)
				}
				if err != nil {
					return "UNVERIFIED"
				}
			}
			qctx, cancel := context.WithTimeout(ctx, defaultVCTimeout)
			r := sess.queryVC(qctx, VC{ID: id, Kind: "tag_vacuity", Formula: formula}, nil)
			cancel()
			stderrStr := strings.TrimSpace(sess.stderr.String())
			hadErr := r.err != nil || isSMTErrorSexp(r.atom) || isSMTErrorSexp(r.val) || containsSMTError(r.val) || containsSMTError(stderrStr)
			if r.broken || hadErr {
				if pool != nil {
					pool.Release(sess, true)
				} else {
					sess.killAndWait()
				}
				sess = nil
			}
			switch {
			case r.atom == "unsat" && !hadErr && !r.broken:
				return "PROVED"
			case r.atom == "sat" && !hadErr && !r.broken:
				return "COUNTEREXAMPLE"
			default:
				return "UNVERIFIED"
			}
		}
	} else {
		runCheck = func(id, formula string) string {
			u := &FuncUnit{
				Name:        "audit::" + tagName,
				Supported:   true,
				Decls:       fe.decls,
				Assumptions: fe.assumptions,
				VCs:         []VC{{ID: id, Kind: "tag_vacuity", Formula: formula}},
				Logic:       logic,
			}
			return CheckUnit(ctx, solverBin, u).Status
		}
	}
	// Check domain satisfiability first so uninhabited field/param types are not misreported as tautologies.
	if runCheck(tagName+"_domain_sat", "false") == "PROVED" {
		if len(fe.unsupportedNotes) == 0 {
			return PredicateVacuity{Status: "UNINHABITED_DOMAIN", Detail: "referenced parameter or schema field types admit no valid assignment"}
		}
		return PredicateVacuity{Status: "UNINHABITED_DOMAIN", Detail: detail}
	}
	// If assumptions => pred is valid (negation unsat), the predicate holds unconditionally.
	taut := runCheck(tagName+"_taut", pred)
	if taut == "PROVED" {
		return PredicateVacuity{Status: "VACUOUS_TRUE", Detail: detail}
	}
	// If assumptions => !pred is valid (pred unsat), no execution state can satisfy the predicate.
	unsat := runCheck(tagName+"_unsat", smtNot(pred))
	if unsat == "PROVED" {
		return PredicateVacuity{Status: "UNSAT", Detail: detail}
	}
	if taut == "COUNTEREXAMPLE" && unsat == "COUNTEREXAMPLE" && len(fe.unsupportedNotes) == 0 {
		return PredicateVacuity{Status: "CONTINGENT"}
	}
	return PredicateVacuity{Status: "UNVERIFIED", Detail: detail}
}

func resolveAuditTypeName(cp *checker.CheckedProgram, name string) *types.Type {
	switch name {
	case "int":
		return types.TInt
	case "float":
		return types.TFloat
	case "bool":
		return types.TBool
	case "string":
		return types.TString
	}
	if cp != nil {
		return cp.Types[name]
	}
	return nil
}

// SampleTypeModels queries solverBin to check whether a refined primitive type is
// inhabited and, when satisfiable, returns up to maxModels distinct formatted witnesses.
// Status is one of "SAT", "UNSAT", or "UNVERIFIED".
func SampleTypeModels(ctx context.Context, solverBin string, t *types.Type, maxModels int) (status string, models []string, detail string) {
	if solverBin == "" || t == nil {
		return "UNVERIFIED", nil, "solver or type unavailable"
	}
	prim := t.PrimitiveKind()
	var sortName, logic, constraint string
	var unsup []string
	switch prim {
	case types.KInt:
		sortName = "(_ BitVec 64)"
		logic = "QF_BV"
		c, ok := typeConstraintExpr("v", t)
		if !ok {
			return "UNVERIFIED", nil, "unsupported integer type constraint"
		}
		constraint = c
	case types.KBool:
		sortName = "Bool"
		logic = "QF_BV"
		c, ok := typeConstraintExpr("v", t)
		if !ok {
			return "UNVERIFIED", nil, "unsupported boolean type constraint"
		}
		constraint = c
	case types.KString:
		sortName = "String"
		logic = "QF_SLIA"
		if t.Kind == types.KNamed && t.IsUnion {
			if len(t.Literals) == 0 {
				return "UNSAT", nil, "empty string union"
			}
			var parts []string
			for _, l := range t.Literals {
				lit, ok := smtStringLiteral(l.Str)
				if !ok {
					return "UNVERIFIED", nil, "string union literal outside SMT-LIB2 range"
				}
				parts = append(parts, fmt.Sprintf("(= v %s)", lit))
			}
			if len(parts) == 1 {
				constraint = parts[0]
			} else {
				constraint = "(or " + strings.Join(parts, " ") + ")"
			}
		} else if t.Kind == types.KNamed && len(t.Constraints) > 0 {
			constraint, unsup = encodeStringConstraints("v", t.Constraints, false)
		} else {
			constraint = "true"
		}
	default:
		return "UNVERIFIED", nil, fmt.Sprintf("unsupported base type %s", t.String())
	}

	_, specFlags, _, incremental := solverSpec(solverBin)
	if incremental {
		var hb strings.Builder
		hb.WriteString("(set-option :produce-models true)\n")
		if logic == "QF_SLIA" {
			hb.WriteString("(set-logic QF_SLIA)\n")
		} else {
			hb.WriteString(prelude)
		}
		fmt.Fprintf(&hb, "(declare-const v %s)\n", sortName)
		if constraint != "" && constraint != "true" {
			fmt.Fprintf(&hb, "(assert %s)\n", constraint)
		}
		header := hb.String()
		pool := poolFromContext(ctx, solverBin)
		var sess *incrementalSession
		var err error
		if pool != nil {
			sess, err = pool.Acquire(ctx, header)
		} else {
			sess, err = startIncrementalSession(solverBin, specFlags, header)
		}
		if err != nil {
			return "UNVERIFIED", nil, err.Error()
		}
		sessBroken := false
		defer func() {
			if sess == nil {
				return
			}
			if pool != nil {
				pool.Release(sess, sessBroken)
			} else if sessBroken {
				sess.killAndWait()
			} else {
				sess.closeGraceful()
			}
		}()

		wantFirstVal := ""
		if maxModels > 0 && len(unsup) == 0 {
			wantFirstVal = "v"
		}
		qctx, cancel := context.WithTimeout(ctx, defaultVCTimeout)
		first := sess.queryModelStep(qctx, "", wantFirstVal)
		cancel()
		stderrStr := strings.TrimSpace(sess.stderr.String())
		firstHadErr := first.err != nil || isSMTErrorSexp(first.atom) || isSMTErrorSexp(first.val) || containsSMTError(first.val) || containsSMTError(stderrStr)
		if first.broken || firstHadErr {
			sessBroken = true
		}
		if !first.broken && !firstHadErr && first.atom == "unsat" {
			return "UNSAT", nil, ""
		}
		if len(unsup) > 0 {
			return "UNVERIFIED", nil, strings.Join(unsup, "; ")
		}
		if first.broken || firstHadErr || first.atom != "sat" {
			var parts []string
			if first.atom != "" && first.atom != "sat" {
				parts = append(parts, first.atom)
			}
			if first.err != nil {
				parts = append(parts, first.err.Error())
			}
			if stderrStr != "" {
				parts = append(parts, stderrStr)
			}
			return "UNVERIFIED", nil, strings.TrimSpace(strings.Join(parts, " "))
		}
		if maxModels <= 0 {
			return "SAT", nil, ""
		}

		seenFmt := make(map[string]bool)
		maxAttempts := maxModels * 4
		if maxAttempts < 8 {
			maxAttempts = 8
		}
		var lastRaw string
		if raw, ok := extractSMTSingleValue(first.val); ok {
			lastRaw = raw
			if formatted, ok := formatRawSMTValue(raw, sortName); ok && !seenFmt[formatted] {
				seenFmt[formatted] = true
				models = append(models, formatted)
			}
		} else {
			return "SAT", models, ""
		}
		for attempts := 1; len(models) < maxModels && attempts < maxAttempts; attempts++ {
			if ctx.Err() != nil {
				break
			}
			blockAssert := fmt.Sprintf("(assert (not (= v %s)))\n", lastRaw)
			stepCtx, stepCancel := context.WithTimeout(ctx, defaultVCTimeout)
			r := sess.queryModelStep(stepCtx, blockAssert, "v")
			stepCancel()
			stepErr := strings.TrimSpace(sess.stderr.String())
			hadErr := r.err != nil || isSMTErrorSexp(r.atom) || isSMTErrorSexp(r.val) || containsSMTError(r.val) || containsSMTError(stepErr)
			if r.broken || hadErr {
				sessBroken = true
				break
			}
			if r.atom != "sat" {
				break
			}
			raw, ok := extractSMTSingleValue(r.val)
			if !ok {
				break
			}
			lastRaw = raw
			if formatted, ok := formatRawSMTValue(raw, sortName); ok && !seenFmt[formatted] {
				seenFmt[formatted] = true
				models = append(models, formatted)
			}
		}
		return "SAT", models, ""
	}

	args := solverArgs(solverBin)
	buildQuery := func(blocked []string, getVal bool) string {
		var b strings.Builder
		if getVal {
			b.WriteString("(set-option :produce-models true)\n")
		}
		if logic == "QF_SLIA" {
			b.WriteString("(set-logic QF_SLIA)\n")
		} else {
			b.WriteString(prelude)
		}
		fmt.Fprintf(&b, "(declare-const v %s)\n", sortName)
		if constraint != "" && constraint != "true" {
			fmt.Fprintf(&b, "(assert %s)\n", constraint)
		}
		for _, raw := range blocked {
			fmt.Fprintf(&b, "(assert (not (= v %s)))\n", raw)
		}
		b.WriteString("(check-sat)\n")
		if getVal {
			b.WriteString("(get-value (v))\n")
		}
		return b.String()
	}

	outStr, errStr, err := runOneShotQuery(ctx, solverBin, args, buildQuery(nil, false))
	sexps := parseAllSexps(outStr)
	hasErr := containsSMTError(outStr) || containsSMTError(errStr)
	if err == nil && !hasErr && len(sexps) == 1 && sexps[0] == "unsat" {
		return "UNSAT", nil, ""
	}
	if len(unsup) > 0 {
		return "UNVERIFIED", nil, strings.Join(unsup, "; ")
	}
	if err != nil || hasErr || len(sexps) == 0 || sexps[0] != "sat" {
		return "UNVERIFIED", nil, strings.TrimSpace(outStr + " " + errStr)
	}
	if maxModels <= 0 {
		return "SAT", nil, ""
	}
	var blocked []string
	seenFmt := make(map[string]bool)
	maxAttempts := maxModels * 4
	if maxAttempts < 8 {
		maxAttempts = 8
	}
	for attempts := 0; len(models) < maxModels && attempts < maxAttempts; attempts++ {
		vOut, vErr, runErr := runOneShotQuery(ctx, solverBin, args, buildQuery(blocked, true))
		if runErr != nil || containsSMTError(vOut) || containsSMTError(vErr) {
			break
		}
		vSexps := parseAllSexps(vOut)
		if len(vSexps) < 2 || vSexps[0] != "sat" {
			break
		}
		raw, ok := extractSMTSingleValue(vSexps[1])
		if !ok {
			break
		}
		blocked = append(blocked, raw)
		formatted, ok := formatRawSMTValue(raw, sortName)
		if ok && !seenFmt[formatted] {
			seenFmt[formatted] = true
			models = append(models, formatted)
		}
	}
	return "SAT", models, ""
}

func extractSMTSingleValue(getValSexp string) (string, bool) {
	s := strings.TrimSpace(getValSexp)
	if !strings.HasPrefix(s, "(") || !strings.HasSuffix(s, ")") {
		return "", false
	}
	inner := strings.TrimSpace(s[1 : len(s)-1])
	if !strings.HasPrefix(inner, "(") || !strings.HasSuffix(inner, ")") {
		return "", false
	}
	pair := strings.TrimSpace(inner[1 : len(inner)-1])
	parts := parseAllSexps(pair)
	if len(parts) < 2 {
		return "", false
	}
	return strings.TrimSpace(parts[1]), true
}

func formatRawSMTValue(raw, sortName string) (string, bool) {
	raw = strings.TrimSpace(raw)
	switch sortName {
	case "Bool":
		if raw == "true" || raw == "false" {
			return raw, true
		}
	case "(_ BitVec 64)":
		if strings.HasPrefix(raw, "#x") {
			u, err := strconv.ParseUint(raw[2:], 16, 64)
			if err == nil {
				return strconv.FormatInt(int64(u), 10), true
			}
		}
		if strings.HasPrefix(raw, "#b") {
			u, err := strconv.ParseUint(raw[2:], 2, 64)
			if err == nil {
				return strconv.FormatInt(int64(u), 10), true
			}
		}
		if strings.HasPrefix(raw, "(_ bv") && strings.HasSuffix(raw, ")") {
			fields := strings.Fields(raw[5 : len(raw)-1])
			if len(fields) == 2 {
				u, err := strconv.ParseUint(fields[0], 10, 64)
				if err == nil {
					return strconv.FormatInt(int64(u), 10), true
				}
			}
		}
	case "String":
		if dec, ok := decodeSMTStringLiteral(raw); ok {
			return strconv.Quote(dec), true
		}
	}
	return "", false
}

func decodeSMTStringLiteral(raw string) (string, bool) {
	if len(raw) < 2 || raw[0] != '"' || raw[len(raw)-1] != '"' {
		return "", false
	}
	s := raw[1 : len(raw)-1]
	var b strings.Builder
	for i := 0; i < len(s); {
		if s[i] == '"' {
			if i+1 < len(s) && s[i+1] == '"' {
				b.WriteByte('"')
				i += 2
				continue
			}
			return "", false
		}
		if s[i] == '\\' && i+1 < len(s) && s[i+1] == 'u' {
			if i+2 < len(s) && s[i+2] == '{' {
				end := strings.IndexByte(s[i+3:], '}')
				if end > 0 {
					cpVal, err := strconv.ParseUint(s[i+3:i+3+end], 16, 32)
					if err == nil {
						if isSurrogateRune(rune(cpVal)) {
							return "", false
						}
						if cpVal <= unicode.MaxRune {
							b.WriteRune(rune(cpVal))
							i += 3 + end + 1
							continue
						}
					}
				}
			} else if i+6 <= len(s) {
				cpVal, err := strconv.ParseUint(s[i+2:i+6], 16, 32)
				if err == nil {
					if isSurrogateRune(rune(cpVal)) {
						return "", false
					}
					b.WriteRune(rune(cpVal))
					i += 6
					continue
				}
			}
		}
		r, sz := utf8.DecodeRuneInString(s[i:])
		b.WriteRune(r)
		i += sz
	}
	return b.String(), true
}
