package codegen

import (
	"fmt"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"strconv"
	"strings"
)

func coreTempName(dest string) string {
	if strings.HasPrefix(dest, "$t") {
		return "_wt_c_" + dest[2:]
	}
	if strings.HasPrefix(dest, "_t") {
		return "_wt_c_" + dest[2:]
	}
	return "_wt_c_" + strings.TrimPrefix(dest, "$")
}

func isNoneAtom(at checker.CoreAtom) bool {
	return at.Kind == checker.CoreAtomGlobal && at.Name == "None"
}

func (em *emitter) atomEffectiveType(at checker.CoreAtom) *types.Type {
	if at.NarrowedType != nil {
		return at.NarrowedType
	}
	return at.Type
}

func (em *emitter) applyCoercion(raw string, c checker.Coercion, srcType *types.Type, alreadyNarrowed bool) string {
	switch c.Kind {
	case checker.CoerceBoxNamed:
		inner := raw
		if srcType != nil && srcType.Kind == types.KNamed {
			inner = "(" + raw + ").Value()"
		}
		if c.Target.Base == types.KFloat {
			inner = fmt.Sprintf("float64(%s)", inner)
		}
		return fmt.Sprintf("sealed.Must_%s(%s)", c.Target.Name, inner)
	case checker.CoerceUnboxNamed:
		return fmt.Sprintf("(%s).Value()", raw)
	case checker.CoerceWrapSome:
		return fmt.Sprintf("rt.Some[%s](%s)", em.goType(c.Target.Elem), raw)
	case checker.CoerceBoxAndSome:
		inner := raw
		if srcType != nil && srcType.Kind == types.KNamed {
			inner = "(" + raw + ").Value()"
		}
		if c.Target.Elem.Base == types.KFloat {
			inner = fmt.Sprintf("float64(%s)", inner)
		}
		boxed := fmt.Sprintf("sealed.Must_%s(%s)", c.Target.Elem.Name, inner)
		return fmt.Sprintf("rt.Some[%s](%s)", em.goType(c.Target.Elem), boxed)
	case checker.CoerceUnwrapNarrowed:
		if alreadyNarrowed {
			return raw
		}
		return fmt.Sprintf("(%s).Unwrap()", raw)
	case checker.CoerceIntToFloat:
		return fmt.Sprintf("float64(%s)", raw)
	case checker.CoerceEmptyList:
		return fmt.Sprintf("rt.NewList[%s]()", em.goType(c.Target.Elem))
	case checker.CoerceEmptyMap:
		return fmt.Sprintf("rt.NewMap[%s](nil)", em.goType(c.Target.Elem))
	}
	return raw
}

func (em *emitter) emitCoreAtom(at checker.CoreAtom) string {
	var raw string
	switch at.Kind {
	case checker.CoreAtomUnit:
		raw = "rt.Unit{}"
	case checker.CoreAtomLit:
		raw = goLiteral(at.Lit)
	case checker.CoreAtomConst:
		raw = "wc_" + at.Name
	case checker.CoreAtomSym:
		raw = localSymName(at.Name, at.SymID)
		if at.NarrowedType != nil {
			raw += ".Unwrap()"
		}
	case checker.CoreAtomTemp:
		raw = coreTempName(at.Name)
	case checker.CoreAtomGlobal:
		switch at.Name {
		case "None":
			elemGo := "any"
			if at.Type != nil && at.Type.Elem != nil {
				elemGo = em.goType(at.Type.Elem)
			}
			raw = fmt.Sprintf("rt.None[%s]()", elemGo)
		case "Unit":
			raw = "rt.Unit{}"
		default:
			raw = "wc_" + at.Name
		}
	default:
		raw = "rt.Unit{}"
	}
	return em.applyCoercion(raw, at.Coercion, em.atomEffectiveType(at), at.NarrowedType != nil)
}

func (em *emitter) bindCoreDest(st *checker.CoreStmt, raw string) {
	val := em.applyCoercion(raw, st.Coercion, st.Type, false)
	if st.Dest == "" {
		em.linef("_ = %s", val)
		return
	}
	dn := coreTempName(st.Dest)
	em.linef("%s := %s", dn, val)
	em.linef("_ = %s", dn)
}

func (em *emitter) emitCoreStmts(stmts []checker.CoreStmt) {
	var prev *checker.CoreStmt
	for i := range stmts {
		em.emitPos(stmts[i].Pos)
		em.emitCoreStmt(&stmts[i], prev)
		prev = &stmts[i]
	}
}

func (em *emitter) emitCoreStmt(st *checker.CoreStmt, prev *checker.CoreStmt) {
	switch st.Op {
	case checker.CoreOpBlock:
		em.line("{")
		em.indent++
		em.emitCoreStmts(st.Body)
		em.indent--
		em.line("}")

	case checker.CoreOpBind:
		if len(st.RHSPrep) > 0 {
			em.emitCoreStmts(st.RHSPrep)
		}
		val := em.emitCoreAtom(st.Args[0])
		if st.Dest == "_" {
			em.linef("_ = %s", val)
			return
		}
		vn := localSymName(st.Dest, st.DestSym)
		vt := st.TargetType
		if vt == nil {
			vt = st.Type
		}
		em.linef("var %s %s = %s", vn, em.goType(vt), val)
		em.linef("_ = %s", vn)

	case checker.CoreOpAssign:
		if len(st.RHSPrep) > 0 {
			em.emitCoreStmts(st.RHSPrep)
		}
		val := em.emitCoreAtom(st.Args[0])
		var skip map[deferredKey]bool
		if st.Args[0].Kind == checker.CoreAtomTemp {
			var srcCall *checker.CoreStmt
			if len(st.RHSPrep) > 0 {
				last := &st.RHSPrep[len(st.RHSPrep)-1]
				if last.Op == checker.CoreOpCall && last.Dest == st.Args[0].Name {
					srcCall = last
				}
			} else if prev != nil && prev.Op == checker.CoreOpCall && prev.Dest == st.Args[0].Name {
				srcCall = prev
			}
			if srcCall != nil && len(srcCall.DeferredTarget) > 0 {
				skip = make(map[deferredKey]bool, len(srcCall.DeferredTarget))
				for _, slot := range srcCall.DeferredTarget {
					skip[deferredKey{symID: slot.SymID, base: slot.Base}] = true
				}
			}
		}
		em.emitClearDeferredSlots(em.curFnDeferredBySym[st.DestSym], skip)
		em.linef("%s = %s", localSymName(st.Dest, st.DestSym), val)

	case checker.CoreOpReturn:
		if len(st.Args) == 0 {
			em.emitReturnValue("rt.Unit{}")
			return
		}
		em.emitReturnValue(em.emitCoreAtom(st.Args[0]))

	case checker.CoreOpEmit:
		wrefExprs, consumedToClear := em.emitWitnessRefArgs()
		wrefSuffix := ""
		if len(wrefExprs) > 0 {
			wrefSuffix = ", " + strings.Join(wrefExprs, ", ")
		}
		switch st.EmitKind {
		case ast.EmitSet:
			val := em.emitCoreAtom(st.Args[0])
			idx := em.schemaFieldIdx[st.Schema+"."+st.Key]
			em.linef("wcap.Set_%s_f%d(%s, %q%s)", st.Schema, idx, val, st.Origin, wrefSuffix)
		case ast.EmitSetDynamic:
			key := em.emitCoreAtom(st.Args[0])
			val := em.emitCoreAtom(st.Args[1])
			em.linef("wcap.SetDynamic_%s(%s, %s, %q%s)", st.Schema, key, val, st.Origin, wrefSuffix)
		case ast.EmitDeleteDynamic:
			key := em.emitCoreAtom(st.Args[0])
			em.linef("wcap.DeleteDynamic_%s(%s, %q%s)", st.Schema, key, st.Origin, wrefSuffix)
		}
		for _, base := range consumedToClear {
			em.linef("_wid_%s = \"\"", base)
		}
		if st.WriteInvalidation != nil {
			em.emitWriteInvalidation(st.WriteInvalidation)
		} else {
			em.emitTagInvalidations(st.InvalidatedTags)
		}

	case checker.CoreOpIf:
		closeExtra := 0
		for i := range st.Branches {
			br := &st.Branches[i]
			if i > 0 {
				em.line("} else {")
				em.indent++
				closeExtra++
			}
			if len(br.Prep) > 0 {
				em.emitCoreStmts(br.Prep)
			}
			em.linef("if %s {", em.emitCoreAtom(br.Cond))
			em.indent++
			em.emitCoreStmts(br.Body)
			em.indent--
		}
		if len(st.Else) > 0 {
			em.line("} else {")
			em.indent++
			em.emitCoreStmts(st.Else)
			em.indent--
		}
		em.line("}")
		for closeExtra > 0 {
			em.indent--
			em.line("}")
			closeExtra--
		}

	case checker.CoreOpForIn:
		iter := em.emitCoreAtom(st.Args[0])
		label := ""
		if coreStmtsHaveBreakInMatch(st.Body, false) {
			em.loopSeq++
			label = fmt.Sprintf("_wloop_%d", em.loopSeq)
			em.linef("%s:", label)
		}
		em.loopLabels = append(em.loopLabels, label)
		savedMatch := em.matchDepth
		em.matchDepth = 0
		vn := localSymName(st.IterVar, st.IterSym)
		if st.IterVar == "_" {
			em.linef("for range (%s).Items {", iter)
		} else {
			em.linef("for _, %s := range (%s).Items {", vn, iter)
		}
		em.indent++
		if st.IterVar != "_" {
			em.linef("_ = %s", vn)
		}
		em.emitCoreStmts(st.Body)
		em.indent--
		em.line("}")
		em.matchDepth = savedMatch
		em.loopLabels = em.loopLabels[:len(em.loopLabels)-1]

	case checker.CoreOpWhile:
		label := ""
		if coreStmtsHaveBreakInMatch(st.Body, false) || coreStmtsHaveBreakInMatch(st.LoopPrep, false) {
			em.loopSeq++
			label = fmt.Sprintf("_wloop_%d", em.loopSeq)
			em.linef("%s:", label)
		}
		em.loopLabels = append(em.loopLabels, label)
		savedMatch := em.matchDepth
		em.matchDepth = 0
		em.line("for {")
		em.indent++
		if len(st.LoopPrep) > 0 {
			em.emitCoreStmts(st.LoopPrep)
		}
		em.linef("if !(%s) { break }", em.emitCoreAtom(st.Args[0]))
		em.emitCoreStmts(st.Body)
		em.indent--
		em.line("}")
		em.matchDepth = savedMatch
		em.loopLabels = em.loopLabels[:len(em.loopLabels)-1]

	case checker.CoreOpBranch:
		if st.Text == "break" && em.matchDepth > 0 && len(em.loopLabels) > 0 {
			if lbl := em.loopLabels[len(em.loopLabels)-1]; lbl != "" {
				em.linef("break %s", lbl)
				return
			}
		}
		em.line(st.Text)

	case checker.CoreOpExpr:
		if len(st.Args) > 0 {
			em.linef("_ = %s", em.emitCoreAtom(st.Args[0]))
		}

	case checker.CoreOpMatch:
		subj := em.emitCoreAtom(st.Args[0])
		subjT := em.atomEffectiveType(st.Args[0])
		ms := em.nextTmp("ms")
		em.linef("%s := %s", ms, subj)
		if st.ValueMode {
			mr := em.nextTmp("mr")
			em.linef("var %s %s", mr, em.goType(st.Type))
			em.emitCoreMatchSwitch(ms, subjT, st, mr)
			em.bindCoreDest(st, mr)
		} else {
			em.emitCoreMatchSwitch(ms, subjT, st, "")
		}

	case checker.CoreOpUnary:
		x := st.Args[0]
		inner := em.emitCoreAtom(x)
		xt := em.atomEffectiveType(x)
		var raw string
		if st.Text == "-" && xt != nil {
			if xt.Kind == types.KNamed {
				inner = "(" + inner + ").Value()"
			}
			if xt.PrimitiveKind() == types.KInt {
				if st.ProvedSafe {
					raw = fmt.Sprintf("(-(%s))", inner)
				} else {
					raw = fmt.Sprintf("rt.SafeNeg(%s)", inner)
				}
				em.bindCoreDest(st, raw)
				return
			}
		}
		raw = fmt.Sprintf("(%s(%s))", st.Text, inner)
		em.bindCoreDest(st, raw)

	case checker.CoreOpBinary:
		ax, ay := st.Args[0], st.Args[1]
		if isNoneAtom(ay) {
			lv := em.emitCoreAtom(ax)
			if st.Text == "==" {
				em.bindCoreDest(st, fmt.Sprintf("(!(%s).Some)", lv))
			} else {
				em.bindCoreDest(st, fmt.Sprintf("((%s).Some)", lv))
			}
			return
		}
		if isNoneAtom(ax) {
			rv := em.emitCoreAtom(ay)
			if st.Text == "==" {
				em.bindCoreDest(st, fmt.Sprintf("(!(%s).Some)", rv))
			} else {
				em.bindCoreDest(st, fmt.Sprintf("((%s).Some)", rv))
			}
			return
		}
		lv := em.emitCoreAtom(ax)
		rv := em.emitCoreAtom(ay)
		lt := em.atomEffectiveType(ax)
		rtT := em.atomEffectiveType(ay)
		if lt != nil && lt.Kind == types.KNamed && (st.Text != "==" && st.Text != "!=" || (rtT != nil && rtT.Kind != types.KNamed)) {
			lv = "(" + lv + ").Value()"
		}
		if rtT != nil && rtT.Kind == types.KNamed && (st.Text != "==" && st.Text != "!=" || (lt != nil && lt.Kind != types.KNamed)) {
			rv = "(" + rv + ").Value()"
		}
		if lt != nil && lt.PrimitiveKind() == types.KInt {
			switch st.Text {
			case "+", "-", "*", "/", "%":
				if st.ProvedSafe {
					em.bindCoreDest(st, fmt.Sprintf("(%s %s %s)", lv, st.Text, rv))
					return
				}
				helper := map[string]string{"+": "SafeAdd", "-": "SafeSub", "*": "SafeMul", "/": "SafeDiv", "%": "SafeMod"}[st.Text]
				em.bindCoreDest(st, fmt.Sprintf("rt.%s(%s, %s)", helper, lv, rv))
				return
			}
		}
		em.bindCoreDest(st, fmt.Sprintf("(%s %s %s)", lv, st.Text, rv))

	case checker.CoreOpShortCircuit:
		lv := em.emitCoreAtom(st.Args[0])
		scVar := coreTempName(st.Dest)
		em.linef("var %s bool = %s", scVar, lv)
		if st.Text == "&&" {
			em.linef("if %s {", scVar)
		} else {
			em.linef("if !%s {", scVar)
		}
		em.indent++
		if len(st.RHSPrep) > 0 {
			em.emitCoreStmts(st.RHSPrep)
		}
		rv := em.emitCoreAtom(st.Args[1])
		em.linef("%s = %s", scVar, rv)
		em.indent--
		em.line("}")
		em.linef("_ = %s", scVar)
		if st.Coercion.Kind != checker.CoerceNone {
			coerced := em.applyCoercion(scVar, st.Coercion, st.Type, false)
			em.linef("%s = %s", scVar, coerced)
		}

	case checker.CoreOpTry:
		val := em.emitCoreAtom(st.Args[0])
		tmp := em.nextTmp("try")
		em.linef("%s := %s", tmp, val)
		zeroTags := em.zeroTagSuffix()
		if st.TryKind == types.KResult {
			em.linef("if !%s.IsOk { return rt.Err[%s](%s.Err)%s }", tmp, em.goType(em.curFn.Return.Elem), tmp, zeroTags)
			em.emitTransferDeferredSlots(st.TransferredTags)
		} else {
			em.linef("if !%s.Some { return rt.None[%s]()%s }", tmp, em.goType(em.curFn.Return.Elem), zeroTags)
		}
		em.bindCoreDest(st, tmp+".Val")

	case checker.CoreOpSchemaRead:
		idx := em.schemaFieldIdx[st.Schema+"."+st.Key]
		em.bindCoreDest(st, fmt.Sprintf("wcap.Read_%s_f%d(%q)", st.Schema, idx, st.Origin))

	case checker.CoreOpField:
		recv := em.emitCoreAtom(st.Args[0])
		bt := em.atomEffectiveType(st.Args[0])
		if bt != nil && bt.Kind == types.KNamed && st.Text == "raw" {
			em.bindCoreDest(st, fmt.Sprintf("(%s).Value()", recv))
			return
		}
		em.bindCoreDest(st, fmt.Sprintf("(%s).Get_%s()", recv, st.Text))

	case checker.CoreOpStructLit:
		stInfo := em.cp.Structs[st.Text]
		byName := make(map[string]string, len(st.Args))
		for i, fn := range st.FieldNames {
			byName[fn] = em.emitCoreAtom(st.Args[i])
		}
		args := make([]string, len(stInfo.Fields))
		for i, sf := range stInfo.Fields {
			args[i] = byName[sf.Name]
		}
		em.bindCoreDest(st, fmt.Sprintf("sealed.New_Probatio_%s(%s)", st.Text, strings.Join(args, ", ")))

	case checker.CoreOpWith:
		tmp := em.nextTmp("cp")
		em.linef("%s := %s", tmp, em.emitCoreAtom(st.Args[0]))
		for i, fn := range st.FieldNames {
			em.linef("%s = %s.With_%s(%s)", tmp, tmp, fn, em.emitCoreAtom(st.Args[i+1]))
		}
		em.bindCoreDest(st, tmp)

	case checker.CoreOpListLit:
		if len(st.Args) == 0 {
			em.bindCoreDest(st, fmt.Sprintf("rt.NewList[%s]()", em.goType(st.Type.Elem)))
			return
		}
		args := make([]string, len(st.Args))
		for i, a := range st.Args {
			args[i] = em.emitCoreAtom(a)
		}
		em.bindCoreDest(st, fmt.Sprintf("rt.NewList[%s](%s)", em.goType(st.Type.Elem), strings.Join(args, ", ")))

	case checker.CoreOpMapLit:
		if len(st.Args) == 0 {
			em.bindCoreDest(st, fmt.Sprintf("rt.NewMap[%s](nil)", em.goType(st.Type.Elem)))
			return
		}
		pairs := make([]string, len(st.Args)/2)
		for i := 0; i+1 < len(st.Args); i += 2 {
			pairs[i/2] = fmt.Sprintf("%s: %s", em.emitCoreAtom(st.Args[i]), em.emitCoreAtom(st.Args[i+1]))
		}
		em.bindCoreDest(st, fmt.Sprintf("rt.NewMap[%s](map[string]%s{%s})", em.goType(st.Type.Elem), em.goType(st.Type.Elem), strings.Join(pairs, ", ")))

	case checker.CoreOpInterp:
		if len(st.Args) == 0 {
			em.bindCoreDest(st, `""`)
			return
		}
		parts := make([]string, len(st.Args))
		for i, a := range st.Args {
			if a.Kind == checker.CoreAtomLit && a.Lit.Kind == ast.LitString {
				parts[i] = strconv.Quote(a.Lit.Str)
			} else {
				parts[i] = fmt.Sprintf("rt.ToString(%s)", em.emitCoreAtom(a))
			}
		}
		em.bindCoreDest(st, "("+strings.Join(parts, " + ")+")")

	case checker.CoreOpCall:
		res := em.emitCoreCall(st)
		em.bindCoreDest(st, res)
	}
}

func (em *emitter) emitCoreMatchSwitch(subjVar string, subjT *types.Type, st *checker.CoreStmt, assignRes string) {
	em.matchDepth++
	defer func() { em.matchDepth-- }()
	em.line("switch {")
	for i := range st.Arms {
		arm := &st.Arms[i]
		p := arm.Pattern
		switch p.Kind {
		case ast.PatWildcard:
			em.line("default:")
		case ast.PatSome:
			em.linef("case %s.Some:", subjVar)
		case ast.PatNone:
			em.linef("case !%s.Some:", subjVar)
		case ast.PatOk:
			em.linef("case %s.IsOk:", subjVar)
		case ast.PatErr:
			em.linef("case !%s.IsOk:", subjVar)
		case ast.PatLiterals:
			lhs := subjVar
			if subjT != nil && subjT.Kind == types.KNamed {
				lhs = subjVar + ".Value()"
			}
			var conds []string
			for _, l := range p.Literals {
				conds = append(conds, fmt.Sprintf("%s == %s", lhs, goLiteral(l)))
			}
			em.linef("case %s:", strings.Join(conds, " || "))
		}
		em.indent++
		if arm.BindName != "" && arm.BindName != "_" {
			vn := localSymName(arm.BindName, arm.BindSym)
			switch p.Kind {
			case ast.PatSome, ast.PatOk:
				em.linef("var %s %s = %s.Val; _ = %s", vn, em.goType(arm.BindType), subjVar, vn)
			case ast.PatErr:
				em.linef("var %s string = %s.Err; _ = %s", vn, subjVar, vn)
			}
		}
		if p.Kind == ast.PatOk {
			em.emitTransferDeferredSlots(st.TransferredTags)
		}
		if len(arm.Body) > 0 {
			em.emitCoreStmts(arm.Body)
		}
		if arm.Result != nil {
			ev := em.emitCoreAtom(*arm.Result)
			if assignRes != "" {
				em.linef("%s = %s", assignRes, ev)
			} else {
				em.linef("_ = %s", ev)
			}
		}
		em.indent--
	}
	em.line("}")
}

func (em *emitter) zeroTagSuffix() string {
	if em.curFn == nil || !em.curFn.Decl.IsFlow || len(em.curFn.Produces) == 0 {
		return ""
	}
	var zeros []string
	for _, p := range sortedCopy(em.curFn.Produces) {
		zeros = append(zeros, fmt.Sprintf("sealed.ZeroTag_%s()", tagBaseName(p)))
	}
	return ", " + strings.Join(zeros, ", ")
}

func (em *emitter) emitCoreCall(st *checker.CoreStmt) string {
	switch st.CallKind {
	case checker.CoreCallTypeParse:
		return fmt.Sprintf("sealed.Parse_%s(%s)", st.TargetType.Name, em.emitCoreAtom(st.Args[0]))
	case checker.CoreCallTypeWiden:
		argCode := em.emitCoreAtom(st.Args[0])
		if st.Args[0].Type != nil && st.Args[0].Type.Name != "" && st.TargetType != nil && st.Args[0].Type.Name != st.TargetType.Name {
			return fmt.Sprintf("sealed.Widen_%s_To_%s(%s)", st.Args[0].Type.Name, st.TargetType.Name, argCode)
		}
		return argCode
	case checker.CoreCallSchemaView:
		allow := make([]string, len(st.Allow))
		for i, k := range st.Allow {
			allow[i] = strconv.Quote(k)
		}
		return fmt.Sprintf("wcap.View_%s(%q, %s)", st.Schema, st.Origin, strings.Join(allow, ", "))
	case checker.CoreCallMethod:
		recv := em.emitCoreAtom(st.Args[0])
		margs := make([]string, len(st.Args)-1)
		for i, a := range st.Args[1:] {
			margs[i] = em.emitCoreAtom(a)
		}
		goMethod := strings.ToUpper(st.Text[:1]) + st.Text[1:]
		return fmt.Sprintf("(%s).%s(%s)", recv, goMethod, strings.Join(margs, ", "))
	case checker.CoreCallBuiltin:
		switch st.Text {
		case "Some":
			return fmt.Sprintf("rt.Some[%s](%s)", em.goType(st.Type.Elem), em.emitCoreAtom(st.Args[0]))
		case "Ok":
			return fmt.Sprintf("rt.Ok[%s](%s)", em.goType(st.Type.Elem), em.emitCoreAtom(st.Args[0]))
		case "Err":
			return fmt.Sprintf("rt.Err[%s](%s)", em.goType(st.Type.Elem), em.emitCoreAtom(st.Args[0]))
		case "error":
			return em.emitCoreAtom(st.Args[0])
		case "unit":
			return "rt.Unit{}"
		case "len":
			at := em.atomEffectiveType(st.Args[0])
			arg := em.emitCoreAtom(st.Args[0])
			if at != nil && at.Kind == types.KNamed {
				arg = "(" + arg + ").Value()"
			}
			if at != nil && at.PrimitiveKind() == types.KString {
				return fmt.Sprintf("rt.RuneLen(%s)", arg)
			}
			if at != nil && at.Kind == types.KBytes {
				return fmt.Sprintf("rt.BytesLen(%s)", arg)
			}
			return fmt.Sprintf("(%s).Len()", arg)
		case "toString":
			return fmt.Sprintf("rt.ToString(%s)", em.emitCoreAtom(st.Args[0]))
		case "jsonStr":
			return fmt.Sprintf("rt.JsonStr(%s)", em.emitCoreAtom(st.Args[0]))
		case "jsonInt":
			return fmt.Sprintf("rt.JsonInt(%s)", em.emitCoreAtom(st.Args[0]))
		case "jsonFloat":
			return fmt.Sprintf("rt.JsonFloat(%s)", em.emitCoreAtom(st.Args[0]))
		case "jsonBool":
			return fmt.Sprintf("rt.JsonBool(%s)", em.emitCoreAtom(st.Args[0]))
		case "bytesFromString":
			return fmt.Sprintf("rt.StringToBytes(%s)", em.emitCoreAtom(st.Args[0]))
		case "bytesToString":
			return fmt.Sprintf("rt.BytesToString(%s)", em.emitCoreAtom(st.Args[0]))
		case "bytesEqual":
			return fmt.Sprintf("rt.BytesEqual(%s, %s)", em.emitCoreAtom(st.Args[0]), em.emitCoreAtom(st.Args[1]))
		case "uint64FromInt":
			return fmt.Sprintf("rt.IntToUint64(%s)", em.emitCoreAtom(st.Args[0]))
		case "uint64ToInt":
			return fmt.Sprintf("rt.Uint64ToInt(%s)", em.emitCoreAtom(st.Args[0]))
		case "jsonNull":
			return "rt.JsonNull()"
		case "print":
			return fmt.Sprintf("rt.PrintLine(%s)", em.emitCoreAtom(st.Args[0]))
		case "envArg":
			return fmt.Sprintf("rt.EnvArg(%s)", em.emitCoreAtom(st.Args[0]))
		case "envArgs":
			return "rt.EnvArgs()"
		}
	case checker.CoreCallExtern:
		if ei, ok := em.cp.Externs[st.Text]; ok {
			return em.emitCoreExternCall(ei, st)
		}
	}

	fi := em.cp.Funcs[st.Text]
	reqs, consumedBases := flowInputTags(fi)
	prods := sortedCopy(fi.Produces)
	evalArgs := make([]string, len(st.Args))
	for i, a := range st.Args {
		evalArgs[i] = em.emitCoreAtom(a)
	}
	var args []string
	if fi.Decl.IsFlow {
		args = append(args, fmt.Sprintf("wcap.For_%s()", fi.Decl.Name))
		for _, r := range reqs {
			base := tagBaseName(r)
			isCons := consumedBases[base]
			if argNames := checker.TagArgNames(r); len(argNames) > 0 {
				kexpr := callTagKeyExpr(fi, argNames, evalArgs)
				if isCons {
					kv := em.nextTmp("_wkey")
					mv := em.nextTmp("_wmove")
					em.linef("%s := %s", kv, kexpr)
					em.linef("%s := _wtags_%s[%s]", mv, base, kv)
					em.linef("delete(_wtags_%s, %s)", base, kv)
					if em.curFnDepBases[base] {
						em.linef("delete(_wdeps_%s, %s)", base, kv)
					}
					args = append(args, mv)
				} else {
					args = append(args, fmt.Sprintf("_wtags_%s[%s]", base, kexpr))
				}
			} else {
				if isCons {
					mv := em.nextTmp("_wmove")
					em.linef("%s := _wtag_%s", mv, base)
					em.linef("_wtag_%s = sealed.ZeroTag_%s()", base, base)
					args = append(args, mv)
				} else {
					args = append(args, "_wtag_"+base)
				}
			}
		}
	}
	args = append(args, evalArgs...)
	inv := fmt.Sprintf("wf_%s(%s)", fi.Decl.Name, strings.Join(args, ", "))
	emitCallInv := func(skip map[deferredKey]bool) {
		if st.WriteInvalidation != nil {
			em.emitWriteInvalidation(st.WriteInvalidation)
		} else {
			em.emitTagInvalidations(st.InvalidatedTags)
		}
		em.emitClearDeferredSlots(st.ClearedDeferred, skip)
	}
	if fi.Decl.IsFlow && len(prods) > 0 {
		defSlots := st.DeferredTarget
		target := tagTargetDiscard
		if fi.Return.Kind != types.KResult || st.DirectLive {
			target = tagTargetLive
		} else if len(defSlots) > 0 {
			target = tagTargetDeferred
		}
		resVar := em.nextTmp("call")
		lhs := []string{resVar}
		if target == tagTargetDiscard {
			for range prods {
				lhs = append(lhs, "_")
			}
			em.linef("%s := %s", strings.Join(lhs, ", "), inv)
			emitCallInv(nil)
			return resVar
		}
		tagVars := make([]string, len(prods))
		for i := range prods {
			tv := em.nextTmp("tg")
			tagVars[i] = tv
			lhs = append(lhs, tv)
		}
		em.linef("%s := %s", strings.Join(lhs, ", "), inv)
		depKey := checker.CanonicalReadDeps(fi.Reads)
		if target == tagTargetDeferred {
			symStr := localSymName(defSlots[0].VarName, defSlots[0].SymID)
			skip := make(map[deferredKey]bool, len(defSlots))
			for _, slot := range defSlots {
				skip[deferredKey{symID: slot.SymID, base: slot.Base}] = true
			}
			emitCallInv(skip)
			em.emitClearDeferredSlots(defSlots, nil)
			em.linef("if %s.IsOk {", resVar)
			em.indent++
			for i, p := range prods {
				base := tagBaseName(p)
				if argNames := checker.TagArgNames(p); len(argNames) > 0 {
					kexpr := callTagKeyExpr(fi, argNames, evalArgs)
					em.linef("_wtags_def_%s_%s[%s] = %s", symStr, base, kexpr, tagVars[i])
					if em.curFnDepBases[base] {
						em.linef("_wdeps_def_%s_%s[%s] = %q", symStr, base, kexpr, depKey)
					}
				} else {
					em.linef("_wtag_def_%s_%s = %s", symStr, base, tagVars[i])
				}
			}
			em.indent--
			em.line("}")
			return resVar
		}
		emitCallInv(nil)
		assignProds := func() {
			batchBases := make([]string, 0, len(prods))
			for _, p := range prods {
				batchBases = append(batchBases, tagBaseName(p))
			}
			em.emitClearDescendants(batchBases, batchBases)
			for i, p := range prods {
				base := tagBaseName(p)
				if argNames := checker.TagArgNames(p); len(argNames) > 0 {
					kexpr := callTagKeyExpr(fi, argNames, evalArgs)
					em.linef("_wtags_%s[%s] = %s", base, kexpr, tagVars[i])
					if em.curFnDepBases[base] {
						em.linef("_wdeps_%s[%s] = %q", base, kexpr, depKey)
					}
				} else {
					em.linef("_wtag_%s = %s", base, tagVars[i])
				}
			}
		}
		if fi.Return.Kind == types.KResult {
			em.linef("if %s.IsOk {", resVar)
			em.indent++
			assignProds()
			em.indent--
			em.line("}")
		} else {
			assignProds()
		}
		return resVar
	}
	if fi.Decl.IsFlow && (em.hasWriteInvalidation(st.WriteInvalidation) || len(st.InvalidatedTags) > 0 || len(st.ClearedDeferred) > 0) {
		resVar := em.nextTmp("call")
		em.linef("%s := %s", resVar, inv)
		emitCallInv(nil)
		return resVar
	}
	return inv
}

func (em *emitter) emitPos(pos ast.Pos) {
	if pos.File != "" && pos.Line > 0 {
		clean := strings.ReplaceAll(filepath.ToSlash(pos.File), "\n", "")
		em.rawLine(fmt.Sprintf("//line %s:%d", clean, pos.Line))
	}
}

func (em *emitter) nextTmp(prefix string) string {
	em.tmpSeq++
	return fmt.Sprintf("_wt_%s_%d", prefix, em.tmpSeq)
}

func coreStmtsHaveBreakInMatch(stmts []checker.CoreStmt, inMatch bool) bool {
	for i := range stmts {
		st := &stmts[i]
		switch st.Op {
		case checker.CoreOpBranch:
			if st.Text == "break" && inMatch {
				return true
			}
		case checker.CoreOpBlock:
			if coreStmtsHaveBreakInMatch(st.Body, inMatch) {
				return true
			}
		case checker.CoreOpBind, checker.CoreOpAssign:
			if coreStmtsHaveBreakInMatch(st.RHSPrep, inMatch) {
				return true
			}
		case checker.CoreOpShortCircuit:
			if coreStmtsHaveBreakInMatch(st.RHSPrep, inMatch) {
				return true
			}
		case checker.CoreOpIf:
			for j := range st.Branches {
				if coreStmtsHaveBreakInMatch(st.Branches[j].Prep, inMatch) ||
					coreStmtsHaveBreakInMatch(st.Branches[j].Body, inMatch) {
					return true
				}
			}
			if coreStmtsHaveBreakInMatch(st.Else, inMatch) {
				return true
			}
		case checker.CoreOpMatch:
			for j := range st.Arms {
				if coreStmtsHaveBreakInMatch(st.Arms[j].Body, true) {
					return true
				}
			}
		}
	}
	return false
}

func coreStmtsEndWithReturn(stmts []checker.CoreStmt) bool {
	if len(stmts) == 0 {
		return false
	}
	return stmts[len(stmts)-1].Op == checker.CoreOpReturn
}
