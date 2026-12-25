package checker

import (
	"fmt"
	"path/filepath"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/types"
)

// --- Function & flow bodies ---

func (ec *envChecker) checkFuncBodies(prog *ast.Program) {
	for _, name := range ec.cp.FuncOrder {
		ec.checkSingleFuncBody(ec.cp.Funcs[name])
	}
	ec.curFn = nil
}

func (ec *envChecker) checkSingleFuncBody(fi *FuncInfo) {
	if fi == nil || fi.Decl == nil {
		return
	}
	ec.curFn = fi
	defer func() { ec.curFn = nil }()
	sc := newScope()
	for i := range fi.Decl.Params {
		p := &fi.Decl.Params[i]
		sid := ec.nextSymID()
		ec.cp.DeclSymID[p] = sid
		sc.vars[p.Name] = sym{id: sid, valKey: ec.nextValKey(), typ: fi.Params[i], mutable: false}
	}
	insertEntryTag := func(ref string, borrowed bool) {
		base := TagBaseName(ref)
		fk := base
		if args := TagArgNames(ref); len(args) > 0 {
			vks := make([]string, 0, len(args))
			allOK := true
			for _, arg := range args {
				if ps, ok := sc.vars[arg]; ok {
					vks = append(vks, ps.valKey)
				} else {
					allOK = false
					break
				}
			}
			if allOK {
				fk = makeTagFactKey(base, vks)
			}
		}
		entryReads := ec.allProducerReads(base)
		sc.tags[fk] = tagFact{
			factKey:    fk,
			base:       base,
			readDeps:   entryReads,
			originDeps: []string{CanonicalReadDeps(entryReads)},
			borrowed:   borrowed,
		}
	}
	for _, req := range fi.Requires {
		insertEntryTag(req, true)
	}
	for _, cons := range fi.Consumes {
		insertEntryTag(cons, false)
	}
	terminated := ec.checkBlock(fi.Decl.Body, sc)
	if !terminated && fi.Return.Kind != types.KUnit && fi.Return.Kind != types.KInvalid {
		ec.err(fi.Decl.Pos, "E_MISSING_RETURN", "control-flow", diag.CatCodeFix, fi.Decl.Name,
			fmt.Sprintf("Ensure every path returns a value of type %s", fi.Return.String()),
			"missing return statement in %q", fi.Decl.Name)
	}
}

func (ec *envChecker) checkBlock(blk *ast.BlockStmt, sc *scope) bool {
	terminated := false
	for _, st := range blk.Stmts {
		if terminated {
			ec.err(st.GetPos(), "E_UNREACHABLE", "control-flow", diag.CatCodeFix, ec.curFn.Decl.Name,
				"Remove statements after return/break/continue",
				"unreachable statement")
			break
		}
		if ec.checkStmt(st, sc) {
			terminated = true
		}
	}
	return terminated
}

func (ec *envChecker) checkStmt(st ast.Stmt, sc *scope) bool {
	switch x := st.(type) {
	case *ast.BlockStmt:
		bsc := sc.clone()
		term := ec.checkBlock(x, bsc)
		if !term {
			sc.replaceWith(bsc, ec.nextValKey)
		}
		return term

	case *ast.LetStmt:
		var expected *types.Type
		if x.Type != nil {
			expected = ec.resolveTypeRef(x.Type, ec.curFn.Decl.Name+"_"+x.Name)
		}
		got := ec.checkExpr(x.Value, expected, sc)
		finalType := got
		if expected != nil && expected.Kind != types.KInvalid {
			finalType = expected
		}
		ec.cp.VarTypes[x] = finalType
		s := sym{typ: finalType, mutable: x.Mutable}
		if cv, ok := ec.evalConst(x.Value, sc); ok {
			s.constVal = cv
			if cv.Kind == ast.LitString && cv.Str != "" {
				s.nonEmpty = true
			}
		}
		if ec.isGuaranteedNonEmpty(x.Value, sc) {
			s.nonEmpty = true
		}
		if finalType.Kind == types.KOption {
			if isNoneExpr(x.Value) {
				s.narrowedNone = true
			} else if isSomeExpr(x.Value) || ec.cp.Coercions[x.Value].Kind == CoerceWrapSome || ec.cp.Coercions[x.Value].Kind == CoerceBoxAndSome {
				s.narrowedNonNone = true
			}
		}
		if srcID, ok := x.Value.(*ast.IdentExpr); ok {
			_, isNarrowed := ec.cp.NarrowedIdents[srcID]
			if ec.cp.Coercions[x.Value].Kind == CoerceNone && !isNarrowed {
				if srcSym, exists := sc.vars[srcID.Name]; exists && srcSym.valKey != "" {
					s.valKey = srcSym.valKey
				}
			}
		}
		if s.valKey == "" {
			s.valKey = ec.nextValKey()
		}
		if x.Name != "_" {
			sid := ec.nextSymID()
			s.id = sid
			ec.cp.DeclSymID[x] = sid
			if call, ok := x.Value.(*ast.CallExpr); ok {
				if facts := ec.pendingFacts[call]; len(facts) > 0 && finalType.Kind == types.KResult {
					if cleared := stripOverwrittenOkTags(sc, facts, sid); len(cleared) > 0 {
						ec.addCallClearedDeferred(call, cleared)
					}
					s.okTags = make([]tagFact, len(facts))
					var targets []DeferredTagSlot
					for i, tf := range facts {
						s.okTags[i] = tf.clone()
						slot := DeferredTagSlot{SymID: sid, VarName: x.Name, Base: tf.base}
						targets = appendDeferredSlot(targets, slot)
						ec.addFuncDeferredTag(ec.curFn.Decl.Name, slot)
					}
					ec.cp.CallDeferredTarget[call] = targets
				}
			}
			sc.vars[x.Name] = s
		}
		return false

	case *ast.AssignStmt:
		existing, ok := sc.vars[x.Name]
		if !ok {
			if _, isConst := ec.cp.Consts[x.Name]; isConst {
				ec.err(x.Pos, "E_ASSIGN_CONST", "mutability", diag.CatCodeFix, ec.curFn.Decl.Name, "", "cannot assign to constant %q", x.Name)
			} else {
				ec.err(x.Pos, "E_UNDEF", "name", diag.CatCodeFix, ec.curFn.Decl.Name, "", "undefined variable %q", x.Name)
			}
			return false
		}
		ec.cp.AssignSymID[x] = existing.id
		if !existing.mutable {
			ec.err(x.Pos, "E_IMMUTABLE", "mutability", diag.CatCodeFix, ec.curFn.Decl.Name,
				fmt.Sprintf("Declare %q with `var` instead of `let` if local reassignment is intended", x.Name),
				"cannot reassign immutable binding %q", x.Name)
		}
		prevOkTags := append([]tagFact(nil), existing.okTags...)
		ec.checkExpr(x.Value, existing.typ, sc)
		// Reset flow-sensitive facts on reassignment so stale narrowing cannot survive.
		existing.narrowedNonNone = false
		existing.narrowedNone = false
		existing.constVal = nil
		existing.nonEmpty = false
		existing.excludes = nil
		existing.okTags = nil
		if len(prevOkTags) > 0 && existing.id > 0 {
			var clearedPrev []DeferredTagSlot
			for _, tf := range prevOkTags {
				clearedPrev = appendDeferredSlot(clearedPrev, DeferredTagSlot{SymID: existing.id, VarName: x.Name, Base: tf.base})
			}
			ec.cp.AssignClearedDeferred[x] = mergeDeferredSlots(ec.cp.AssignClearedDeferred[x], clearedPrev)
		}
		if srcID, ok := x.Value.(*ast.IdentExpr); ok {
			_, isNarrowed := ec.cp.NarrowedIdents[srcID]
			if srcSym, exists := sc.vars[srcID.Name]; exists && srcSym.valKey != "" && ec.cp.Coercions[x.Value].Kind == CoerceNone && !isNarrowed {
				existing.valKey = srcSym.valKey
			} else {
				existing.valKey = ec.nextValKey()
			}
		} else {
			existing.valKey = ec.nextValKey()
		}
		if cv, ok := ec.evalConst(x.Value, sc); ok {
			existing.constVal = cv
			if cv.Kind == ast.LitString && cv.Str != "" {
				existing.nonEmpty = true
			}
		}
		if ec.isGuaranteedNonEmpty(x.Value, sc) {
			existing.nonEmpty = true
		}
		if call, ok := x.Value.(*ast.CallExpr); ok {
			if facts := ec.pendingFacts[call]; len(facts) > 0 && existing.typ.Kind == types.KResult {
				if cleared := stripOverwrittenOkTags(sc, facts, existing.id); len(cleared) > 0 {
					ec.addCallClearedDeferred(call, cleared)
				}
				existing.okTags = make([]tagFact, len(facts))
				var targets []DeferredTagSlot
				for i, tf := range facts {
					existing.okTags[i] = tf.clone()
					slot := DeferredTagSlot{SymID: existing.id, VarName: x.Name, Base: tf.base}
					targets = appendDeferredSlot(targets, slot)
					ec.addFuncDeferredTag(ec.curFn.Decl.Name, slot)
				}
				ec.cp.CallDeferredTarget[call] = targets
			}
		}
		if existing.typ.Kind == types.KOption {
			if isNoneExpr(x.Value) {
				existing.narrowedNone = true
			} else if isSomeExpr(x.Value) || ec.cp.Coercions[x.Value].Kind == CoerceWrapSome || ec.cp.Coercions[x.Value].Kind == CoerceBoxAndSome {
				existing.narrowedNonNone = true
			}
		}
		sc.vars[x.Name] = existing
		return false

	case *ast.ReturnStmt:
		if x.Value == nil {
			if ec.curFn.Return.Kind != types.KUnit && ec.curFn.Return.Kind != types.KInvalid {
				ec.err(x.Pos, "E_TYPE_MISMATCH", "type", diag.CatCodeFix, ec.curFn.Decl.Name, "", "expected return value of type %s", ec.curFn.Return.String())
			}
			return true
		}
		ec.checkExpr(x.Value, ec.curFn.Return, sc)
		return true

	case *ast.EmitStmt:
		ec.checkEmit(x, sc)
		return false

	case *ast.IfStmt:
		cur := sc.clone()
		var liveEnds []*scope
		allTerm := true
		for _, br := range x.Branches {
			ct := ec.checkExpr(br.Cond, types.TBool, cur)
			if ct.Kind != types.KBool && ct.Kind != types.KInvalid {
				ec.err(br.Cond.GetPos(), "E_COND_TYPE", "type", diag.CatCodeFix, ec.curFn.Decl.Name, "", "if condition must be bool, got %s", ct.String())
			}
			thenSc := cur.clone()
			elseSc := cur.clone()
			ec.applyCondNarrowing(br.Cond, thenSc, elseSc)
			tTerm := ec.checkBlock(br.Body, thenSc)
			if !tTerm {
				allTerm = false
				liveEnds = append(liveEnds, thenSc)
			}
			cur = elseSc
		}
		if x.Else != nil {
			eTerm := ec.checkBlock(x.Else, cur)
			if !eTerm {
				allTerm = false
				liveEnds = append(liveEnds, cur)
			}
		} else {
			allTerm = false
			liveEnds = append(liveEnds, cur)
		}
		if !allTerm {
			if len(liveEnds) == 1 {
				sc.replaceWith(liveEnds[0], ec.nextValKey)
			} else {
				sc.intersectFrom(liveEnds, ec.nextValKey)
			}
		}
		return allTerm

	case *ast.ForInStmt:
		it := ec.unwrapIfNarrowed(x.Iter, ec.checkExpr(x.Iter, nil, sc), sc)
		elemT := types.TInvalid
		if it.Kind == types.KList {
			elemT = it.Elem
		} else if it.Kind != types.KInvalid {
			ec.err(x.Iter.GetPos(), "E_FOR_ITER", "type", diag.CatCodeFix, ec.curFn.Decl.Name, "", "for-in expects List<T>, got %s", it.String())
		}
		ec.invalidateLoopState(x.Body, sc)
		bodySc := sc.clone()
		ec.cp.VarTypes[x] = elemT
		if x.Var != "_" {
			sid := ec.nextSymID()
			ec.cp.DeclSymID[x] = sid
			bodySc.vars[x.Var] = sym{id: sid, valKey: ec.nextValKey(), typ: elemT}
		}
		ec.inLoop++
		ec.checkBlock(x.Body, bodySc)
		ec.inLoop--
		return false

	case *ast.WhileStmt:
		ec.invalidateLoopStateWithExpr(x.Body, x.Cond, sc)
		ec.inLoop++
		condSc := sc.clone()
		ct := ec.checkExpr(x.Cond, types.TBool, condSc)
		if ct.Kind != types.KBool && ct.Kind != types.KInvalid {
			ec.err(x.Cond.GetPos(), "E_COND_TYPE", "type", diag.CatCodeFix, ec.curFn.Decl.Name, "", "while condition must be bool, got %s", ct.String())
		}
		bodySc := condSc.clone()
		ec.applyCondNarrowing(x.Cond, bodySc, sc.clone())
		ec.checkBlock(x.Body, bodySc)
		ec.inLoop--
		return false

	case *ast.BranchStmt:
		if ec.inLoop == 0 {
			ec.err(x.Pos, "E_LOOP_BRANCH", "control-flow", diag.CatCodeFix, ec.curFn.Decl.Name, "", "%s used outside of a loop", x.Kind)
		}
		return true

	case *ast.ExprStmt:
		if m, ok := x.Expr.(*ast.MatchExpr); ok {
			return ec.checkMatchStmt(m, sc)
		}
		t := ec.checkExpr(x.Expr, nil, sc)
		if t.Kind == types.KResult {
			ec.err(x.Pos, "E_UNHANDLED_RESULT", "error-handling", diag.CatCodeFix, ec.curFn.Decl.Name,
				"Propagate with `?` or explicitly handle both Ok(v) and Err(e) with `match`",
				"unused Result value (%s); errors cannot be silently discarded", t.String())
		}
		return false
	}
	return false
}

func (ec *envChecker) invalidateLoopState(blk *ast.BlockStmt, sc *scope) {
	ec.invalidateLoopStateWithExpr(blk, nil, sc)
}

func (ec *envChecker) invalidateLoopStateWithExpr(blk *ast.BlockStmt, extraExpr ast.Expr, sc *scope) {
	mut := make(map[string]bool)
	collectAssigned(blk, mut)
	if extraExpr != nil {
		collectAssignedExpr(extraExpr, mut)
	}
	for name := range mut {
		if s, ok := sc.vars[name]; ok {
			s.narrowedNonNone = false
			s.narrowedNone = false
			s.constVal = nil
			s.nonEmpty = false
			s.excludes = nil
			s.okTags = nil
			s.valKey = ec.nextValKey()
			sc.vars[name] = s
		}
	}
	ec.invalidateLoopWritesWithExpr(blk, extraExpr, sc)
}

func (ec *envChecker) invalidateLoopWrites(blk *ast.BlockStmt, sc *scope) {
	ec.invalidateLoopWritesWithExpr(blk, nil, sc)
}

func (ec *envChecker) invalidateLoopWritesWithExpr(blk *ast.BlockStmt, extraExpr ast.Expr, sc *scope) {
	if blk == nil && extraExpr == nil {
		return
	}
	pre := sc.clone()
	var walkBlock func(*ast.BlockStmt)
	var walkExpr func(ast.Expr)
	walkExpr = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch x := e.(type) {
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
			}
		case *ast.CallExpr:
			walkExpr(x.Fun)
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if fi, ok := ec.cp.Funcs[id.Name]; ok {
					if len(fi.Writes) > 0 || len(fi.Consumes) > 0 {
						var runtimeInv *WriteInvalidation
						probe := pre.clone()
						for _, w := range fi.Writes {
							sn, kp := splitCap(w)
							ec.invalidateTagsForWrite(sc, sn, []string{kp}, w, true)
							runtimeInv = mergeWriteInvalidation(runtimeInv, ec.invalidateTagsForWrite(probe, sn, []string{kp}, w, true))
						}
						if len(fi.Consumes) > 0 {
							var consBases []string
							for _, c := range fi.Consumes {
								base := TagBaseName(c)
								consBases = append(consBases, base)
								for fk, tf := range pre.tags {
									if tf.base == base {
										delete(sc.tags, fk)
										sc.consumedInLoop[fk] = fi.Decl.Name
										sc.consumedInLoop[base] = fi.Decl.Name
									}
								}
								for vname, preSym := range pre.vars {
									if len(preSym.okTags) == 0 {
										continue
									}
									matched := false
									for _, tf := range preSym.okTags {
										if tf.base == base {
											matched = true
											sc.consumedInLoop[tf.factKey] = fi.Decl.Name
											sc.consumedInLoop[base] = fi.Decl.Name
										}
									}
									if !matched {
										continue
									}
									if curSym, exists := sc.vars[vname]; exists && len(curSym.okTags) > 0 {
										var kept []tagFact
										for _, tf := range curSym.okTags {
											if tf.base != base {
												kept = append(kept, tf)
											}
										}
										curSym.okTags = kept
										sc.vars[vname] = curSym
									}
								}
							}
							consBases = unionStrings(nil, consBases)
							reason := func(parent string) string {
								return fmt.Sprintf("parent tag %q was consumed by %q", parent, fi.Decl.Name)
							}
							ec.cascadeInvalidateDependents(sc, consBases, reason, nil)
							runtimeInv = mergeWriteInvalidation(runtimeInv, ec.cascadeInvalidateDependents(probe, consBases, reason, nil))
						}
						ec.recordCallInvalidation(x, runtimeInv)
					}
				}
			}
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ast.WithExpr:
			walkExpr(x.Base)
			for _, u := range x.Updates {
				walkExpr(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkExpr(en.Key)
				walkExpr(en.Value)
			}
		case *ast.TryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.MatchExpr:
			walkExpr(x.Subject)
			for _, arm := range x.Arms {
				if arm.Body != nil {
					walkBlock(arm.Body)
				}
				walkExpr(arm.Expr)
			}
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil {
			return
		}
		for _, st := range b.Stmts {
			switch x := st.(type) {
			case *ast.EmitStmt:
				walkExpr(x.KeyExp)
				walkExpr(x.Value)
				var writeKeys []string
				label := x.Schema + ".*"
				if x.Kind == ast.EmitSet {
					writeKeys = []string{x.Key}
					label = x.Schema + "." + x.Key
				} else {
					writeKeys = schemaWriteKeys(ec.curFn.Writes, x.Schema)
				}
				ec.invalidateTagsForWrite(sc, x.Schema, writeKeys, label, true)
				ec.recordEmitInvalidation(x, ec.invalidateTagsForWrite(pre.clone(), x.Schema, writeKeys, label, true))
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			case *ast.BlockStmt:
				walkBlock(x)
			case *ast.IfStmt:
				for _, br := range x.Branches {
					walkExpr(br.Cond)
					walkBlock(br.Body)
				}
				walkBlock(x.Else)
			case *ast.ForInStmt:
				walkExpr(x.Iter)
				walkBlock(x.Body)
			case *ast.WhileStmt:
				walkExpr(x.Cond)
				walkBlock(x.Body)
			}
		}
	}
	walkExpr(extraExpr)
	walkBlock(blk)
}

func collectAssigned(blk *ast.BlockStmt, out map[string]bool) {
	if blk == nil {
		return
	}
	for _, st := range blk.Stmts {
		switch x := st.(type) {
		case *ast.LetStmt:
			collectAssignedExpr(x.Value, out)
		case *ast.AssignStmt:
			out[x.Name] = true
			collectAssignedExpr(x.Value, out)
		case *ast.ReturnStmt:
			collectAssignedExpr(x.Value, out)
		case *ast.EmitStmt:
			collectAssignedExpr(x.KeyExp, out)
			collectAssignedExpr(x.Value, out)
		case *ast.BlockStmt:
			collectAssigned(x, out)
		case *ast.IfStmt:
			for _, br := range x.Branches {
				collectAssignedExpr(br.Cond, out)
				collectAssigned(br.Body, out)
			}
			collectAssigned(x.Else, out)
		case *ast.ForInStmt:
			collectAssignedExpr(x.Iter, out)
			collectAssigned(x.Body, out)
		case *ast.WhileStmt:
			collectAssignedExpr(x.Cond, out)
			collectAssigned(x.Body, out)
		case *ast.ExprStmt:
			collectAssignedExpr(x.Expr, out)
		}
	}
}

func (ec *envChecker) checkEmit(em *ast.EmitStmt, sc *scope) {
	if !ec.curFn.Decl.IsFlow {
		ec.err(em.Pos, "E_PURE_IO", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
			"Return a computed value from pure `fn` and emit the change from a `flow`",
			"pure fn %q cannot use `emit` (no write capability exists in pure fn scope)", ec.curFn.Decl.Name)
		return
	}
	schema, ok := ec.cp.Schemas[em.Schema]
	if !ok {
		ec.err(em.Pos, "E_UNKNOWN_SCHEMA", "capability", diag.CatContractChange, ec.curFn.Decl.Name, "", "unknown schema %q in emit statement", em.Schema)
		return
	}
	origin := fmt.Sprintf("%s:%d", filepath.Base(em.Pos.File), em.Pos.Line)
	switch em.Kind {
	case ast.EmitSet:
		fld, exists := schema.FieldMap[em.Key]
		if !exists {
			ec.err(em.Pos, "E_UNKNOWN_KEY", "schema", diag.CatCodeFix, ec.curFn.Decl.Name, "", "schema %s has no field %q", em.Schema, em.Key)
			return
		}
		if !capCovers(ec.curFn.Writes, em.Schema, em.Key) {
			ec.err(em.Pos, "E_CAP_WRITE", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
				fmt.Sprintf("Add `write %s.%s` to flow %q header or remove this emit", em.Schema, em.Key, ec.curFn.Decl.Name),
				"flow %q lacks write capability for %s.%s (allowed: %s)", ec.curFn.Decl.Name, em.Schema, em.Key, formatCaps(ec.curFn.Writes))
		}
		ec.checkExpr(em.Value, fld.Type, sc)
		ec.cp.EmitInfos[em] = &EmitInfo{Schema: em.Schema, Kind: em.Kind, Key: em.Key, FieldType: fld.Type, Origin: origin}
		ec.recordEmitInvalidation(em, ec.invalidateTagsForWrite(sc, em.Schema, []string{em.Key}, em.Schema+"."+em.Key, false))

	case ast.EmitSetDynamic, ast.EmitDeleteDynamic:
		allow := schemaWriteKeys(ec.curFn.Writes, em.Schema)
		if allow == nil {
			ec.err(em.Pos, "E_CAP_WRITE", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
				fmt.Sprintf("Declare at least one `write %s.<key>` capability on flow %q", em.Schema, ec.curFn.Decl.Name),
				"flow %q has no write capability on schema %s for dynamic emit", ec.curFn.Decl.Name, em.Schema)
		}
		ec.checkExpr(em.KeyExp, types.TString, sc)
		if cv, isConst := ec.evalConst(em.KeyExp, sc); isConst && cv.Kind == ast.LitString && allow != nil {
			if !capCovers(ec.curFn.Writes, em.Schema, cv.Str) {
				ec.err(em.KeyExp.GetPos(), "E_CAP_WRITE", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
					fmt.Sprintf("Key %q is outside flow %q's write capabilities [%s]", cv.Str, ec.curFn.Decl.Name, formatCaps(ec.curFn.Writes)),
					"dynamic emit targets disallowed constant key %s.%s", em.Schema, cv.Str)
			}
		}
		var preKeyConst *ConstVal
		if cv, isConst := ec.evalConst(em.KeyExp, sc); isConst && cv.Kind == ast.LitString {
			preKeyConst = cv
		}
		keyMutatedByVal := false
		if em.Kind == ast.EmitSetDynamic {
			ec.checkExpr(em.Value, types.TJsonVal, sc)
			if mut := ExprMutatedSyms(ec.cp, em.Value); len(mut) > 0 && exprRefsAnySym(ec.cp, em.KeyExp, mut) {
				keyMutatedByVal = true
			}
		}
		ec.cp.EmitInfos[em] = &EmitInfo{Schema: em.Schema, Kind: em.Kind, Allow: allow, Origin: origin}
		writeKeys := allow
		label := em.Schema + ".*"
		if !keyMutatedByVal && preKeyConst != nil {
			if cv, isConst := ec.evalConst(em.KeyExp, sc); isConst && cv.Kind == ast.LitString && cv.Str == preKeyConst.Str {
				writeKeys = []string{cv.Str}
				label = em.Schema + "." + cv.Str
			}
		}
		ec.recordEmitInvalidation(em, ec.invalidateTagsForWrite(sc, em.Schema, writeKeys, label, false))
	}
}

func collectAssignedExpr(e ast.Expr, out map[string]bool) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *ast.InterpExpr:
		for _, p := range x.Parts {
			if p.IsExpr {
				collectAssignedExpr(p.Expr, out)
			}
		}
	case *ast.UnaryExpr:
		collectAssignedExpr(x.X, out)
	case *ast.BinaryExpr:
		collectAssignedExpr(x.X, out)
		collectAssignedExpr(x.Y, out)
	case *ast.TryExpr:
		collectAssignedExpr(x.X, out)
	case *ast.FieldExpr:
		collectAssignedExpr(x.X, out)
	case *ast.CallExpr:
		collectAssignedExpr(x.Fun, out)
		for _, a := range x.Args {
			collectAssignedExpr(a, out)
		}
	case *ast.StructLitExpr:
		for _, f := range x.Fields {
			collectAssignedExpr(f.Value, out)
		}
	case *ast.WithExpr:
		collectAssignedExpr(x.Base, out)
		for _, u := range x.Updates {
			collectAssignedExpr(u.Value, out)
		}
	case *ast.ListLitExpr:
		for _, el := range x.Elems {
			collectAssignedExpr(el, out)
		}
	case *ast.MapLitExpr:
		for _, en := range x.Entries {
			collectAssignedExpr(en.Key, out)
			collectAssignedExpr(en.Value, out)
		}
	case *ast.MatchExpr:
		collectAssignedExpr(x.Subject, out)
		for _, arm := range x.Arms {
			collectAssigned(arm.Body, out)
			collectAssignedExpr(arm.Expr, out)
		}
	}
}
