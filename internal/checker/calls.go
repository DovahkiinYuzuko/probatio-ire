package checker

import (
	"fmt"
	"path/filepath"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/types"
)

func (ec *envChecker) checkCallExpr(call *ast.CallExpr, expected *types.Type, sc *scope) *types.Type {
	// Method-style calls: Schema.a.b.get(), Schema.view(...), Type.parse(x), list/map/view helpers
	if fe, ok := call.Fun.(*ast.FieldExpr); ok {
		// 1. NamedType.parse(raw)
		if id, ok := fe.X.(*ast.IdentExpr); ok && fe.Field == "parse" {
			if nt, isNamed := ec.cp.Types[id.Name]; isNamed {
				if len(call.Args) != 1 {
					ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "%s.parse expects 1 argument, got %d", nt.Name, len(call.Args))
					return types.Result(nt)
				}
				baseT := &types.Type{Kind: nt.Base, Name: types.PrimitiveName(nt.Base)}
				ec.checkExpr(call.Args[0], baseT, sc)
				ec.cp.TypeParses[call] = nt
				return types.Result(nt)
			}
		}
		// 1b. NamedType.widen(expr) — explicit zero-cost widening under static constraint inclusion.
		if id, ok := fe.X.(*ast.IdentExpr); ok && fe.Field == "widen" {
			if nt, isNamed := ec.cp.Types[id.Name]; isNamed {
				if len(call.Args) != 1 {
					ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "%s.widen expects 1 argument, got %d", nt.Name, len(call.Args))
					return nt
				}
				argT := ec.checkExpr(call.Args[0], nil, sc)
				if argT == nil || argT.Kind == types.KInvalid {
					return nt
				}
				if okSub, reason := types.IsStaticSubtype(argT, nt); !okSub {
					ec.err(call.Pos, "E_WIDEN_UNSAFE", "type", diag.CatCodeFix, ec.symName(),
						fmt.Sprintf("Ensure source type constraints are statically contained in %s, or validate at runtime with %s.parse(...)", nt.Name, nt.Name),
						"unsafe widen to %s: %s", nt.Name, reason)
					return nt
				}
				ec.cp.TypeWidens[call] = &TypeWidenInfo{From: argT, To: nt}
				return nt
			}
		}
		// 2. Schema.view("k1", "k2", ...)
		if id, ok := fe.X.(*ast.IdentExpr); ok && fe.Field == "view" && !ec.isLocalOrConst(id.Name, sc) {
			if schema, isSchema := ec.cp.Schemas[id.Name]; isSchema {
				return ec.checkSchemaView(call, schema, sc)
			}
		}
		// 3. Schema.a.b.get()
		if fe.Field == "get" && !ec.isLocalOrConst(rootIdentName(fe.X), sc) {
			if schema, keyPath, isSchema := flattenSchemaChain(fe.X, ec.cp.Schemas); isSchema {
				return ec.checkSchemaGet(call, schema, keyPath)
			}
		}
		// 4. Value methods (List, Map, JsonView)
		recvT := ec.checkExpr(fe.X, nil, sc)
		if recvT.Kind == types.KOption {
			if id, ok := fe.X.(*ast.IdentExpr); ok && sc.vars[id.Name].narrowedNonNone {
				ec.cp.NarrowedIdents[id] = recvT.Elem
				recvT = recvT.Elem
			} else {
				ec.err(call.Pos, "E_NULL_SAFETY", "null-safety", diag.CatCodeFix, ec.symName(), "", "cannot call .%s() on optional type %s without nil guard", fe.Field, recvT.String())
				return types.TInvalid
			}
		}
		return ec.checkMethodCall(call, recvT, fe.Field, sc)
	}

	id, ok := call.Fun.(*ast.IdentExpr)
	if !ok {
		ec.err(call.Pos, "E_CALL_TARGET", "type", diag.CatCodeFix, ec.symName(), "", "call target must be a named function or method")
		return types.TInvalid
	}

	// Built-in constructors & helpers
	switch id.Name {
	case "Some":
		if len(call.Args) != 1 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "Some expects 1 argument")
			return types.TInvalid
		}
		var elemExp *types.Type
		if expected != nil && expected.Kind == types.KOption {
			elemExp = expected.Elem
		}
		et := ec.checkExpr(call.Args[0], elemExp, sc)
		return types.Option(et)
	case "Ok":
		if len(call.Args) != 1 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "Ok expects 1 argument")
			return types.TInvalid
		}
		var okExp *types.Type
		if expected != nil && expected.Kind == types.KResult {
			okExp = expected.Elem
		}
		if okExp != nil && okExp.Kind == types.KUnit {
			if u, isId := call.Args[0].(*ast.IdentExpr); isId && u.Name == "Unit" {
				ec.cp.ExprTypes[u] = types.TUnit
				return types.Result(types.TUnit)
			}
		}
		et := ec.checkExpr(call.Args[0], okExp, sc)
		return types.Result(et)
	case "Err":
		if len(call.Args) != 1 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "Err expects 1 argument")
			return types.TInvalid
		}
		ec.checkExpr(call.Args[0], types.TError, sc)
		if expected != nil && expected.Kind == types.KResult {
			return expected
		}
		if ec.curFn != nil && ec.curFn.Return.Kind == types.KResult {
			return ec.curFn.Return
		}
		ec.err(call.Pos, "E_AMBIGUOUS_ERR", "type", diag.CatCodeFix, ec.symName(), "Add a Result<T, Error> annotation", "cannot infer Ok type for Err(...)")
		return types.TInvalid
	case "error":
		if len(call.Args) != 1 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "error() expects 1 string argument")
			return types.TError
		}
		ec.checkExpr(call.Args[0], types.TString, sc)
		return types.TError
	case "unit":
		if len(call.Args) != 0 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "unit() expects 0 arguments")
		}
		return types.TUnit
	case "len":
		if len(call.Args) != 1 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "len() expects 1 argument")
			return types.TInt
		}
		at := ec.unwrapIfNarrowed(call.Args[0], ec.checkExpr(call.Args[0], nil, sc), sc)
		pk := at.PrimitiveKind()
		if pk != types.KString && at.Kind != types.KBytes && at.Kind != types.KList && at.Kind != types.KMap && at.Kind != types.KInvalid {
			ec.err(call.Pos, "E_TYPE_MISMATCH", "type", diag.CatCodeFix, ec.symName(), "", "len() expects string, bytes, List, or Map, got %s", at.String())
		}
		return types.TInt
	case "toString":
		if len(call.Args) != 1 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "toString() expects 1 argument")
			return types.TString
		}
		at := ec.checkExpr(call.Args[0], nil, sc)
		at = ec.unwrapIfNarrowed(call.Args[0], at, sc)
		if at.Kind == types.KResult {
			ec.err(call.Args[0].GetPos(), "E_UNHANDLED_RESULT", "error-handling", diag.CatCodeFix, ec.symName(),
				"Propagate with `?` or unpack with `match` before calling toString()",
				"cannot pass unhandled Result value (%s) to toString(); errors cannot be silently discarded", at.String())
		}
		return types.TString
	case "jsonStr":
		return ec.checkSingleArg(call, types.TString, types.TJsonVal, sc)
	case "jsonInt":
		return ec.checkSingleArg(call, types.TInt, types.TJsonVal, sc)
	case "jsonFloat":
		return ec.checkSingleArg(call, types.TFloat, types.TJsonVal, sc)
	case "jsonBool":
		return ec.checkSingleArg(call, types.TBool, types.TJsonVal, sc)
	case "bytesFromString":
		return ec.checkSingleArg(call, types.TString, types.TBytes, sc)
	case "bytesToString":
		return ec.checkSingleArg(call, types.TBytes, types.TString, sc)
	case "bytesEqual":
		if len(call.Args) != 2 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "bytesEqual() expects 2 arguments")
			return types.TBool
		}
		ec.checkExpr(call.Args[0], types.TBytes, sc)
		ec.checkExpr(call.Args[1], types.TBytes, sc)
		return types.TBool
	case "uint64FromInt":
		return ec.checkSingleArg(call, types.TInt, types.TUint64, sc)
	case "uint64ToInt":
		return ec.checkSingleArg(call, types.TUint64, types.TInt, sc)
	case "jsonNull":
		if len(call.Args) != 0 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "jsonNull() expects 0 arguments")
		}
		return types.TJsonVal
	case "print":
		if ec.curFn != nil && !ec.curFn.Decl.IsFlow {
			ec.err(call.Pos, "E_PURE_IO", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
				"Move print() output into a `flow` so pure `fn` stays side-effect-free",
				"pure fn %q cannot call print()", ec.curFn.Decl.Name)
		}
		if len(call.Args) != 1 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "print() expects 1 argument")
			return types.TUnit
		}
		at := ec.checkExpr(call.Args[0], nil, sc)
		at = ec.unwrapIfNarrowed(call.Args[0], at, sc)
		if at.Kind == types.KResult {
			ec.err(call.Args[0].GetPos(), "E_UNHANDLED_RESULT", "error-handling", diag.CatCodeFix, ec.symName(),
				"Propagate with `?` or unpack with `match` before calling print()",
				"cannot pass unhandled Result value (%s) to print(); errors cannot be silently discarded", at.String())
		}
		return types.TUnit
	case "envArg":
		if ec.curFn != nil && !ec.curFn.Decl.IsFlow {
			ec.err(call.Pos, "E_PURE_IO", "capability", diag.CatContractChange, ec.curFn.Decl.Name, "Pass CLI input into pure `fn` as a parameter from `flow`", "pure fn %q cannot read envArg()", ec.curFn.Decl.Name)
		}
		return ec.checkSingleArg(call, types.TInt, types.Option(types.TString), sc)
	case "envArgs":
		if ec.curFn != nil && !ec.curFn.Decl.IsFlow {
			ec.err(call.Pos, "E_PURE_IO", "capability", diag.CatContractChange, ec.curFn.Decl.Name, "Pass CLI arguments into pure `fn` from `flow`", "pure fn %q cannot read envArgs()", ec.curFn.Decl.Name)
		}
		if len(call.Args) != 0 {
			ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "envArgs() expects 0 arguments")
		}
		return types.List(types.TString)
	}

	// Extern Go call
	if ei, ok := ec.cp.Externs[id.Name]; ok {
		if ec.curFn == nil && ei.Decl.LiftMode != "" {
			ec.err(call.Pos, "E_CONST_EXPR", "const", diag.CatCodeFix, ec.symName(), "Move lifted extern calls inside a fn or flow", "lifted extern %q cannot be called in a const initializer", id.Name)
		}
		if !ei.Decl.Pure && ec.curFn != nil && !ec.curFn.Decl.IsFlow {
			ec.err(call.Pos, "E_PURE_IO", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
				"Move effectful extern calls into a `flow`",
				"pure fn %q cannot call effectful extern %q", ec.curFn.Decl.Name, id.Name)
		}
		ec.recordEdge(id.Name)
		ec.checkArgList(call, id.Name, ei.Params, sc)
		return ei.Return
	}

	// User-defined fn / flow call
	fi, ok := ec.cp.Funcs[id.Name]
	if !ok {
		ec.err(call.Pos, "E_UNDEF", "name", diag.CatCodeFix, ec.symName(), "", "undefined function %q", id.Name)
		return types.TInvalid
	}
	ec.recordEdge(id.Name)
	if ec.curFn != nil {
		if fi.Decl.IsFlow && !ec.curFn.Decl.IsFlow {
			ec.err(call.Pos, "E_PURE_CALL_FLOW", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
				"Change caller from `fn` to `flow` or keep the flow call at the outer boundary",
				"pure fn %q cannot call flow %q", ec.curFn.Decl.Name, fi.Decl.Name)
		} else if fi.Decl.IsFlow {
			for _, capR := range fi.Reads {
				sn, kp := splitCap(capR)
				if !capCovers(ec.curFn.Reads, sn, kp) {
					ec.err(call.Pos, "E_CAP_READ", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
						fmt.Sprintf("Add `read %s` to flow %q header", capR, ec.curFn.Decl.Name),
						"calling flow %q requires undeclared read capability %s", fi.Decl.Name, capR)
				}
			}
			for _, capW := range fi.Writes {
				sn, kp := splitCap(capW)
				if !capCovers(ec.curFn.Writes, sn, kp) {
					ec.err(call.Pos, "E_CAP_WRITE", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
						fmt.Sprintf("Add `write %s` to flow %q header", capW, ec.curFn.Decl.Name),
						"calling flow %q requires undeclared write capability %s", fi.Decl.Name, capW)
				}
			}
		}
	}
	argValKeys := ec.checkArgListWithKeys(call, id.Name, fi.Params, sc)
	if ec.curFn != nil && ec.curFn.Decl.IsFlow && fi.Decl.IsFlow {
		paramIndex := func(name string) int {
			for i, p := range fi.Decl.Params {
				if p.Name == name {
					return i
				}
			}
			return -1
		}
		checkPrereq := func(ref string, isConsume bool) (string, string, []string, bool) {
			base := TagBaseName(ref)
			argNames := TagArgNames(ref)
			hasArg := len(argNames) > 0
			fk := base
			var fact tagFact
			satisfied := false
			if !hasArg {
				fact, satisfied = sc.tags[base]
			} else {
				vks := make([]string, 0, len(argNames))
				allOK := true
				for _, argName := range argNames {
					idx := paramIndex(argName)
					if idx < 0 || idx >= len(call.Args) {
						allOK = false
						break
					}
					vk := ""
					if idx < len(argValKeys) {
						vk = argValKeys[idx]
					}
					if vk == "" {
						allOK = false
						break
					}
					vks = append(vks, vk)
				}
				if allOK {
					fk = makeTagFactKey(base, vks)
					fact, satisfied = sc.tags[fk]
				}
			}
			if satisfied && isConsume && fact.borrowed {
				ec.err(call.Pos, "E_TAG_BORROWED", "flow-order", diag.CatContractChange, ec.curFn.Decl.Name,
					fmt.Sprintf("Change `requires %s` to `consumes %s` on flow %q (or produce a fresh %s locally)", ref, ref, ec.curFn.Decl.Name, ref),
					"calling flow %q consumes affine proof tag %q, which flow %q only borrows via `requires`", fi.Decl.Name, ref, ec.curFn.Decl.Name)
				return fk, base, nil, false
			}
			if !satisfied {
				clause := "requires"
				if isConsume {
					clause = "consumes"
				}
				producers := ec.producersOf(ref)
				hint := fmt.Sprintf("Call a flow producing %s (or add `%s %s` to %q)", ref, clause, ref, ec.curFn.Decl.Name)
				if len(producers) > 0 {
					hint = fmt.Sprintf("Call %s first (or add `%s %s` to %q)", strings.Join(producers, " / "), clause, ref, ec.curFn.Decl.Name)
				}
				code := "E_FLOW_ORDER"
				var detail string
				if loopBy, inLoop := sc.consumedInLoop[fk]; inLoop || sc.consumedInLoop[base] != "" {
					if loopBy == "" {
						loopBy = sc.consumedInLoop[base]
					}
					code = "E_TAG_CONSUMED_IN_LOOP"
					detail = fmt.Sprintf("calling flow %q %s affine proof tag %q, which cannot be consumed across loop iterations (consumed by %q) without re-producing inside the loop", fi.Decl.Name, clause, ref, loopBy)
				} else if consBy, wasCons := sc.consumed[fk]; wasCons {
					code = "E_TAG_CONSUMED"
					detail = fmt.Sprintf("calling flow %q %s proof tag %q, which was already consumed by %q and cannot be reused", fi.Decl.Name, clause, ref, consBy)
				} else if invBy, wasInv := sc.invalidated[base]; wasInv {
					if strings.HasPrefix(invBy, "parent tag ") {
						detail = fmt.Sprintf("calling flow %q %s proof tag %q, which was invalidated because %s", fi.Decl.Name, clause, ref, invBy)
					} else {
						detail = fmt.Sprintf("calling flow %q %s proof tag %q, which was invalidated by writing %s and must be re-verified", fi.Decl.Name, clause, ref, invBy)
					}
				} else if hasArg && hasAnyFactForBase(sc.tags, base) {
					detail = fmt.Sprintf("calling flow %q %s proof tag %q, which was verified for a different value on this path", fi.Decl.Name, clause, ref)
				} else {
					detail = fmt.Sprintf("calling flow %q %s proof tag %q, which has not been established on this path", fi.Decl.Name, clause, ref)
				}
				ec.err(call.Pos, code, "flow-order", diag.CatCodeFix, ec.curFn.Decl.Name, hint, "%s", detail)
			}
			return fk, base, fact.readDeps, satisfied
		}
		var inheritedReads []string
		for _, req := range fi.Requires {
			_, _, rdeps, ok := checkPrereq(req, false)
			if ok && len(rdeps) > 0 {
				inheritedReads = unionStrings(inheritedReads, rdeps)
			}
		}
		var callInv *WriteInvalidation
		if len(fi.Consumes) > 0 {
			type toConsume struct{ fk, base string }
			var consumedList []toConsume
			var consumedBases []string
			for _, cons := range fi.Consumes {
				fk, base, rdeps, ok := checkPrereq(cons, true)
				if ok {
					consumedList = append(consumedList, toConsume{fk: fk, base: base})
					consumedBases = append(consumedBases, base)
					if len(rdeps) > 0 {
						inheritedReads = unionStrings(inheritedReads, rdeps)
					}
				}
			}
			for _, tc := range consumedList {
				delete(sc.tags, tc.fk)
				sc.consumed[tc.fk] = fi.Decl.Name
				sc.consumedBase[tc.base] = fi.Decl.Name
			}
			if len(consumedBases) > 0 {
				casc := ec.cascadeInvalidateDependents(sc, unionStrings(nil, consumedBases), func(parent string) string {
					return fmt.Sprintf("parent tag %q was consumed by %q", parent, fi.Decl.Name)
				}, nil)
				callInv = mergeWriteInvalidation(callInv, casc)
			}
			ec.cp.CallConsumedTags[call] = append([]string(nil), fi.Consumes...)
		}
		if len(fi.Writes) > 0 {
			for _, w := range fi.Writes {
				sn, kp := splitCap(w)
				callInv = mergeWriteInvalidation(callInv, ec.invalidateTagsForWrite(sc, sn, []string{kp}, w, false))
			}
		}
		if len(fi.Produces) > 0 {
			var facts []tagFact
			combinedReads := unionStrings(fi.Reads, inheritedReads)
			prodBaseSet := make(map[string]bool, len(fi.Produces))
			prodBases := make([]string, 0, len(fi.Produces))
			for _, prod := range fi.Produces {
				base := TagBaseName(prod)
				prodBaseSet[base] = true
				prodBases = append(prodBases, base)
				argNames := TagArgNames(prod)
				fk := base
				if len(argNames) > 0 {
					vks := make([]string, 0, len(argNames))
					for _, argName := range argNames {
						vk := ""
						if idx := paramIndex(argName); idx >= 0 && idx < len(argValKeys) {
							vk = argValKeys[idx]
						}
						if vk == "" {
							vk = ec.nextValKey()
						}
						vks = append(vks, vk)
					}
					fk = makeTagFactKey(base, vks)
				}
				facts = append(facts, tagFact{
					factKey:    fk,
					base:       base,
					readDeps:   append([]string(nil), combinedReads...),
					originDeps: []string{CanonicalReadDeps(fi.Reads)},
				})
			}
			if cleared := stripOverwrittenOkTags(sc, facts, 0); len(cleared) > 0 {
				ec.addCallClearedDeferred(call, cleared)
			}
			if fi.Return.Kind == types.KResult {
				// Deferred until `?` succeeds or `match` enters `Ok(...)`!
				ec.cp.PendingTags[call] = append([]string(nil), fi.Produces...)
				ec.pendingFacts[call] = facts
			} else {
				casc := ec.cascadeInvalidateDependents(sc, unionStrings(nil, prodBases), func(parent string) string {
					return fmt.Sprintf("parent tag %q was re-issued by %q", parent, fi.Decl.Name)
				}, prodBaseSet)
				callInv = mergeWriteInvalidation(callInv, casc)
				for _, tf := range facts {
					sc.tags[tf.factKey] = tf
					sc.clearTagLoss(tf.factKey, tf.base)
				}
			}
		}
		ec.recordCallInvalidation(call, callInv)
	}
	return fi.Return
}

func (ec *envChecker) checkSchemaGet(call *ast.CallExpr, schema *SchemaInfo, keyPath string) *types.Type {
	if ec.curFn != nil && !ec.curFn.Decl.IsFlow {
		ec.err(call.Pos, "E_PURE_IO", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
			"Read config keys in a `flow` and pass the typed value into pure `fn`",
			"pure fn %q cannot read schema %s (no I/O handles exist in pure fn scope)", ec.curFn.Decl.Name, schema.Name)
		return types.TInvalid
	}
	if len(call.Args) != 0 {
		ec.err(call.Pos, "E_ARITY", "schema", diag.CatCodeFix, ec.symName(), "", "%s.%s.get() expects 0 arguments", schema.Name, keyPath)
	}
	fld, exists := schema.FieldMap[keyPath]
	if !exists {
		ec.err(call.Pos, "E_UNKNOWN_KEY", "schema", diag.CatCodeFix, ec.symName(), "", "schema %s has no field %q", schema.Name, keyPath)
		return types.TInvalid
	}
	if ec.curFn != nil && !capCovers(ec.curFn.Reads, schema.Name, keyPath) {
		ec.err(call.Pos, "E_CAP_READ", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
			fmt.Sprintf("Add `read %s.%s` to flow %q header or remove this read", schema.Name, keyPath, ec.curFn.Decl.Name),
			"flow %q lacks read capability for %s.%s (allowed: %s)", ec.curFn.Decl.Name, schema.Name, keyPath, formatCaps(ec.curFn.Reads))
	}
	ec.cp.SchemaReads[call] = &SchemaReadInfo{
		Schema:    schema.Name,
		Key:       keyPath,
		FieldType: fld.Type,
		Origin:    fmt.Sprintf("%s:%d", filepath.Base(call.Pos.File), call.Pos.Line),
	}
	return types.Result(fld.Type)
}

func (ec *envChecker) checkSchemaView(call *ast.CallExpr, schema *SchemaInfo, sc *scope) *types.Type {
	if ec.curFn != nil && !ec.curFn.Decl.IsFlow {
		ec.err(call.Pos, "E_PURE_IO", "capability", diag.CatContractChange, ec.curFn.Decl.Name, "", "pure fn %q cannot open a view on schema %s", ec.curFn.Decl.Name, schema.Name)
		return types.Result(types.TJsonView)
	}
	if len(call.Args) == 0 {
		ec.err(call.Pos, "E_ARITY", "capability", diag.CatCodeFix, ec.symName(), "", "%s.view(...) requires at least one string-literal key path", schema.Name)
		return types.Result(types.TJsonView)
	}
	var allow []string
	for _, arg := range call.Args {
		ec.checkExpr(arg, types.TString, sc)
		lit, ok := arg.(*ast.LitExpr)
		if !ok || lit.Lit.Kind != ast.LitString || lit.Lit.Str == "" {
			ec.err(arg.GetPos(), "E_VIEW_LITERAL", "capability", diag.CatCodeFix, ec.symName(),
				"Pass static string literals to Schema.view(...); use view.get(dynamicKey) on the returned projected view",
				"%s.view allowlist entries must be non-empty string literals", schema.Name)
			continue
		}
		if _, exists := schema.FieldMap[lit.Lit.Str]; !exists {
			ec.err(arg.GetPos(), "E_UNKNOWN_KEY", "schema", diag.CatCodeFix, ec.symName(), "",
				"schema %s has no field %q", schema.Name, lit.Lit.Str)
			continue
		}
		if ec.curFn != nil && !capCovers(ec.curFn.Reads, schema.Name, lit.Lit.Str) {
			ec.err(arg.GetPos(), "E_CAP_READ", "capability", diag.CatContractChange, ec.curFn.Decl.Name,
				fmt.Sprintf("Add `read %s.%s` to flow %q header", schema.Name, lit.Lit.Str, ec.curFn.Decl.Name),
				"%s.view requests disallowed read key %s.%s (allowed: %s)", schema.Name, schema.Name, lit.Lit.Str, formatCaps(ec.curFn.Reads))
			continue
		}
		allow = append(allow, lit.Lit.Str)
	}
	ec.cp.SchemaViews[call] = &SchemaViewInfo{
		Schema: schema.Name,
		Allow:  allow,
		Origin: fmt.Sprintf("%s:%d", filepath.Base(call.Pos.File), call.Pos.Line),
	}
	return types.Result(types.TJsonView)
}

func (ec *envChecker) checkMethodCall(call *ast.CallExpr, recv *types.Type, method string, sc *scope) *types.Type {
	if recv.Kind == types.KInvalid {
		return types.TInvalid
	}
	switch recv.Kind {
	case types.KOpaque:
		full := recv.GoPkg + "." + recv.GoType
		if full == "math/big.Int" || full == "math/big.Rat" {
			switch method {
			case "add", "sub", "mul":
				return ec.checkSingleArg(call, recv, recv, sc)
			case "quo":
				if full == "math/big.Rat" {
					return ec.checkSingleArg(call, recv, types.Result(recv), sc)
				}
			case "cmp":
				return ec.checkSingleArg(call, recv, types.TInt, sc)
			case "string":
				return ec.checkZeroArg(call, types.TString)
			case "ratString":
				if full == "math/big.Rat" {
					return ec.checkZeroArg(call, types.TString)
				}
			}
		}
	case types.KList:
		switch method {
		case "len":
			return ec.checkZeroArg(call, types.TInt)
		case "get":
			return ec.checkSingleArg(call, types.TInt, types.Option(recv.Elem), sc)
		case "append":
			return ec.checkSingleArg(call, recv.Elem, recv, sc)
		}
	case types.KMap:
		switch method {
		case "len":
			return ec.checkZeroArg(call, types.TInt)
		case "get":
			return ec.checkSingleArg(call, types.TString, types.Option(recv.Elem), sc)
		case "has":
			return ec.checkSingleArg(call, types.TString, types.TBool, sc)
		case "set":
			if len(call.Args) != 2 {
				ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "Map.set expects 2 arguments (key, value)")
				return recv
			}
			ec.checkExpr(call.Args[0], types.TString, sc)
			ec.checkExpr(call.Args[1], recv.Elem, sc)
			return recv
		}
	case types.KJsonView:
		switch method {
		case "has":
			return ec.checkSingleArg(call, types.TString, types.TBool, sc)
		case "get":
			return ec.checkSingleArg(call, types.TString, types.Option(types.TJsonVal), sc)
		case "getString":
			return ec.checkSingleArg(call, types.TString, types.Option(types.TString), sc)
		case "getInt":
			return ec.checkSingleArg(call, types.TString, types.Option(types.TInt), sc)
		case "getBool":
			return ec.checkSingleArg(call, types.TString, types.Option(types.TBool), sc)
		}
	}
	ec.err(call.Pos, "E_UNKNOWN_METHOD", "type", diag.CatCodeFix, ec.symName(), "", "type %s has no method %q", recv.String(), method)
	return types.TInvalid
}

func (ec *envChecker) checkZeroArg(call *ast.CallExpr, ret *types.Type) *types.Type {
	if len(call.Args) != 0 {
		ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "expected 0 arguments, got %d", len(call.Args))
	}
	return ret
}

func (ec *envChecker) checkSingleArg(call *ast.CallExpr, argT, retT *types.Type, sc *scope) *types.Type {
	if len(call.Args) != 1 {
		ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "expected 1 argument, got %d", len(call.Args))
		return retT
	}
	ec.checkExpr(call.Args[0], argT, sc)
	return retT
}

func (ec *envChecker) checkArgList(call *ast.CallExpr, name string, params []*types.Type, sc *scope) {
	ec.checkArgListWithKeys(call, name, params, sc)
}

func (ec *envChecker) checkArgListWithKeys(call *ast.CallExpr, name string, params []*types.Type, sc *scope) []string {
	if len(call.Args) != len(params) {
		ec.err(call.Pos, "E_ARITY", "type", diag.CatCodeFix, ec.symName(), "", "%s expects %d argument(s), got %d", name, len(params), len(call.Args))
		return nil
	}
	keys := make([]string, len(call.Args))
	for i, arg := range call.Args {
		ec.checkExpr(arg, params[i], sc)
		keys[i] = ec.exprValKey(arg, sc)
	}
	return keys
}
