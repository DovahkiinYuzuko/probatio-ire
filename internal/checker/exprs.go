package checker

import (
	"fmt"
	"math"
	"math/big"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/types"
)

// --- Expressions ---

func (ec *envChecker) checkExpr(expr ast.Expr, expected *types.Type, sc *scope) *types.Type {
	if expr == nil {
		return types.TInvalid
	}
	got := ec.inferExpr(expr, expected, sc)
	ec.cp.ExprTypes[expr] = got
	if expected == nil || expected.Kind == types.KInvalid || got.Kind == types.KInvalid {
		return got
	}
	return ec.adaptType(expr, got, expected, sc)
}

func (ec *envChecker) adaptType(expr ast.Expr, got, expected *types.Type, sc *scope) *types.Type {
	if types.Equal(got, expected) {
		return expected
	}
	// None literal adapted to any Option<T>
	if isNoneExpr(expr) && expected.Kind == types.KOption {
		ec.cp.ExprTypes[expr] = expected
		return expected
	}
	// Unwrap narrowed Option<T> -> T
	if got.Kind == types.KOption && types.Equal(got.Elem, expected) {
		if id, ok := expr.(*ast.IdentExpr); ok {
			if s, exists := sc.vars[id.Name]; exists && s.narrowedNonNone {
				ec.cp.Coercions[expr] = Coercion{Kind: CoerceUnwrapNarrowed, Target: expected}
				return expected
			}
		}
		ec.err(expr.GetPos(), "E_NULL_SAFETY", "null-safety", diag.CatCodeFix, ec.symName(),
			"Guard with `if x != None` / `if x == None { return ... }` or unpack with `match`",
			"cannot use optional %s where non-optional %s is required", got.String(), expected.String())
		return expected
	}
	// Auto-wrap T -> Option<T> (e.g. "guest" or Theme into Theme?)
	if expected.Kind == types.KOption {
		if types.Equal(got, expected.Elem) {
			ec.cp.Coercions[expr] = Coercion{Kind: CoerceWrapSome, Target: expected}
			return expected
		}
		if expected.Elem.Kind == types.KNamed && ec.canBox(expr, got, expected.Elem, sc, false) {
			ec.cp.Coercions[expr] = Coercion{Kind: CoerceBoxAndSome, Target: expected}
			return expected
		}
		if got.Kind == types.KNamed && got.Base == expected.Elem.Kind {
			// Widen named refined value directly into primitive? (Wait: handled via Unbox + Some? Keep simple by instructing Some(x).)
		}
	}
	// Sound widening: named refined/union type -> its underlying primitive (e.g. Theme -> string, Port -> int)
	if got.Kind == types.KNamed && got.Base == expected.Kind {
		ec.cp.Coercions[expr] = Coercion{Kind: CoerceUnboxNamed, Target: expected}
		return expected
	}
	// Narrowed Option<KNamed> -> primitive
	if got.Kind == types.KOption && got.Elem.Kind == types.KNamed && got.Elem.Base == expected.Kind {
		if id, ok := expr.(*ast.IdentExpr); ok {
			if s, exists := sc.vars[id.Name]; exists && s.narrowedNonNone {
				ec.cp.NarrowedIdents[id] = got.Elem
				ec.cp.Coercions[expr] = Coercion{Kind: CoerceUnboxNamed, Target: expected}
				return expected
			}
		}
	}
	// Checked int literal -> float64
	if got.Kind == types.KInt && expected.Kind == types.KFloat {
		if _, isConst := ec.evalConst(expr, sc); isConst {
			ec.cp.Coercions[expr] = Coercion{Kind: CoerceIntToFloat, Target: expected}
			return expected
		}
	}
	// Primitive/constant -> sealed named union/refined type (e.g. "light" -> Theme, 8080 -> Port, "hi " + x -> NonEmpty)
	if expected.Kind == types.KNamed {
		if ec.canBox(expr, got, expected, sc, true) {
			ec.cp.Coercions[expr] = Coercion{Kind: CoerceBoxNamed, Target: expected}
			return expected
		}
		return expected
	}
	// Empty list / empty map taking contextual element type
	if ll, ok := expr.(*ast.ListLitExpr); ok && len(ll.Elems) == 0 && expected.Kind == types.KList {
		ec.cp.ExprTypes[expr] = expected
		ec.cp.Coercions[expr] = Coercion{Kind: CoerceEmptyList, Target: expected}
		return expected
	}
	if ml, ok := expr.(*ast.MapLitExpr); ok && len(ml.Entries) == 0 && expected.Kind == types.KMap {
		ec.cp.ExprTypes[expr] = expected
		ec.cp.Coercions[expr] = Coercion{Kind: CoerceEmptyMap, Target: expected}
		return expected
	}

	ec.err(expr.GetPos(), "E_TYPE_MISMATCH", "type", diag.CatCodeFix, ec.symName(), "",
		"type mismatch: expected %s, got %s", expected.String(), got.String())
	return expected
}

func (ec *envChecker) canBox(expr ast.Expr, got, target *types.Type, sc *scope, emitErr bool) bool {
	if got.Kind == types.KNamed && got.Name != target.Name {
		// Allow guaranteed non-empty named string (e.g. Username) into pure NonEmpty
		if target.IsOnlyNonEmpty() && got.GuaranteesNonEmpty() {
			return true
		}
		if emitErr {
			ec.err(expr.GetPos(), "E_NOMINAL_MISMATCH", "type", diag.CatCodeFix, ec.symName(),
				fmt.Sprintf("Convert explicitly via %s.parse(value)", target.Name),
				"cannot implicitly mix distinct named types %s and %s", got.Name, target.Name)
		}
		return false
	}
	baseCompat := got.Kind == target.Base || (got.Kind == types.KInt && target.Base == types.KFloat)
	if !baseCompat {
		if emitErr {
			ec.err(expr.GetPos(), "E_TYPE_MISMATCH", "type", diag.CatCodeFix, ec.symName(), "",
				"type mismatch: expected %s (%s), got %s", target.Name, types.PrimitiveName(target.Base), got.String())
		}
		return false
	}
	if cv, isConst := ec.evalConst(expr, sc); isConst {
		var ok bool
		var reason string
		switch cv.Kind {
		case ast.LitString:
			ok, reason = target.CheckString(cv.Str)
		case ast.LitInt:
			ok, reason = target.CheckInt(cv.Int)
		case ast.LitFloat:
			ok, reason = target.CheckFloat(cv.Float)
		}
		if ok {
			return true
		}
		if emitErr {
			ec.err(expr.GetPos(), "E_REFINEMENT", "refinement", diag.CatCodeFix, ec.symName(),
				fmt.Sprintf("Provide a literal matching %s or validate dynamic input with %s.parse(...)", target.DescribeRule(), target.Name),
				"%s", reason)
		}
		return false
	}
	if target.IsOnlyNonEmpty() && ec.isGuaranteedNonEmpty(expr, sc) {
		return true
	}
	if emitErr {
		ec.err(expr.GetPos(), "E_UNVERIFIED", "refinement", diag.CatCodeFix, ec.symName(),
			fmt.Sprintf("Validate through `%s.parse(expr)?` before passing as %s", target.Name, target.Name),
			"cannot implicitly treat unverified %s as %s", got.String(), target.Name)
	}
	return false
}

func (ec *envChecker) inferExpr(expr ast.Expr, expected *types.Type, sc *scope) *types.Type {
	switch x := expr.(type) {
	case *ast.LitExpr:
		switch x.Lit.Kind {
		case ast.LitString:
			return types.TString
		case ast.LitInt:
			if x.Lit.Raw != "" {
				bi, ok := new(big.Int).SetString(x.Lit.Raw, 10)
				if !ok || !bi.IsInt64() {
					ec.err(x.Lit.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, ec.symName(),
						fmt.Sprintf("Keep integer constants within %d..%d", math.MinInt64, math.MaxInt64),
						"integer literal %s overflows int64", x.Lit.Raw)
					return types.TInvalid
				}
				x.Lit.Int = bi.Int64()
			}
			return types.TInt
		case ast.LitFloat:
			return types.TFloat
		case ast.LitBool:
			return types.TBool
		}

	case *ast.InterpExpr:
		for _, part := range x.Parts {
			if part.IsExpr {
				pt := ec.checkExpr(part.Expr, nil, sc)
				pt = ec.unwrapIfNarrowed(part.Expr, pt, sc)
				if pt.Kind == types.KResult {
					ec.err(part.Expr.GetPos(), "E_UNHANDLED_RESULT", "error-handling", diag.CatCodeFix, ec.symName(),
						"Propagate with `?` or unpack with `match` before interpolating",
						"cannot interpolate unhandled Result value (%s); errors cannot be silently discarded", pt.String())
				}
			}
		}
		return types.TString

	case *ast.IdentExpr:
		if x.Name == "None" {
			if expected != nil && expected.Kind == types.KOption {
				return expected
			}
			ec.err(x.Pos, "E_AMBIGUOUS_NONE", "type", diag.CatCodeFix, ec.symName(),
				"Add a type annotation (e.g. `let x: User? = None`)",
				"cannot infer type of bare `None` without context")
			return types.TInvalid
		}
		if s, ok := sc.vars[x.Name]; ok {
			ec.cp.IdentSymID[x] = s.id
			return s.typ
		}
		if ci, ok := ec.cp.Consts[x.Name]; ok && ci.Type != nil {
			return ci.Type
		}
		if _, isSchema := ec.cp.Schemas[x.Name]; isSchema {
			ec.err(x.Pos, "E_SCHEMA_VALUE", "capability", diag.CatContractChange, ec.symName(),
				"Access schema keys via `Schema.path.get()`, `Schema.view(...)`, or `emit Schema.path.set(...)` inside a `flow`",
				"schema %q cannot be passed or stored as a first-class value", x.Name)
			return types.TInvalid
		}
		if _, isFn := ec.cp.Funcs[x.Name]; isFn {
			ec.err(x.Pos, "E_FN_VALUE", "type", diag.CatCodeFix, ec.symName(),
				"Probatio Ire keeps functions first-order so capabilities cannot escape through closures",
				"function %q cannot be used as a value without calling it", x.Name)
			return types.TInvalid
		}
		ec.err(x.Pos, "E_UNDEF", "name", diag.CatCodeFix, ec.symName(), "", "undefined identifier %q", x.Name)
		return types.TInvalid

	case *ast.UnaryExpr:
		xt := ec.unwrapIfNarrowed(x.X, ec.checkExpr(x.X, nil, sc), sc)
		if xt.Kind == types.KInvalid {
			return types.TInvalid
		}
		switch x.Op {
		case "!":
			if xt.Kind != types.KBool {
				ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "operator '!' expects bool, got %s", xt.String())
				return types.TInvalid
			}
			return types.TBool
		case "-":
			pk := xt.PrimitiveKind()
			if pk != types.KInt && pk != types.KFloat {
				ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "unary '-' expects int or float64, got %s", xt.String())
				return types.TInvalid
			}
			ec.evalConstInner(x, sc, true) // trigger overflow error on -(-9223372036854775808)
			if pk == types.KInt {
				return types.TInt
			}
			return types.TFloat
		}

	case *ast.BinaryExpr:
		if x.Op == "&&" || x.Op == "||" {
			lt := ec.checkExpr(x.X, types.TBool, sc)
			skipSc := sc.clone()
			rhsSc := sc.clone()
			if x.Op == "&&" {
				ec.applyCondNarrowing(x.X, rhsSc, sc.clone())
			} else {
				ec.applyCondNarrowing(x.X, sc.clone(), rhsSc)
			}
			rt := ec.checkExpr(x.Y, types.TBool, rhsSc)
			sc.intersectFrom([]*scope{skipSc, rhsSc}, ec.nextValKey)
			if lt.Kind == types.KInvalid || rt.Kind == types.KInvalid {
				return types.TInvalid
			}
			return types.TBool
		}
		if x.Op == "==" || x.Op == "!=" {
			return ec.checkEquality(x, sc)
		}
		lt := ec.unwrapIfNarrowed(x.X, ec.checkExpr(x.X, nil, sc), sc)
		rt := ec.unwrapIfNarrowed(x.Y, ec.checkExpr(x.Y, nil, sc), sc)
		if lt.Kind == types.KInvalid || rt.Kind == types.KInvalid {
			return types.TInvalid
		}
		lp, rp := lt.PrimitiveKind(), rt.PrimitiveKind()
		switch x.Op {
		case "+":
			if lp == types.KString && rp == types.KString {
				return types.TString
			}
			if lp == types.KInt && rp == types.KInt {
				ec.evalConstInner(x, sc, true)
				return types.TInt // arithmetic widens refined ints back to raw int!
			}
			if lp == types.KFloat && rp == types.KFloat {
				return types.TFloat
			}
			ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "operator '+' cannot combine %s and %s", lt.String(), rt.String())
			return types.TInvalid
		case "-", "*", "/", "%":
			if x.Op == "%" && (lp != types.KInt || rp != types.KInt) {
				ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "operator '%%' expects int operands")
				return types.TInvalid
			}
			if x.Op == "/" || x.Op == "%" {
				if rv, ok := ec.evalConst(x.Y, sc); ok {
					if (rv.Kind == ast.LitInt && rv.Int == 0) || (rv.Kind == ast.LitFloat && rv.Float == 0) {
						ec.err(x.Y.GetPos(), "E_DIV_ZERO", "arithmetic", diag.CatCodeFix, ec.symName(), "", "division or modulo by constant zero")
						return types.TInvalid
					}
				}
			}
			if lp == types.KInt && rp == types.KInt {
				ec.evalConstInner(x, sc, true)
				return types.TInt
			}
			if lp == types.KFloat && rp == types.KFloat {
				return types.TFloat
			}
			ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "operator %q cannot combine %s and %s", x.Op, lt.String(), rt.String())
			return types.TInvalid
		case "<", "<=", ">", ">=":
			if (lp == types.KInt && rp == types.KInt) || (lp == types.KFloat && rp == types.KFloat) || (lp == types.KString && rp == types.KString) {
				return types.TBool
			}
			ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "operator %q cannot compare %s and %s", x.Op, lt.String(), rt.String())
			return types.TBool
		}

	case *ast.TryExpr:
		xt := ec.checkExpr(x.X, nil, sc)
		if xt.Kind == types.KInvalid {
			return types.TInvalid
		}
		if ec.curFn == nil {
			ec.err(x.Pos, "E_TRY_CTX", "error-handling", diag.CatCodeFix, "", "", "`?` can only be used inside fn or flow")
			return types.TInvalid
		}
		switch xt.Kind {
		case types.KResult:
			if ec.curFn.Return.Kind != types.KResult {
				ec.err(x.Pos, "E_TRY_RET", "error-handling", diag.CatCodeFix, ec.curFn.Decl.Name,
					"Change the return type to Result<..., Error> or handle with `match`",
					"`?` on Result requires enclosing function to return Result, got %s", ec.curFn.Return.String())
			}
			ec.cp.TryKinds[x] = types.KResult
			// Error path returns immediately, so any proof tags produced by this call become active!
			if call, ok := x.X.(*ast.CallExpr); ok {
				pfs := ec.pendingFacts[call]
				if len(pfs) > 0 {
					skip := make(map[string]bool, len(pfs))
					bases := make([]string, 0, len(pfs))
					for _, tf := range pfs {
						skip[tf.base] = true
						bases = append(bases, tf.base)
					}
					ec.cascadeInvalidateDependents(sc, unionStrings(nil, bases), func(parent string) string {
						return fmt.Sprintf("parent tag %q was re-issued", parent)
					}, skip)
					for _, tf := range pfs {
						sc.tags[tf.factKey] = tf.clone()
						sc.clearTagLoss(tf.factKey, tf.base)
					}
				}
			} else if id, ok := x.X.(*ast.IdentExpr); ok {
				if s, exists := sc.vars[id.Name]; exists && len(s.okTags) > 0 {
					skip := make(map[string]bool, len(s.okTags))
					bases := make([]string, 0, len(s.okTags))
					for _, tf := range s.okTags {
						skip[tf.base] = true
						bases = append(bases, tf.base)
					}
					clearPendingOkTags(sc, id.Name, s.valKey)
					ec.cascadeInvalidateDependents(sc, unionStrings(nil, bases), func(parent string) string {
						return fmt.Sprintf("parent tag %q was re-issued", parent)
					}, skip)
					var transferred []DeferredTagSlot
					for _, tf := range s.okTags {
						sc.tags[tf.factKey] = tf.clone()
						sc.clearTagLoss(tf.factKey, tf.base)
						if s.id > 0 {
							transferred = appendDeferredSlot(transferred, DeferredTagSlot{SymID: s.id, VarName: id.Name, Base: tf.base})
						}
					}
					if len(transferred) > 0 {
						ec.cp.TryTransferredTags[x] = mergeDeferredSlots(ec.cp.TryTransferredTags[x], transferred)
					}
				}
			}
			return xt.Elem
		case types.KOption:
			if ec.curFn.Return.Kind != types.KOption {
				ec.err(x.Pos, "E_TRY_RET", "error-handling", diag.CatCodeFix, ec.curFn.Decl.Name,
					"Change the return type to T? or handle with `match` / `if x != None`",
					"`?` on Option requires enclosing function to return an Option (T?), got %s", ec.curFn.Return.String())
			}
			ec.cp.TryKinds[x] = types.KOption
			return xt.Elem
		default:
			ec.err(x.Pos, "E_TRY_TYPE", "error-handling", diag.CatCodeFix, ec.symName(), "", "`?` expects Result or Option, got %s", xt.String())
			return types.TInvalid
		}

	case *ast.FieldExpr:
		return ec.checkFieldExpr(x, sc)

	case *ast.CallExpr:
		return ec.checkCallExpr(x, expected, sc)

	case *ast.StructLitExpr:
		st, ok := ec.cp.Structs[x.Name]
		if !ok {
			ec.err(x.Pos, "E_UNKNOWN_STRUCT", "type", diag.CatCodeFix, ec.symName(), "", "unknown struct %q", x.Name)
			return types.TInvalid
		}
		provided := make(map[string]bool)
		for _, fi := range x.Fields {
			if provided[fi.Name] {
				ec.err(fi.Pos, "E_DUP_FIELD", "struct", diag.CatCodeFix, ec.symName(), "", "duplicate field %q in %s literal", fi.Name, x.Name)
				continue
			}
			sf, exists := st.FieldMap[fi.Name]
			if !exists {
				ec.err(fi.Pos, "E_UNKNOWN_FIELD", "struct", diag.CatCodeFix, ec.symName(), "", "struct %s has no field %q", x.Name, fi.Name)
				continue
			}
			provided[fi.Name] = true
			ec.checkExpr(fi.Value, sf.Type, sc)
		}
		for _, sf := range st.Fields {
			if !provided[sf.Name] {
				ec.err(x.Pos, "E_MISSING_FIELD", "struct", diag.CatCodeFix, ec.symName(),
					fmt.Sprintf("Specify `%s: ...` explicitly (Probatio Ire forbids implicit Go zero values)", sf.Name),
					"missing required field %q in struct literal %s", sf.Name, x.Name)
			}
		}
		return st

	case *ast.WithExpr:
		bt := ec.checkExpr(x.Base, nil, sc)
		if bt.Kind == types.KOption {
			if id, ok := x.Base.(*ast.IdentExpr); ok && sc.vars[id.Name].narrowedNonNone {
				ec.cp.NarrowedIdents[id] = bt.Elem
				bt = bt.Elem
			}
		}
		if bt.Kind != types.KStruct {
			if bt.Kind != types.KInvalid {
				ec.err(x.Pos, "E_WITH_TYPE", "struct", diag.CatCodeFix, ec.symName(), "", "`with` update requires a struct value, got %s", bt.String())
			}
			return types.TInvalid
		}
		for _, u := range x.Updates {
			sf, exists := bt.FieldMap[u.Name]
			if !exists {
				ec.err(u.Pos, "E_UNKNOWN_FIELD", "struct", diag.CatCodeFix, ec.symName(), "", "struct %s has no field %q", bt.Name, u.Name)
				continue
			}
			ec.checkExpr(u.Value, sf.Type, sc)
		}
		return bt

	case *ast.ListLitExpr:
		var elemExp *types.Type
		if expected != nil && expected.Kind == types.KList {
			elemExp = expected.Elem
		}
		if len(x.Elems) == 0 {
			if elemExp != nil {
				return types.List(elemExp)
			}
			ec.err(x.Pos, "E_AMBIGUOUS_LIST", "type", diag.CatCodeFix, ec.symName(),
				"Annotate empty lists explicitly, e.g. `let xs: List<string> = []`",
				"cannot infer element type of empty list literal")
			return types.TInvalid
		}
		firstT := ec.checkExpr(x.Elems[0], elemExp, sc)
		if elemExp == nil {
			elemExp = firstT
		}
		for _, el := range x.Elems[1:] {
			ec.checkExpr(el, elemExp, sc)
		}
		return types.List(elemExp)

	case *ast.MapLitExpr:
		var valExp *types.Type
		if expected != nil && expected.Kind == types.KMap {
			valExp = expected.Elem
		}
		if len(x.Entries) == 0 {
			if valExp != nil {
				return types.Map(valExp)
			}
			ec.err(x.Pos, "E_AMBIGUOUS_MAP", "type", diag.CatCodeFix, ec.symName(),
				"Annotate empty maps explicitly, e.g. `let m: Map<string, int> = {}`",
				"cannot infer value type of empty map literal")
			return types.TInvalid
		}
		for i, ent := range x.Entries {
			ec.checkExpr(ent.Key, types.TString, sc)
			vt := ec.checkExpr(ent.Value, valExp, sc)
			if i == 0 && valExp == nil {
				valExp = vt
			}
		}
		return types.Map(valExp)

	case *ast.MatchExpr:
		return ec.checkMatchValue(x, expected, sc)
	}
	return types.TInvalid
}

func (ec *envChecker) checkEquality(x *ast.BinaryExpr, sc *scope) *types.Type {
	if isNoneExpr(x.Y) {
		lt := ec.checkExpr(x.X, nil, sc)
		if lt.Kind != types.KOption && lt.Kind != types.KInvalid {
			ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "cannot compare non-optional %s with None", lt.String())
		}
		ec.cp.ExprTypes[x.Y] = lt
		return types.TBool
	}
	if isNoneExpr(x.X) {
		rt := ec.checkExpr(x.Y, nil, sc)
		if rt.Kind != types.KOption && rt.Kind != types.KInvalid {
			ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "cannot compare None with non-optional %s", rt.String())
		}
		ec.cp.ExprTypes[x.X] = rt
		return types.TBool
	}
	var lt, rt *types.Type
	if !isContextualCtor(x.X) && isContextualCtor(x.Y) {
		lt = ec.checkExpr(x.X, nil, sc)
		rt = ec.checkExpr(x.Y, lt, sc)
	} else if isContextualCtor(x.X) && !isContextualCtor(x.Y) {
		rt = ec.checkExpr(x.Y, nil, sc)
		lt = ec.checkExpr(x.X, rt, sc)
	} else {
		lt = ec.checkExpr(x.X, nil, sc)
		rt = ec.checkExpr(x.Y, nil, sc)
	}
	if lt.Kind == types.KInvalid || rt.Kind == types.KInvalid {
		return types.TBool
	}
	if lt.Kind == types.KOption && rt.Kind != types.KOption {
		lt = ec.unwrapIfNarrowed(x.X, lt, sc)
	} else if rt.Kind == types.KOption && lt.Kind != types.KOption {
		rt = ec.unwrapIfNarrowed(x.Y, rt, sc)
	}
	if !isComparableType(lt) {
		ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "Compare individual scalar fields or lengths instead", "type %s does not support equality operator %q", lt.String(), x.Op)
		return types.TBool
	}
	if !isComparableType(rt) {
		ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "Compare individual scalar fields or lengths instead", "type %s does not support equality operator %q", rt.String(), x.Op)
		return types.TBool
	}
	if lt.Kind == types.KNamed && rt.Kind == types.KNamed && lt.Name != rt.Name {
		ec.err(x.Pos, "E_NOMINAL_MISMATCH", "type", diag.CatCodeFix, ec.symName(), "",
			"cannot compare distinct named types %s and %s directly", lt.Name, rt.Name)
		return types.TBool
	}
	if lt.Kind == types.KNamed && lt.IsUnion {
		if cv, ok := ec.evalConst(x.Y, sc); ok && !constMatchesUnion(lt, cv) {
			ec.err(x.Y.GetPos(), "E_IMPOSSIBLE_CMP", "dead-case", diag.CatCodeFix, ec.symName(), "",
				"comparison %s can never match union %s (%s)", formatConstVal(cv), lt.Name, lt.DescribeRule())
		}
	}
	if rt.Kind == types.KNamed && rt.IsUnion {
		if cv, ok := ec.evalConst(x.X, sc); ok && !constMatchesUnion(rt, cv) {
			ec.err(x.X.GetPos(), "E_IMPOSSIBLE_CMP", "dead-case", diag.CatCodeFix, ec.symName(), "",
				"comparison %s can never match union %s (%s)", formatConstVal(cv), rt.Name, rt.DescribeRule())
		}
	}
	if !types.Equal(lt, rt) && !isNamedBaseScalarCompat(lt, rt) {
		ec.err(x.Pos, "E_OP_TYPE", "type", diag.CatCodeFix, ec.symName(), "", "cannot compare %s and %s", lt.String(), rt.String())
	}
	return types.TBool
}

func isContextualCtor(e ast.Expr) bool {
	c, ok := e.(*ast.CallExpr)
	if !ok {
		return false
	}
	id, ok := c.Fun.(*ast.IdentExpr)
	if !ok {
		return false
	}
	return id.Name == "Some" || id.Name == "Ok" || id.Name == "Err"
}

func rootIdentName(e ast.Expr) string {
	for {
		fe, ok := e.(*ast.FieldExpr)
		if !ok {
			break
		}
		e = fe.X
	}
	if id, ok := e.(*ast.IdentExpr); ok {
		return id.Name
	}
	return ""
}

func (ec *envChecker) isLocalOrConst(name string, sc *scope) bool {
	if sc != nil {
		if _, ok := sc.vars[name]; ok {
			return true
		}
	}
	_, isConst := ec.cp.Consts[name]
	return isConst
}

func (ec *envChecker) checkFieldExpr(x *ast.FieldExpr, sc *scope) *types.Type {
	if !ec.isLocalOrConst(rootIdentName(x), sc) {
		if schema, path, ok := flattenSchemaChain(x, ec.cp.Schemas); ok {
			ec.err(x.Pos, "E_SCHEMA_READ_SYNTAX", "capability", diag.CatCodeFix, ec.symName(),
				fmt.Sprintf("Call `%s.%s.get()?` inside a `flow` to read this key", schema.Name, path),
				"schema key %s.%s must be read via .get()", schema.Name, path)
			return types.TInvalid
		}
	}
	bt := ec.checkExpr(x.X, nil, sc)
	if bt.Kind == types.KInvalid {
		return types.TInvalid
	}
	if bt.Kind == types.KOption {
		if id, ok := x.X.(*ast.IdentExpr); ok && sc.vars[id.Name].narrowedNonNone {
			ec.cp.NarrowedIdents[id] = bt.Elem
			bt = bt.Elem
		} else {
			ec.err(x.Pos, "E_NULL_SAFETY", "null-safety", diag.CatCodeFix, ec.symName(),
				"Check `if x != None` (or `if x == None { return ... }`) before reading field ."+x.Field,
				"cannot access field .%s on optional type %s", x.Field, bt.String())
			return types.TInvalid
		}
	}
	if bt.Kind == types.KStruct {
		sf, exists := bt.FieldMap[x.Field]
		if !exists {
			ec.err(x.Pos, "E_UNKNOWN_FIELD", "struct", diag.CatCodeFix, ec.symName(), "", "struct %s has no field %q", bt.Name, x.Field)
			return types.TInvalid
		}
		return sf.Type
	}
	if bt.Kind == types.KNamed && x.Field == "raw" {
		return &types.Type{Kind: bt.Base, Name: types.PrimitiveName(bt.Base)}
	}
	ec.err(x.Pos, "E_UNKNOWN_FIELD", "type", diag.CatCodeFix, ec.symName(), "", "type %s has no field %q", bt.String(), x.Field)
	return types.TInvalid
}

// --- Exact constant evaluation with int64 overflow detection ---

func (ec *envChecker) evalConst(expr ast.Expr, sc *scope) (*ConstVal, bool) {
	return ec.evalConstInner(expr, sc, false)
}

func (ec *envChecker) evalConstInner(expr ast.Expr, sc *scope, reportOverflow bool) (*ConstVal, bool) {
	switch x := expr.(type) {
	case *ast.LitExpr:
		if x.Lit.Kind == ast.LitInt && x.Lit.Raw != "" {
			bi, ok := new(big.Int).SetString(x.Lit.Raw, 10)
			if !ok || !bi.IsInt64() {
				return nil, false
			}
			return &ConstVal{Kind: ast.LitInt, Int: bi.Int64()}, true
		}
		return litToConst(x.Lit), true
	case *ast.IdentExpr:
		if sc != nil {
			if s, ok := sc.vars[x.Name]; ok {
				if s.constVal != nil {
					return s.constVal, true
				}
				return nil, false
			}
		}
		if ci, ok := ec.cp.Consts[x.Name]; ok && ci.Value != nil {
			return ci.Value, true
		}
	case *ast.UnaryExpr:
		v, ok := ec.evalConstInner(x.X, sc, reportOverflow)
		if !ok {
			return nil, false
		}
		if x.Op == "!" && v.Kind == ast.LitBool {
			return &ConstVal{Kind: ast.LitBool, Bool: !v.Bool}, true
		}
		if x.Op == "-" && v.Kind == ast.LitInt {
			res := new(big.Int).Neg(big.NewInt(v.Int))
			if !res.IsInt64() {
				if reportOverflow {
					ec.err(x.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, ec.symName(), "", "negation of %d overflows int64", v.Int)
				}
				return nil, false
			}
			return &ConstVal{Kind: ast.LitInt, Int: res.Int64()}, true
		}
		if x.Op == "-" && v.Kind == ast.LitFloat {
			return &ConstVal{Kind: ast.LitFloat, Float: -v.Float}, true
		}
	case *ast.BinaryExpr:
		lv, ok1 := ec.evalConstInner(x.X, sc, false)
		rv, ok2 := ec.evalConstInner(x.Y, sc, false)
		if !ok1 || !ok2 {
			return nil, false
		}
		if x.Op == "+" && lv.Kind == ast.LitString && rv.Kind == ast.LitString {
			return &ConstVal{Kind: ast.LitString, Str: lv.Str + rv.Str}, true
		}
		if lv.Kind == ast.LitInt && rv.Kind == ast.LitInt {
			lb, rb := big.NewInt(lv.Int), big.NewInt(rv.Int)
			var out *big.Int
			switch x.Op {
			case "+":
				out = new(big.Int).Add(lb, rb)
			case "-":
				out = new(big.Int).Sub(lb, rb)
			case "*":
				out = new(big.Int).Mul(lb, rb)
			case "/":
				if rv.Int == 0 {
					return nil, false
				}
				out = new(big.Int).Quo(lb, rb)
			case "%":
				if rv.Int == 0 {
					return nil, false
				}
				if lv.Int == math.MinInt64 && rv.Int == -1 {
					if reportOverflow {
						ec.err(x.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, ec.symName(),
							"Result exceeds signed 64-bit integer range",
							"constant expression %d %% %d overflows int64", lv.Int, rv.Int)
					}
					return nil, false
				}
				out = new(big.Int).Rem(lb, rb)
			default:
				return nil, false
			}
			if !out.IsInt64() {
				if reportOverflow {
					ec.err(x.Pos, "E_OVERFLOW", "overflow", diag.CatCodeFix, ec.symName(),
						"Result exceeds signed 64-bit integer range",
						"constant expression %d %s %d overflows int64", lv.Int, x.Op, rv.Int)
				}
				return nil, false
			}
			return &ConstVal{Kind: ast.LitInt, Int: out.Int64()}, true
		}
		if lv.Kind == ast.LitFloat && rv.Kind == ast.LitFloat {
			var f float64
			switch x.Op {
			case "+":
				f = lv.Float + rv.Float
			case "-":
				f = lv.Float - rv.Float
			case "*":
				f = lv.Float * rv.Float
			case "/":
				if rv.Float == 0 {
					return nil, false
				}
				f = lv.Float / rv.Float
			default:
				return nil, false
			}
			if math.IsNaN(f) || math.IsInf(f, 0) {
				return nil, false
			}
			return &ConstVal{Kind: ast.LitFloat, Float: f}, true
		}
	}
	return nil, false
}

func (ec *envChecker) isGuaranteedNonEmpty(expr ast.Expr, sc *scope) bool {
	if cv, ok := ec.evalConstInner(expr, sc, false); ok && cv.Kind == ast.LitString {
		return cv.Str != ""
	}
	switch x := expr.(type) {
	case *ast.InterpExpr:
		for _, p := range x.Parts {
			if !p.IsExpr && p.Text != "" {
				return true
			}
			if p.IsExpr && ec.isGuaranteedNonEmpty(p.Expr, sc) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if x.Op == "+" {
			return ec.isGuaranteedNonEmpty(x.X, sc) || ec.isGuaranteedNonEmpty(x.Y, sc)
		}
	case *ast.IdentExpr:
		if s, ok := sc.vars[x.Name]; ok {
			return s.nonEmpty || s.typ.GuaranteesNonEmpty()
		}
		if ci, ok := ec.cp.Consts[x.Name]; ok {
			return ci.Type.GuaranteesNonEmpty()
		}
	case *ast.FieldExpr:
		if t := ec.cp.ExprTypes[x]; t != nil {
			return t.GuaranteesNonEmpty()
		}
	case *ast.CallExpr:
		if t := ec.cp.ExprTypes[x]; t != nil {
			return t.GuaranteesNonEmpty()
		}
	}
	return false
}
