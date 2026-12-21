package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"strings"
)

func (v *verifier) auditRawInt64Arith(cp *checkedPkg, root ast.Node, fspec manifestFunc, rtImport, sealedImport string, typeBounds map[string]bigInterval, globalBounds map[types.Object]bigInterval) {
	if root == nil {
		return
	}
	addressed := collectAddressedObjects(root, cp.info)
	mutable := addressed
	emitFails := true
	var loopContEnvs [][]*arithEnv
	initEnv := newArithEnv()
	for obj, iv := range globalBounds {
		initEnv.bounds[ivKey{obj: obj}] = bigInterval{lo: new(big.Int).Set(iv.lo), hi: new(big.Int).Set(iv.hi)}
	}

	exprKeyOf := func(e ast.Expr) (ivKey, bool) {
		e = unwrapParens(e)
		switch x := e.(type) {
		case *ast.Ident:
			obj := cp.info.Uses[x]
			if obj != nil && !mutable[obj] {
				return ivKey{obj: obj}, true
			}
		case *ast.CallExpr:
			if len(x.Args) == 0 {
				if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Value" {
					if rid, ok := unwrapParens(sel.X).(*ast.Ident); ok {
						obj := cp.info.Uses[rid]
						if obj != nil && !mutable[obj] {
							return ivKey{obj: obj, value: true}, true
						}
					}
				}
			}
		}
		return ivKey{}, false
	}

	constBigInt := func(e ast.Expr) (*big.Int, bool) {
		tv, ok := cp.info.Types[e]
		if !ok || tv.Value == nil {
			return nil, false
		}
		val := constant.ToInt(tv.Value)
		if val.Kind() != constant.Int {
			return nil, false
		}
		iv, ok := new(big.Int).SetString(val.ExactString(), 0)
		return iv, ok
	}

	var evalExpr func(e ast.Expr, env *arithEnv) bigInterval
	evalExpr = func(e ast.Expr, env *arithEnv) bigInterval {
		e = unwrapParens(e)
		if c, ok := constBigInt(e); ok {
			return pointInterval(c)
		}
		if k, ok := exprKeyOf(e); ok {
			if iv, has := env.bounds[k]; has {
				return iv
			}
			if k.value {
				if nm, ok := types.Unalias(k.obj.Type()).(*types.Named); ok && nm.Obj().Pkg() != nil && nm.Obj().Pkg().Path() == sealedImport {
					if tb, has := typeBounds[nm.Obj().Name()]; has {
						return tb
					}
				}
			}
		}
		switch x := e.(type) {
		case *ast.CallExpr:
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok && len(x.Args) == 0 {
				if sel.Sel.Name == "Value" {
					if tv, ok := cp.info.Types[sel.X]; ok {
						if nm, ok := types.Unalias(tv.Type).(*types.Named); ok && nm.Obj().Pkg() != nil && nm.Obj().Pkg().Path() == sealedImport {
							if tb, has := typeBounds[nm.Obj().Name()]; has {
								return tb
							}
						}
					}
				}
				if sel.Sel.Name == "Len" {
					if fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func); ok && fnObj.Pkg() != nil && fnObj.Pkg().Path() == rtImport {
						return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxInt64)}
					}
				}
			}
			if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok {
				if fnObj, ok := cp.info.Uses[sel.Sel].(*types.Func); ok && fnObj.Pkg() != nil && fnObj.Pkg().Path() == rtImport {
					if fSig, ok := fnObj.Type().(*types.Signature); ok && fSig.Recv() == nil {
						switch sel.Sel.Name {
						case "RuneLen":
							if len(x.Args) == 1 {
								return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxInt64)}
							}
						case "SafeAdd":
							if len(x.Args) == 2 {
								return evalExpr(x.Args[0], env).add(evalExpr(x.Args[1], env)).intersect(fullInt64Interval())
							}
						case "SafeSub":
							if len(x.Args) == 2 {
								return evalExpr(x.Args[0], env).sub(evalExpr(x.Args[1], env)).intersect(fullInt64Interval())
							}
						case "SafeMul":
							if len(x.Args) == 2 {
								return evalExpr(x.Args[0], env).mul(evalExpr(x.Args[1], env)).intersect(fullInt64Interval())
							}
						case "SafeNeg":
							if len(x.Args) == 1 {
								return evalExpr(x.Args[0], env).neg().intersect(fullInt64Interval())
							}
						}
					}
				}
			}
			if id, ok := unwrapParens(x.Fun).(*ast.Ident); ok {
				if bi, ok := cp.info.Uses[id].(*types.Builtin); ok && (bi.Name() == "len" || bi.Name() == "cap") {
					return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxInt64)}
				}
			}
			if len(x.Args) == 1 {
				if tv, ok := cp.info.Types[x.Fun]; ok && tv.IsType() {
					if dstRange, isInt := intTypeBounds(cp.info.Types[x].Type); isInt {
						srcIV := evalExpr(x.Args[0], env)
						if fitsInterval(srcIV, dstRange) {
							return srcIV
						}
						return dstRange
					}
				}
			}
		case *ast.UnaryExpr:
			sub := evalExpr(x.X, env)
			switch x.Op {
			case token.ADD:
				return sub
			case token.SUB:
				return sub.neg()
			}
		case *ast.BinaryExpr:
			l := evalExpr(x.X, env)
			r := evalExpr(x.Y, env)
			switch x.Op {
			case token.ADD:
				return l.add(r)
			case token.SUB:
				iv := l.sub(r)
				if lk, ok1 := exprKeyOf(x.X); ok1 {
					if rk, ok2 := exprKeyOf(x.Y); ok2 {
						if ub, ok := env.diffs[diffPair{x: lk, y: rk}]; ok {
							iv = iv.intersect(bigInterval{lo: iv.lo, hi: ub})
						}
						if lbNeg, ok := env.diffs[diffPair{x: rk, y: lk}]; ok {
							iv = iv.intersect(bigInterval{lo: new(big.Int).Neg(lbNeg), hi: iv.hi})
						}
					}
				}
				return iv
			case token.MUL:
				return l.mul(r)
			case token.QUO:
				if !r.contains(bigZero) {
					cands := []*big.Int{
						new(big.Int).Quo(l.lo, r.lo),
						new(big.Int).Quo(l.lo, r.hi),
						new(big.Int).Quo(l.hi, r.lo),
						new(big.Int).Quo(l.hi, r.hi),
					}
					lo, hi := cands[0], cands[0]
					for _, q := range cands[1:] {
						if q.Cmp(lo) < 0 {
							lo = q
						}
						if q.Cmp(hi) > 0 {
							hi = q
						}
					}
					return bigInterval{lo: lo, hi: hi}
				}
			case token.REM:
				if !r.contains(bigZero) {
					absLo := new(big.Int).Abs(r.lo)
					absHi := new(big.Int).Abs(r.hi)
					maxAbs := absLo
					if absHi.Cmp(maxAbs) > 0 {
						maxAbs = absHi
					}
					bound := new(big.Int).Sub(maxAbs, bigOne)
					if bound.Sign() < 0 {
						return pointInterval(bigZero)
					}
					return bigInterval{lo: new(big.Int).Neg(bound), hi: bound}
				}
			}
		}
		if b, isInt := intTypeBounds(cp.info.Types[e].Type); isInt {
			return b
		}
		return fullInt64Interval()
	}

	var refineCondRec func(cond ast.Expr, truth bool, env *arithEnv, depth int)
	refineCond := func(cond ast.Expr, truth bool, env *arithEnv) {
		refineCondRec(cond, truth, env, 0)
	}
	negateOp := func(op token.Token) (token.Token, bool) {
		switch op {
		case token.EQL:
			return token.NEQ, true
		case token.NEQ:
			return token.EQL, true
		case token.LSS:
			return token.GEQ, true
		case token.LEQ:
			return token.GTR, true
		case token.GTR:
			return token.LEQ, true
		case token.GEQ:
			return token.LSS, true
		}
		return token.ILLEGAL, false
	}
	flipOp := func(op token.Token) token.Token {
		switch op {
		case token.LSS:
			return token.GTR
		case token.LEQ:
			return token.GEQ
		case token.GTR:
			return token.LSS
		case token.GEQ:
			return token.LEQ
		}
		return op
	}
	refineCondRec = func(cond ast.Expr, truth bool, env *arithEnv, depth int) {
		if depth > 16 {
			return
		}
		cond = unwrapParens(cond)
		switch c := cond.(type) {
		case *ast.Ident:
			if obj := cp.info.Uses[c]; obj != nil && !mutable[obj] {
				if entry, ok := env.boolConds[obj]; ok {
					refineCondRec(entry.expr, truth, env, depth+1)
				}
			}
		case *ast.UnaryExpr:
			if c.Op == token.NOT {
				refineCondRec(c.X, !truth, env, depth+1)
			}
		case *ast.BinaryExpr:
			if c.Op == token.LAND && truth {
				refineCondRec(c.X, true, env, depth+1)
				refineCondRec(c.Y, true, env, depth+1)
				return
			}
			if c.Op == token.LOR && !truth {
				refineCondRec(c.X, false, env, depth+1)
				refineCondRec(c.Y, false, env, depth+1)
				return
			}
			op := c.Op
			if !truth {
				nop, ok := negateOp(op)
				if !ok {
					return
				}
				op = nop
			}
			applyCmp := func(k ivKey, cmpOp token.Token, val *big.Int) {
				// Seed base type bound before tightening.
				env.tighten(k, evalExpr(c.X, env))
				switch cmpOp {
				case token.EQL:
					env.tighten(k, pointInterval(val))
				case token.NEQ:
					if val.Sign() == 0 {
						env.neqZero[k] = true
						cur := env.get(k)
						if cur.lo.Sign() == 0 {
							env.tighten(k, bigInterval{lo: bigOne, hi: cur.hi})
						} else if cur.hi.Sign() == 0 {
							env.tighten(k, bigInterval{lo: cur.lo, hi: bigNegOne})
						}
					} else if val.Cmp(bigNegOne) == 0 {
						env.neqNegOne[k] = true
					}
				case token.LSS:
					env.tighten(k, bigInterval{lo: bigMinInt64, hi: new(big.Int).Sub(val, bigOne)})
				case token.LEQ:
					env.tighten(k, bigInterval{lo: bigMinInt64, hi: val})
				case token.GTR:
					env.tighten(k, bigInterval{lo: new(big.Int).Add(val, bigOne), hi: bigMaxInt64})
				case token.GEQ:
					env.tighten(k, bigInterval{lo: val, hi: bigMaxInt64})
				}
			}
			lk, hasL := exprKeyOf(c.X)
			rk, hasR := exprKeyOf(c.Y)
			lc, hasLC := constBigInt(c.X)
			rc, hasRC := constBigInt(c.Y)
			if hasL && hasRC {
				applyCmp(lk, op, rc)
				return
			}
			if hasR && hasLC {
				env.tighten(rk, evalExpr(c.Y, env))
				fop := flipOp(op)
				switch fop {
				case token.EQL:
					env.tighten(rk, pointInterval(lc))
				case token.NEQ:
					if lc.Sign() == 0 {
						env.neqZero[rk] = true
					} else if lc.Cmp(bigNegOne) == 0 {
						env.neqNegOne[rk] = true
					}
				case token.LSS:
					env.tighten(rk, bigInterval{lo: bigMinInt64, hi: new(big.Int).Sub(lc, bigOne)})
				case token.LEQ:
					env.tighten(rk, bigInterval{lo: bigMinInt64, hi: lc})
				case token.GTR:
					env.tighten(rk, bigInterval{lo: new(big.Int).Add(lc, bigOne), hi: bigMaxInt64})
				case token.GEQ:
					env.tighten(rk, bigInterval{lo: lc, hi: bigMaxInt64})
				}
				return
			}
			if hasL && hasR {
				env.tighten(lk, evalExpr(c.X, env))
				env.tighten(rk, evalExpr(c.Y, env))
				switch op {
				case token.EQL:
					env.addDiff(lk, rk, bigZero)
					env.addDiff(rk, lk, bigZero)
				case token.LEQ:
					env.addDiff(lk, rk, bigZero)
				case token.LSS:
					env.addDiff(lk, rk, bigNegOne)
				case token.GEQ:
					env.addDiff(rk, lk, bigZero)
				case token.GTR:
					env.addDiff(rk, lk, bigNegOne)
				}
			}
		}
	}

	var checkExpr func(e ast.Expr, env *arithEnv)
	var walkStmt func(st ast.Stmt, env *arithEnv)
	var walkStmts func(list []ast.Stmt, env *arithEnv)

	checkExpr = func(e ast.Expr, env *arithEnv) {
		if e == nil || env.unreach {
			return
		}
		if be, ok := e.(*ast.BinaryExpr); ok && cp.info.Types[be].Value == nil {
			if dstRange, isInt := intTypeBounds(cp.info.Types[be].Type); isInt {
				checkExpr(be.X, env)
				checkExpr(be.Y, env)
				switch be.Op {
				case token.ADD, token.SUB, token.MUL:
					res := evalExpr(be, env)
					if !fitsInterval(res, dstRange) && emitFails {
						v.addFail("UNCHECKED_INT_ARITH", v.locOf(be.Pos()), "raw integer %s (%s) in %s is not provably free of overflow without rt.Safe*", be.Op, cp.info.Types[be].Type, fspec.Name)
					}
					return
				case token.QUO, token.REM:
					l := evalExpr(be.X, env)
					r := evalExpr(be.Y, env)
					rk, hasRK := exprKeyOf(be.Y)
					nonZero := !r.contains(bigZero) || (hasRK && env.neqZero[rk])
					noMinNegOne := dstRange.lo.Sign() >= 0 || l.lo.Cmp(dstRange.lo) > 0 || !r.contains(bigNegOne) || (hasRK && env.neqNegOne[rk])
					if (!nonZero || !noMinNegOne) && emitFails {
						v.addFail("UNCHECKED_INT_ARITH", v.locOf(be.Pos()), "raw integer %s (%s) in %s is not provably safe from zero division or overflow without rt.Safe*", be.Op, cp.info.Types[be].Type, fspec.Name)
					}
					return
				}
			}
		}
		if be, ok := e.(*ast.BinaryExpr); ok && (be.Op == token.LAND || be.Op == token.LOR) {
			checkExpr(be.X, env)
			rhsEnv := env.clone()
			refineCond(be.X, be.Op == token.LAND, rhsEnv)
			checkExpr(be.Y, rhsEnv)
			return
		}
		if ue, ok := e.(*ast.UnaryExpr); ok && ue.Op == token.SUB && cp.info.Types[ue].Value == nil {
			if dstRange, isInt := intTypeBounds(cp.info.Types[ue].Type); isInt {
				checkExpr(ue.X, env)
				if !fitsInterval(evalExpr(ue, env), dstRange) && emitFails {
					v.addFail("UNCHECKED_INT_ARITH", v.locOf(ue.Pos()), "raw integer unary negation (%s) in %s is not provably free of overflow without rt.SafeNeg", cp.info.Types[ue].Type, fspec.Name)
				}
				return
			}
		}
		switch x := e.(type) {
		case *ast.ParenExpr:
			checkExpr(x.X, env)
		case *ast.BinaryExpr:
			checkExpr(x.X, env)
			checkExpr(x.Y, env)
		case *ast.UnaryExpr:
			checkExpr(x.X, env)
		case *ast.CallExpr:
			checkExpr(x.Fun, env)
			for _, a := range x.Args {
				checkExpr(a, env)
			}
		case *ast.SelectorExpr:
			checkExpr(x.X, env)
		case *ast.IndexExpr:
			checkExpr(x.X, env)
			checkExpr(x.Index, env)
		case *ast.IndexListExpr:
			checkExpr(x.X, env)
			for _, ix := range x.Indices {
				checkExpr(ix, env)
			}
		case *ast.SliceExpr:
			checkExpr(x.X, env)
			checkExpr(x.Low, env)
			checkExpr(x.High, env)
			checkExpr(x.Max, env)
		case *ast.StarExpr:
			checkExpr(x.X, env)
		case *ast.CompositeLit:
			for _, elt := range x.Elts {
				checkExpr(elt, env)
			}
		case *ast.KeyValueExpr:
			checkExpr(x.Key, env)
			checkExpr(x.Value, env)
		case *ast.TypeAssertExpr:
			checkExpr(x.X, env)
		case *ast.FuncLit:
			if x.Body != nil {
				walkStmts(x.Body.List, env.clone())
			}
		}
	}

	walkStmt = func(st ast.Stmt, env *arithEnv) {
		if st == nil || env.unreach {
			return
		}
		switch s := st.(type) {
		case *ast.BlockStmt:
			walkStmts(s.List, env)
		case *ast.ExprStmt:
			checkExpr(s.X, env)
		case *ast.ReturnStmt:
			for _, r := range s.Results {
				checkExpr(r, env)
			}
			env.unreach = true
		case *ast.BranchStmt:
			if s.Tok == token.FALLTHROUGH {
				if emitFails {
					v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "fallthrough statement in %s is outside verified subset", fspec.Name)
				}
				return
			}
			if s.Tok == token.CONTINUE {
				if s.Label != nil {
					if emitFails {
						v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "labeled continue statement in %s is outside verified subset", fspec.Name)
					}
					env.unreach = true
					return
				}
				if len(loopContEnvs) > 0 && !env.unreach {
					top := len(loopContEnvs) - 1
					loopContEnvs[top] = append(loopContEnvs[top], env.clone())
				}
			}
			env.unreach = true
		case *ast.DeclStmt:
			if gd, ok := s.Decl.(*ast.GenDecl); ok {
				for _, spec := range gd.Specs {
					if vs, ok := spec.(*ast.ValueSpec); ok {
						for i, val := range vs.Values {
							checkExpr(val, env)
							if i < len(vs.Names) {
								if obj := cp.info.Defs[vs.Names[i]]; obj != nil && !mutable[obj] {
									env.killBoolCondsFor(obj)
									if dstRange, isInt := intTypeBounds(obj.Type()); isInt {
										iv := evalExpr(val, env)
										if !fitsInterval(iv, dstRange) {
											iv = dstRange
										}
										env.setBound(ivKey{obj: obj}, iv)
									} else if isBoolType(obj.Type()) {
										if deps, ok := collectPureCondDeps(val, cp.info, mutable); ok {
											env.boolConds[obj] = boolCondEntry{expr: val, deps: deps}
										}
									}
								}
							}
						}
					}
				}
			}
		case *ast.AssignStmt:
			for _, lhs := range s.Lhs {
				checkExpr(lhs, env)
			}
			for _, rhs := range s.Rhs {
				checkExpr(rhs, env)
			}
			rhsVals := make([]bigInterval, len(s.Rhs))
			rhsKeys := make([]ivKey, len(s.Rhs))
			rhsHasKey := make([]bool, len(s.Rhs))
			for i, rhs := range s.Rhs {
				rhsVals[i] = evalExpr(rhs, env)
				rhsKeys[i], rhsHasKey[i] = exprKeyOf(rhs)
			}
			for i, lhs := range s.Lhs {
				id, isID := lhs.(*ast.Ident)
				if !isID {
					if root := lhsRootIdent(lhs); root != nil {
						env.killObj(cp.info.Uses[root])
					}
					continue
				}
				var obj types.Object
				if s.Tok == token.DEFINE {
					obj = cp.info.Defs[id]
					if obj == nil {
						obj = cp.info.Uses[id]
					}
				} else {
					obj = cp.info.Uses[id]
				}
				if obj == nil {
					continue
				}
				env.killBoolCondsFor(obj)
				if mutable[obj] {
					continue
				}
				if (s.Tok == token.DEFINE || s.Tok == token.ASSIGN) && len(s.Lhs) == len(s.Rhs) {
					if dstRange, isInt := intTypeBounds(obj.Type()); isInt {
						selfAssign := rhsHasKey[i] && rhsKeys[i].obj == obj
						iv := rhsVals[i]
						if !fitsInterval(iv, dstRange) {
							iv = dstRange
						}
						env.setBound(ivKey{obj: obj}, iv)
						if rhsHasKey[i] && !selfAssign && fitsInterval(rhsVals[i], dstRange) {
							env.addDiff(ivKey{obj: obj}, rhsKeys[i], bigZero)
							env.addDiff(rhsKeys[i], ivKey{obj: obj}, bigZero)
						}
					} else if isBoolType(obj.Type()) {
						if deps, ok := collectPureCondDeps(s.Rhs[i], cp.info, mutable); ok {
							env.boolConds[obj] = boolCondEntry{expr: s.Rhs[i], deps: deps}
						}
					}
				} else {
					env.killObj(obj)
				}
			}
			if (s.Tok == token.ADD_ASSIGN || s.Tok == token.SUB_ASSIGN || s.Tok == token.MUL_ASSIGN || s.Tok == token.QUO_ASSIGN || s.Tok == token.REM_ASSIGN) && len(s.Lhs) == 1 && isAnyIntType(cp.info.Types[s.Lhs[0]].Type) && emitFails {
				v.addFail("UNCHECKED_INT_ARITH", v.locOf(s.Pos()), "raw integer compound assignment %s in %s is forbidden without rt.Safe*", s.Tok, fspec.Name)
			}
		case *ast.IncDecStmt:
			checkExpr(s.X, env)
			if root := lhsRootIdent(s.X); root != nil {
				env.killObj(cp.info.Uses[root])
			}
			if isAnyIntType(cp.info.Types[s.X].Type) && emitFails {
				v.addFail("UNCHECKED_INT_ARITH", v.locOf(s.Pos()), "raw integer %s in %s is forbidden without rt.Safe*", s.Tok, fspec.Name)
			}
		case *ast.IfStmt:
			subEnv := env.clone()
			if s.Init != nil {
				walkStmt(s.Init, subEnv)
			}
			checkExpr(s.Cond, subEnv)
			thenEnv := subEnv.clone()
			refineCond(s.Cond, true, thenEnv)
			walkStmts(s.Body.List, thenEnv)
			elseEnv := subEnv.clone()
			refineCond(s.Cond, false, elseEnv)
			if s.Else != nil {
				walkStmt(s.Else, elseEnv)
			}
			*env = *joinArithEnv(thenEnv, elseEnv, false)
		case *ast.ForStmt:
			head := env.clone()
			if s.Init != nil {
				walkStmt(s.Init, head)
			}
			prevEmit := emitFails
			emitFails = false
			for iter := 0; iter < 8; iter++ {
				bodyEnv := head.clone()
				if s.Cond != nil {
					refineCond(s.Cond, true, bodyEnv)
				}
				loopContEnvs = append(loopContEnvs, nil)
				if s.Body != nil {
					walkStmts(s.Body.List, bodyEnv)
				}
				conts := loopContEnvs[len(loopContEnvs)-1]
				loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
				for _, ce := range conts {
					bodyEnv = joinArithEnv(bodyEnv, ce, false)
				}
				if s.Post != nil && !bodyEnv.unreach {
					walkStmt(s.Post, bodyEnv)
				}
				nextHead := joinArithEnv(head, bodyEnv, iter >= 1)
				if arithEnvEqual(head, nextHead) {
					head = nextHead
					break
				}
				head = nextHead
				if iter == 7 {
					for obj := range collectMutableObjects(s, cp.info) {
						head.killObj(obj)
					}
				}
			}
			emitFails = prevEmit
			if s.Cond != nil {
				checkExpr(s.Cond, head)
			}
			bodyEnv := head.clone()
			if s.Cond != nil {
				refineCond(s.Cond, true, bodyEnv)
			}
			loopContEnvs = append(loopContEnvs, nil)
			if s.Body != nil {
				walkStmts(s.Body.List, bodyEnv)
			}
			conts := loopContEnvs[len(loopContEnvs)-1]
			loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
			for _, ce := range conts {
				bodyEnv = joinArithEnv(bodyEnv, ce, false)
			}
			if s.Post != nil && !bodyEnv.unreach {
				walkStmt(s.Post, bodyEnv)
			}
			// Exit env conservatively drops mutated vars unless bounded by loop cond exit without break.
			exitEnv := head.clone()
			for obj := range collectMutableObjects(s, cp.info) {
				exitEnv.killObj(obj)
			}
			*env = *exitEnv
		case *ast.RangeStmt:
			checkExpr(s.X, env)
			head := env.clone()
			killRangeVars := func(e *arithEnv) {
				for _, ke := range []ast.Expr{s.Key, s.Value} {
					if id, ok := ke.(*ast.Ident); ok && id.Name != "_" {
						if obj := cp.info.Defs[id]; obj != nil {
							e.killObj(obj)
						} else if obj := cp.info.Uses[id]; obj != nil {
							e.killObj(obj)
						}
					}
				}
			}
			prevEmit := emitFails
			emitFails = false
			for iter := 0; iter < 8; iter++ {
				bodyEnv := head.clone()
				killRangeVars(bodyEnv)
				loopContEnvs = append(loopContEnvs, nil)
				if s.Body != nil {
					walkStmts(s.Body.List, bodyEnv)
				}
				conts := loopContEnvs[len(loopContEnvs)-1]
				loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
				for _, ce := range conts {
					bodyEnv = joinArithEnv(bodyEnv, ce, false)
				}
				nextHead := joinArithEnv(head, bodyEnv, iter >= 1)
				if arithEnvEqual(head, nextHead) {
					head = nextHead
					break
				}
				head = nextHead
				if iter == 7 {
					for obj := range collectMutableObjects(s, cp.info) {
						head.killObj(obj)
					}
				}
			}
			emitFails = prevEmit
			bodyEnv := head.clone()
			killRangeVars(bodyEnv)
			loopContEnvs = append(loopContEnvs, nil)
			if s.Body != nil {
				walkStmts(s.Body.List, bodyEnv)
			}
			loopContEnvs = loopContEnvs[:len(loopContEnvs)-1]
			exitEnv := head.clone()
			for obj := range collectMutableObjects(s, cp.info) {
				exitEnv.killObj(obj)
			}
			*env = *exitEnv
		case *ast.SwitchStmt:
			swEnv := env.clone()
			if s.Init != nil {
				walkStmt(s.Init, swEnv)
			}
			checkExpr(s.Tag, swEnv)
			if s.Body != nil {
				for _, item := range s.Body.List {
					cc, ok := item.(*ast.CaseClause)
					if !ok {
						continue
					}
					cEnv := swEnv.clone()
					for _, ce := range cc.List {
						checkExpr(ce, cEnv)
					}
					walkStmts(cc.Body, cEnv)
				}
				for obj := range collectMutableObjects(s.Body, cp.info) {
					env.killObj(obj)
				}
			}
		case *ast.LabeledStmt:
			walkStmt(s.Stmt, env)
		case *ast.DeferStmt:
			checkExpr(s.Call, env)
		case *ast.GoStmt:
			checkExpr(s.Call, env)
		case *ast.TypeSwitchStmt:
			if emitFails {
				v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "type switch statement in %s is outside verified subset", fspec.Name)
			}
			for obj := range collectMutableObjects(s, cp.info) {
				env.killObj(obj)
			}
		case *ast.SelectStmt:
			if emitFails {
				v.addFail("UNSUPPORTED_SYNTAX", v.locOf(s.Pos()), "select statement in %s is outside verified subset", fspec.Name)
			}
			for obj := range collectMutableObjects(s, cp.info) {
				env.killObj(obj)
			}
		case *ast.SendStmt:
			checkExpr(s.Chan, env)
			checkExpr(s.Value, env)
		}
	}

	walkStmts = func(list []ast.Stmt, env *arithEnv) {
		for _, st := range list {
			walkStmt(st, env)
			if env.unreach {
				break
			}
		}
	}

	switch r := root.(type) {
	case *ast.BlockStmt:
		walkStmts(r.List, initEnv)
	case ast.Stmt:
		walkStmt(r, initEnv)
	case ast.Expr:
		checkExpr(r, initEnv)
	}
}

func (v *verifier) evalGlobalConstBounds(cp *checkedPkg, sealedImport string, typeBounds map[string]bigInterval) (map[types.Object]bool, map[types.Object]bigInterval) {
	globals := make(map[types.Object]bool)
	bounds := make(map[types.Object]bigInterval)
	for _, f := range cp.files {
		for _, decl := range f.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || (gd.Tok != token.VAR && gd.Tok != token.CONST) {
				continue
			}
			for _, spec := range gd.Specs {
				vs := spec.(*ast.ValueSpec)
				for i, name := range vs.Names {
					if name.Name == "_" || !strings.HasPrefix(name.Name, "wc_") {
						continue
					}
					obj := cp.info.Defs[name]
					if obj == nil {
						continue
					}
					globals[obj] = true
					if i < len(vs.Values) && isInt64Type(obj.Type()) {
						tv := cp.info.Types[vs.Values[i]]
						if tv.Value != nil {
							if iv, ok := new(big.Int).SetString(constant.ToInt(tv.Value).ExactString(), 0); ok {
								bounds[obj] = pointInterval(iv)
							}
						}
					} else if nm, ok := types.Unalias(obj.Type()).(*types.Named); ok && nm.Obj().Pkg() != nil && nm.Obj().Pkg().Path() == sealedImport {
						if tb, has := typeBounds[nm.Obj().Name()]; has {
							bounds[obj] = tb
						}
					}
				}
			}
		}
	}
	return globals, bounds
}
