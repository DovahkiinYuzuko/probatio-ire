package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"math"
	"math/big"
)

var (
	bigMinInt64  = big.NewInt(math.MinInt64)
	bigMaxInt64  = big.NewInt(math.MaxInt64)
	bigMaxUint64 = new(big.Int).SetUint64(math.MaxUint64)
	bigZero      = big.NewInt(0)
	bigOne       = big.NewInt(1)
	bigNegOne    = big.NewInt(-1)
)

func intTypeBounds(t types.Type) (bigInterval, bool) {
	if t == nil {
		return bigInterval{}, false
	}
	b, ok := types.Unalias(t).(*types.Basic)
	if !ok {
		return bigInterval{}, false
	}
	switch b.Kind() {
	case types.Int8:
		return bigInterval{lo: big.NewInt(math.MinInt8), hi: big.NewInt(math.MaxInt8)}, true
	case types.Int16:
		return bigInterval{lo: big.NewInt(math.MinInt16), hi: big.NewInt(math.MaxInt16)}, true
	case types.Int32:
		return bigInterval{lo: big.NewInt(math.MinInt32), hi: big.NewInt(math.MaxInt32)}, true
	case types.Int64, types.Int:
		return fullInt64Interval(), true
	case types.Uint8:
		return bigInterval{lo: big.NewInt(0), hi: big.NewInt(math.MaxUint8)}, true
	case types.Uint16:
		return bigInterval{lo: big.NewInt(0), hi: big.NewInt(math.MaxUint16)}, true
	case types.Uint32:
		return bigInterval{lo: big.NewInt(0), hi: big.NewInt(math.MaxUint32)}, true
	case types.Uint64, types.Uint, types.Uintptr:
		return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(bigMaxUint64)}, true
	default:
		return bigInterval{}, false
	}
}

func isAnyIntType(t types.Type) bool {
	_, ok := intTypeBounds(t)
	return ok
}

func fitsInterval(iv, bound bigInterval) bool {
	return !iv.empty() && iv.lo.Cmp(bound.lo) >= 0 && iv.hi.Cmp(bound.hi) <= 0
}

type bigInterval struct {
	lo *big.Int
	hi *big.Int
}

func fullInt64Interval() bigInterval {
	return bigInterval{lo: new(big.Int).Set(bigMinInt64), hi: new(big.Int).Set(bigMaxInt64)}
}

func pointInterval(v *big.Int) bigInterval {
	return bigInterval{lo: new(big.Int).Set(v), hi: new(big.Int).Set(v)}
}

func (iv bigInterval) empty() bool {
	return iv.lo.Cmp(iv.hi) > 0
}

func (iv bigInterval) fitsInt64() bool {
	return !iv.empty() && iv.lo.Cmp(bigMinInt64) >= 0 && iv.hi.Cmp(bigMaxInt64) <= 0
}

func (iv bigInterval) contains(v *big.Int) bool {
	return iv.lo.Cmp(v) <= 0 && v.Cmp(iv.hi) <= 0
}

func (iv bigInterval) intersect(other bigInterval) bigInterval {
	lo := new(big.Int).Set(iv.lo)
	if other.lo.Cmp(lo) > 0 {
		lo.Set(other.lo)
	}
	hi := new(big.Int).Set(iv.hi)
	if other.hi.Cmp(hi) < 0 {
		hi.Set(other.hi)
	}
	return bigInterval{lo: lo, hi: hi}
}

func (iv bigInterval) add(other bigInterval) bigInterval {
	return bigInterval{
		lo: new(big.Int).Add(iv.lo, other.lo),
		hi: new(big.Int).Add(iv.hi, other.hi),
	}
}

func (iv bigInterval) sub(other bigInterval) bigInterval {
	return bigInterval{
		lo: new(big.Int).Sub(iv.lo, other.hi),
		hi: new(big.Int).Sub(iv.hi, other.lo),
	}
}

func (iv bigInterval) neg() bigInterval {
	return bigInterval{
		lo: new(big.Int).Neg(iv.hi),
		hi: new(big.Int).Neg(iv.lo),
	}
}

func (iv bigInterval) mul(other bigInterval) bigInterval {
	prods := []*big.Int{
		new(big.Int).Mul(iv.lo, other.lo),
		new(big.Int).Mul(iv.lo, other.hi),
		new(big.Int).Mul(iv.hi, other.lo),
		new(big.Int).Mul(iv.hi, other.hi),
	}
	lo, hi := prods[0], prods[0]
	for _, p := range prods[1:] {
		if p.Cmp(lo) < 0 {
			lo = p
		}
		if p.Cmp(hi) > 0 {
			hi = p
		}
	}
	return bigInterval{lo: new(big.Int).Set(lo), hi: new(big.Int).Set(hi)}
}

type ivKey struct {
	obj   types.Object
	value bool // true for obj.Value()
}

type diffPair struct {
	x ivKey
	y ivKey
}

type boolCondEntry struct {
	expr ast.Expr
	deps map[types.Object]bool
}

type arithEnv struct {
	bounds    map[ivKey]bigInterval
	neqZero   map[ivKey]bool
	neqNegOne map[ivKey]bool
	diffs     map[diffPair]*big.Int // x - y <= c
	boolConds map[types.Object]boolCondEntry
	unreach   bool
}

func newArithEnv() *arithEnv {
	return &arithEnv{
		bounds:    make(map[ivKey]bigInterval),
		neqZero:   make(map[ivKey]bool),
		neqNegOne: make(map[ivKey]bool),
		diffs:     make(map[diffPair]*big.Int),
		boolConds: make(map[types.Object]boolCondEntry),
	}
}

func (e *arithEnv) clone() *arithEnv {
	cp := &arithEnv{
		bounds:    make(map[ivKey]bigInterval, len(e.bounds)),
		neqZero:   make(map[ivKey]bool, len(e.neqZero)),
		neqNegOne: make(map[ivKey]bool, len(e.neqNegOne)),
		diffs:     make(map[diffPair]*big.Int, len(e.diffs)),
		boolConds: make(map[types.Object]boolCondEntry, len(e.boolConds)),
		unreach:   e.unreach,
	}
	for k, v := range e.bounds {
		cp.bounds[k] = bigInterval{lo: new(big.Int).Set(v.lo), hi: new(big.Int).Set(v.hi)}
	}
	for k, v := range e.neqZero {
		cp.neqZero[k] = v
	}
	for k, v := range e.neqNegOne {
		cp.neqNegOne[k] = v
	}
	for k, v := range e.diffs {
		cp.diffs[k] = new(big.Int).Set(v)
	}
	for k, v := range e.boolConds {
		deps := make(map[types.Object]bool, len(v.deps))
		for d := range v.deps {
			deps[d] = true
		}
		cp.boolConds[k] = boolCondEntry{expr: v.expr, deps: deps}
	}
	return cp
}

func (e *arithEnv) get(k ivKey) bigInterval {
	if iv, ok := e.bounds[k]; ok {
		return iv
	}
	return fullInt64Interval()
}

func (e *arithEnv) killBoolCondsFor(obj types.Object) {
	if obj == nil {
		return
	}
	delete(e.boolConds, obj)
	for k, entry := range e.boolConds {
		if entry.deps[obj] {
			delete(e.boolConds, k)
		}
	}
}

func (e *arithEnv) killObj(obj types.Object) {
	if obj == nil {
		return
	}
	e.killBoolCondsFor(obj)
	delete(e.bounds, ivKey{obj: obj, value: false})
	delete(e.bounds, ivKey{obj: obj, value: true})
	delete(e.neqZero, ivKey{obj: obj, value: false})
	delete(e.neqZero, ivKey{obj: obj, value: true})
	delete(e.neqNegOne, ivKey{obj: obj, value: false})
	delete(e.neqNegOne, ivKey{obj: obj, value: true})
	for dp := range e.diffs {
		if dp.x.obj == obj || dp.y.obj == obj {
			delete(e.diffs, dp)
		}
	}
}

func (e *arithEnv) setBound(k ivKey, iv bigInterval) {
	e.killObj(k.obj)
	if iv.empty() {
		e.unreach = true
		return
	}
	e.bounds[k] = bigInterval{lo: new(big.Int).Set(iv.lo), hi: new(big.Int).Set(iv.hi)}
}

func joinBigInterval(a, b bigInterval) bigInterval {
	lo := new(big.Int).Set(a.lo)
	if b.lo.Cmp(lo) < 0 {
		lo.Set(b.lo)
	}
	hi := new(big.Int).Set(a.hi)
	if b.hi.Cmp(hi) > 0 {
		hi.Set(b.hi)
	}
	return bigInterval{lo: lo, hi: hi}
}

func widenBigInterval(prev, next bigInterval) bigInterval {
	lo := new(big.Int).Set(prev.lo)
	if next.lo.Cmp(prev.lo) < 0 {
		lo.Set(bigMinInt64)
	}
	hi := new(big.Int).Set(prev.hi)
	if next.hi.Cmp(prev.hi) > 0 {
		hi.Set(bigMaxInt64)
	}
	return bigInterval{lo: lo, hi: hi}
}

func joinArithEnv(a, b *arithEnv, widen bool) *arithEnv {
	if a.unreach {
		return b.clone()
	}
	if b.unreach {
		return a.clone()
	}
	out := newArithEnv()
	keys := make(map[ivKey]bool)
	for k := range a.bounds {
		keys[k] = true
	}
	for k := range b.bounds {
		keys[k] = true
	}
	for k := range keys {
		ia, ha := a.bounds[k]
		ib, hb := b.bounds[k]
		if !ha || !hb {
			continue
		}
		var joined bigInterval
		if widen {
			joined = widenBigInterval(ia, ib)
		} else {
			joined = joinBigInterval(ia, ib)
		}
		if joined.lo.Cmp(bigMinInt64) > 0 || joined.hi.Cmp(bigMaxInt64) < 0 {
			out.bounds[k] = joined
		}
	}
	for k, v := range a.neqZero {
		if v && b.neqZero[k] {
			out.neqZero[k] = true
		}
	}
	for k, v := range a.neqNegOne {
		if v && b.neqNegOne[k] {
			out.neqNegOne[k] = true
		}
	}
	for dp, ca := range a.diffs {
		if cb, ok := b.diffs[dp]; ok {
			if widen && cb.Cmp(ca) > 0 {
				continue
			}
			m := new(big.Int).Set(ca)
			if cb.Cmp(m) > 0 {
				m.Set(cb)
			}
			out.diffs[dp] = m
		}
	}
	for k, ea := range a.boolConds {
		if eb, ok := b.boolConds[k]; ok && ea.expr == eb.expr {
			deps := make(map[types.Object]bool, len(ea.deps))
			for d := range ea.deps {
				deps[d] = true
			}
			out.boolConds[k] = boolCondEntry{expr: ea.expr, deps: deps}
		}
	}
	return out
}

func arithEnvEqual(a, b *arithEnv) bool {
	if a.unreach != b.unreach || len(a.bounds) != len(b.bounds) || len(a.neqZero) != len(b.neqZero) || len(a.neqNegOne) != len(b.neqNegOne) || len(a.diffs) != len(b.diffs) {
		return false
	}
	for k, va := range a.bounds {
		vb, ok := b.bounds[k]
		if !ok || va.lo.Cmp(vb.lo) != 0 || va.hi.Cmp(vb.hi) != 0 {
			return false
		}
	}
	for k := range a.neqZero {
		if !b.neqZero[k] {
			return false
		}
	}
	for k := range a.neqNegOne {
		if !b.neqNegOne[k] {
			return false
		}
	}
	for k, va := range a.diffs {
		vb, ok := b.diffs[k]
		if !ok || va.Cmp(vb) != 0 {
			return false
		}
	}
	return true
}

func collectAddressedObjects(root ast.Node, info *types.Info) map[types.Object]bool {
	addr := make(map[types.Object]bool)
	if root == nil {
		return addr
	}
	ast.Inspect(root, func(n ast.Node) bool {
		if un, ok := n.(*ast.UnaryExpr); ok && un.Op == token.AND {
			if id := lhsRootIdent(un.X); id != nil {
				if obj := info.Uses[id]; obj != nil {
					addr[obj] = true
				}
			}
		}
		return true
	})
	return addr
}

func (e *arithEnv) tighten(k ivKey, iv bigInterval) {
	cur := e.get(k).intersect(iv)
	if cur.empty() {
		e.unreach = true
		return
	}
	e.bounds[k] = cur
}

func (e *arithEnv) addDiff(x, y ivKey, c *big.Int) {
	if x == y {
		if c.Sign() < 0 {
			e.unreach = true
		}
		return
	}
	p := diffPair{x: x, y: y}
	if old, ok := e.diffs[p]; ok && old.Cmp(c) <= 0 {
		return
	}
	e.diffs[p] = new(big.Int).Set(c)
	// Derive single-step closure deterministically via interval propagation and short chain.
	bx := e.get(x)
	by := e.get(y)
	e.tighten(x, bigInterval{lo: bx.lo, hi: new(big.Int).Add(by.hi, c)})
	e.tighten(y, bigInterval{lo: new(big.Int).Sub(bx.lo, c), hi: by.hi})
	if rev, ok := e.diffs[diffPair{x: y, y: x}]; ok {
		if new(big.Int).Add(rev, c).Sign() < 0 {
			e.unreach = true
			return
		}
	}
	// Transitive bridge (bounded size for speed/safety).
	if len(e.diffs) < 128 {
		type edge struct {
			k ivKey
			c *big.Int
		}
		var ins, outs []edge
		for dp, dc := range e.diffs {
			if dp.y == x && dp.x != x {
				ins = append(ins, edge{k: dp.x, c: new(big.Int).Set(dc)})
			}
			if dp.x == y && dp.y != y {
				outs = append(outs, edge{k: dp.y, c: new(big.Int).Set(dc)})
			}
		}
		put := func(a, b ivKey, val *big.Int) {
			if a == b {
				if val.Sign() < 0 {
					e.unreach = true
				}
				return
			}
			dp := diffPair{x: a, y: b}
			if old, ok := e.diffs[dp]; ok {
				if val.Cmp(old) < 0 {
					e.diffs[dp] = val
				}
				return
			}
			if len(e.diffs) < 128 {
				e.diffs[dp] = val
			}
		}
		for _, in := range ins {
			put(in.k, y, new(big.Int).Add(in.c, c))
		}
		for _, out := range outs {
			put(x, out.k, new(big.Int).Add(c, out.c))
		}
		for _, in := range ins {
			for _, out := range outs {
				sum := new(big.Int).Add(in.c, c)
				sum.Add(sum, out.c)
				put(in.k, out.k, sum)
			}
		}
	}
}

func buildManifestIntTypeBounds(doc *manifestDoc) map[string]bigInterval {
	out := make(map[string]bigInterval)
	if doc == nil {
		return out
	}
	for _, t := range doc.Types {
		if t.Base != "int" {
			continue
		}
		iv := fullInt64Interval()
		constrained := false
		if t.MinInt != nil {
			iv = iv.intersect(bigInterval{lo: big.NewInt(*t.MinInt), hi: bigMaxInt64})
			constrained = true
		}
		if t.MaxInt != nil {
			iv = iv.intersect(bigInterval{lo: bigMinInt64, hi: big.NewInt(*t.MaxInt)})
			constrained = true
		}
		if t.IsUnion && len(t.IntLiterals) > 0 {
			lo, hi := t.IntLiterals[0], t.IntLiterals[0]
			for _, lv := range t.IntLiterals[1:] {
				if lv < lo {
					lo = lv
				}
				if lv > hi {
					hi = lv
				}
			}
			iv = iv.intersect(bigInterval{lo: big.NewInt(lo), hi: big.NewInt(hi)})
			constrained = true
		}
		if constrained && !iv.empty() {
			out["Probatio_"+t.Name] = iv
		}
	}
	return out
}

func isInt64Type(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).(*types.Basic)
	return ok && b.Kind() == types.Int64
}

func isBoolType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).(*types.Basic)
	return ok && b.Kind() == types.Bool
}

func collectPureCondDeps(e ast.Expr, info *types.Info, mutable map[types.Object]bool) (map[types.Object]bool, bool) {
	deps := make(map[types.Object]bool)
	var walk func(ast.Expr) bool
	walk = func(n ast.Expr) bool {
		if n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.ParenExpr:
			return walk(x.X)
		case *ast.BasicLit:
			return true
		case *ast.Ident:
			if obj := info.Uses[x]; obj != nil {
				if mutable[obj] {
					return false
				}
				deps[obj] = true
			}
			return true
		case *ast.UnaryExpr:
			if x.Op == token.NOT || x.Op == token.SUB || x.Op == token.ADD {
				return walk(x.X)
			}
			return false
		case *ast.BinaryExpr:
			switch x.Op {
			case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ,
				token.LAND, token.LOR, token.ADD, token.SUB:
				return walk(x.X) && walk(x.Y)
			}
			return false
		case *ast.CallExpr:
			if len(x.Args) == 0 {
				if sel, ok := unwrapParens(x.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Value" {
					if rid, ok := unwrapParens(sel.X).(*ast.Ident); ok {
						if obj := info.Uses[rid]; obj != nil {
							if mutable[obj] {
								return false
							}
							deps[obj] = true
							return true
						}
					}
				}
			}
			if len(x.Args) == 1 {
				if tv, ok := info.Types[x.Fun]; ok && tv.IsType() {
					return walk(x.Args[0])
				}
			}
			return false
		}
		return false
	}
	if !walk(e) {
		return nil, false
	}
	return deps, true
}

func collectMutableObjects(root ast.Node, info *types.Info) map[types.Object]bool {
	mut := make(map[types.Object]bool)
	if root == nil {
		return mut
	}
	mark := func(e ast.Expr) {
		if id := lhsRootIdent(e); id != nil {
			if obj := info.Uses[id]; obj != nil {
				mut[obj] = true
			}
		}
	}
	ast.Inspect(root, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if x.Tok == token.DEFINE {
					if id, ok := lhs.(*ast.Ident); ok && info.Defs[id] != nil {
						continue
					}
				}
				mark(lhs)
			}
		case *ast.IncDecStmt:
			mark(x.X)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				mark(x.X)
			}
		}
		return true
	})
	return mut
}

func blockAlwaysExits(blk *ast.BlockStmt, info *types.Info) bool {
	if blk == nil || len(blk.List) == 0 {
		return false
	}
	last := blk.List[len(blk.List)-1]
	switch s := last.(type) {
	case *ast.ReturnStmt, *ast.BranchStmt:
		return true
	case *ast.IfStmt:
		elseBlk, ok := s.Else.(*ast.BlockStmt)
		return ok && blockAlwaysExits(s.Body, info) && blockAlwaysExits(elseBlk, info)
	case *ast.ExprStmt:
		return blockCallsBuiltinPanicUnconditionally(&ast.BlockStmt{List: []ast.Stmt{s}}, info)
	}
	return false
}
