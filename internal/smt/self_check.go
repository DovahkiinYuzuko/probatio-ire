package smt

import (
	"bufio"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// SelfCheckStatus reports the verdict of the lightweight built-in QF_BV VC verifier.
type SelfCheckStatus int

const (
	SelfCheckUnknown SelfCheckStatus = iota
	SelfCheckProved
	SelfCheckRefuted
)

func (s SelfCheckStatus) String() string {
	switch s {
	case SelfCheckProved:
		return "PROVED"
	case SelfCheckRefuted:
		return "REFUTED"
	default:
		return "UNKNOWN"
	}
}

type sNode struct {
	atom string
	list []*sNode
}

func (n *sNode) isAtom() bool { return len(n.list) == 0 }

func parseSNode(raw string) (*sNode, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return nil, fmt.Errorf("empty s-expression")
	}
	if s[0] != '(' {
		return &sNode{atom: s}, nil
	}
	if s[len(s)-1] != ')' {
		return nil, fmt.Errorf("unclosed s-expression %q", s)
	}
	r := bufio.NewReader(strings.NewReader(s[1 : len(s)-1]))
	var elems []*sNode
	for {
		tok, err := readSexp(r)
		if err != nil {
			break
		}
		child, err := parseSNode(tok)
		if err != nil {
			return nil, err
		}
		elems = append(elems, child)
	}
	return &sNode{list: elems}, nil
}

var (
	scMinI64 = big.NewInt(math.MinInt64)
	scMaxI64 = big.NewInt(math.MaxInt64)
	scZero   = big.NewInt(0)
	scOne    = big.NewInt(1)
	scNegOne = big.NewInt(-1)
)

type scInterval struct {
	lo *big.Int
	hi *big.Int
}

func scTopInt64() scInterval {
	return scInterval{lo: new(big.Int).Set(scMinI64), hi: new(big.Int).Set(scMaxI64)}
}

func scConstInterval(v *big.Int) scInterval {
	return scInterval{lo: new(big.Int).Set(v), hi: new(big.Int).Set(v)}
}

func (iv scInterval) valid() bool {
	return iv.lo != nil && iv.hi != nil && iv.lo.Cmp(iv.hi) <= 0
}

func (iv scInterval) inInt64() bool {
	return iv.valid() && iv.lo.Cmp(scMinI64) >= 0 && iv.hi.Cmp(scMaxI64) <= 0
}

func (iv scInterval) contains(v *big.Int) bool {
	return iv.valid() && iv.lo.Cmp(v) <= 0 && iv.hi.Cmp(v) >= 0
}

func (iv scInterval) intersect(o scInterval) scInterval {
	lo := new(big.Int).Set(iv.lo)
	if o.lo.Cmp(lo) > 0 {
		lo.Set(o.lo)
	}
	hi := new(big.Int).Set(iv.hi)
	if o.hi.Cmp(hi) < 0 {
		hi.Set(o.hi)
	}
	return scInterval{lo: lo, hi: hi}
}

func parseBV64Literal(atom string) (*big.Int, bool) {
	if strings.HasPrefix(atom, "#x") && len(atom) > 2 {
		uv, err := strconv.ParseUint(atom[2:], 16, 64)
		if err != nil {
			return nil, false
		}
		return big.NewInt(int64(uv)), true
	}
	if strings.HasPrefix(atom, "#b") && len(atom) > 2 {
		uv, err := strconv.ParseUint(atom[2:], 2, 64)
		if err != nil {
			return nil, false
		}
		return big.NewInt(int64(uv)), true
	}
	return nil, false
}

type scDiffKey struct {
	x string
	y string
}

// scEnv tracks symbolic definitions, mathematical intervals, and linear
// difference constraints (x - y <= c) over Z for lightweight VC verification.
type scEnv struct {
	bvVars      map[string]bool
	boolVars    map[string]bool
	defs        map[string]*sNode
	intervals   map[string]scInterval
	diffs       map[scDiffKey]*big.Int
	unreachable bool
}

func newSCEnv() *scEnv {
	return &scEnv{
		bvVars:    make(map[string]bool),
		boolVars:  make(map[string]bool),
		defs:      make(map[string]*sNode),
		intervals: make(map[string]scInterval),
		diffs:     make(map[scDiffKey]*big.Int),
	}
}

func (e *scEnv) clone() *scEnv {
	c := &scEnv{
		bvVars:      make(map[string]bool, len(e.bvVars)),
		boolVars:    make(map[string]bool, len(e.boolVars)),
		defs:        make(map[string]*sNode, len(e.defs)),
		intervals:   make(map[string]scInterval, len(e.intervals)),
		diffs:       make(map[scDiffKey]*big.Int, len(e.diffs)),
		unreachable: e.unreachable,
	}
	for k, v := range e.bvVars {
		c.bvVars[k] = v
	}
	for k, v := range e.boolVars {
		c.boolVars[k] = v
	}
	for k, v := range e.defs {
		c.defs[k] = v
	}
	for k, v := range e.intervals {
		c.intervals[k] = scInterval{lo: new(big.Int).Set(v.lo), hi: new(big.Int).Set(v.hi)}
	}
	for k, v := range e.diffs {
		c.diffs[k] = new(big.Int).Set(v)
	}
	return c
}

func (e *scEnv) tighten(name string, iv scInterval) {
	if e.unreachable {
		return
	}
	cur, ok := e.intervals[name]
	if !ok {
		cur = scTopInt64()
	}
	merged := cur.intersect(iv)
	if !merged.valid() {
		e.unreachable = true
		return
	}
	e.intervals[name] = merged
}

func (e *scEnv) addDiff(x, y string, c *big.Int) {
	if e.unreachable || c == nil {
		return
	}
	if x == y {
		if c.Sign() < 0 {
			e.unreachable = true
		}
		return
	}
	k := scDiffKey{x: x, y: y}
	if prev, ok := e.diffs[k]; ok && c.Cmp(prev) >= 0 {
		return
	}
	if rev, ok := e.diffs[scDiffKey{x: y, y: x}]; ok {
		if new(big.Int).Add(c, rev).Sign() < 0 {
			e.unreachable = true
			return
		}
	}
	e.diffs[k] = new(big.Int).Set(c)
}

func (e *scEnv) resolveAlias(n *sNode, depth int) *sNode {
	if n == nil || depth > 24 || !n.isAtom() {
		return n
	}
	if def, ok := e.defs[n.atom]; ok {
		return e.resolveAlias(def, depth+1)
	}
	return n
}

func (e *scEnv) diffBound(x, y string) (*big.Int, bool) {
	if x == y {
		return big.NewInt(0), true
	}
	// Shortest path BFS over small difference graph.
	dist := map[string]*big.Int{x: big.NewInt(0)}
	for iter := 0; iter < len(e.diffs)+2; iter++ {
		changed := false
		for k, c := range e.diffs {
			d, ok := dist[k.x]
			if !ok {
				continue
			}
			cand := new(big.Int).Add(d, c)
			if prev, has := dist[k.y]; !has || cand.Cmp(prev) < 0 {
				dist[k.y] = cand
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	d, ok := dist[y]
	return d, ok
}

func (e *scEnv) evalInterval(n *sNode, depth int) scInterval {
	if n == nil || depth > 32 {
		return scTopInt64()
	}
	if n.isAtom() {
		if v, ok := parseBV64Literal(n.atom); ok {
			return scConstInterval(v)
		}
		if def, ok := e.defs[n.atom]; ok {
			iv := e.evalInterval(def, depth+1)
			if known, has := e.intervals[n.atom]; has {
				return known.intersect(iv)
			}
			return iv
		}
		if iv, ok := e.intervals[n.atom]; ok {
			return iv
		}
		return scTopInt64()
	}
	op := n.list[0].atom
	switch op {
	case "bvneg":
		if len(n.list) == 2 {
			a := e.evalInterval(n.list[1], depth+1)
			return scInterval{lo: new(big.Int).Neg(a.hi), hi: new(big.Int).Neg(a.lo)}
		}
	case "bvadd":
		if len(n.list) == 3 {
			a := e.evalInterval(n.list[1], depth+1)
			b := e.evalInterval(n.list[2], depth+1)
			return scInterval{lo: new(big.Int).Add(a.lo, b.lo), hi: new(big.Int).Add(a.hi, b.hi)}
		}
	case "bvsub":
		if len(n.list) == 3 {
			if n.list[1].isAtom() && n.list[2].isAtom() {
				if hi, ok := e.diffBound(n.list[1].atom, n.list[2].atom); ok {
					lo := new(big.Int).Sub(e.evalInterval(n.list[1], depth+1).lo, e.evalInterval(n.list[2], depth+1).hi)
					if rev, ok2 := e.diffBound(n.list[2].atom, n.list[1].atom); ok2 {
						negRev := new(big.Int).Neg(rev)
						if negRev.Cmp(lo) > 0 {
							lo = negRev
						}
					}
					return scInterval{lo: lo, hi: hi}
				}
			}
			a := e.evalInterval(n.list[1], depth+1)
			b := e.evalInterval(n.list[2], depth+1)
			return scInterval{lo: new(big.Int).Sub(a.lo, b.hi), hi: new(big.Int).Sub(a.hi, b.lo)}
		}
	case "bvmul":
		if len(n.list) == 3 {
			a := e.evalInterval(n.list[1], depth+1)
			b := e.evalInterval(n.list[2], depth+1)
			p1 := new(big.Int).Mul(a.lo, b.lo)
			p2 := new(big.Int).Mul(a.lo, b.hi)
			p3 := new(big.Int).Mul(a.hi, b.lo)
			p4 := new(big.Int).Mul(a.hi, b.hi)
			lo, hi := p1, p1
			for _, p := range []*big.Int{p2, p3, p4} {
				if p.Cmp(lo) < 0 {
					lo = p
				}
				if p.Cmp(hi) > 0 {
					hi = p
				}
			}
			return scInterval{lo: lo, hi: hi}
		}
	case "bvsdiv":
		if len(n.list) == 3 {
			a := e.evalInterval(n.list[1], depth+1)
			b := e.evalInterval(n.list[2], depth+1)
			if b.lo.Cmp(b.hi) == 0 && b.lo.Sign() > 0 {
				return scInterval{
					lo: new(big.Int).Quo(a.lo, b.lo),
					hi: new(big.Int).Quo(a.hi, b.lo),
				}
			}
		}
	case "ite":
		if len(n.list) == 4 {
			t := e.evalInterval(n.list[2], depth+1)
			f := e.evalInterval(n.list[3], depth+1)
			lo := new(big.Int).Set(t.lo)
			if f.lo.Cmp(lo) < 0 {
				lo.Set(f.lo)
			}
			hi := new(big.Int).Set(t.hi)
			if f.hi.Cmp(hi) > 0 {
				hi.Set(f.hi)
			}
			return scInterval{lo: lo, hi: hi}
		}
	}
	return scTopInt64()
}

func (e *scEnv) assumeBool(n *sNode, truth bool, depth int) {
	if e.unreachable || n == nil || depth > 32 {
		return
	}
	if n.isAtom() {
		if n.atom == "true" {
			if !truth {
				e.unreachable = true
			}
			return
		}
		if n.atom == "false" {
			if truth {
				e.unreachable = true
			}
			return
		}
		if def, ok := e.defs[n.atom]; ok {
			e.assumeBool(def, truth, depth+1)
		}
		return
	}
	op := n.list[0].atom
	switch op {
	case "not":
		if len(n.list) == 2 {
			e.assumeBool(n.list[1], !truth, depth+1)
		}
	case "and":
		if truth {
			for _, arg := range n.list[1:] {
				e.assumeBool(arg, true, depth+1)
			}
		}
	case "or":
		if !truth {
			for _, arg := range n.list[1:] {
				e.assumeBool(arg, false, depth+1)
			}
		}
	case "bvsge", "bvsle", "bvslt", "bvsgt", "=":
		if len(n.list) != 3 {
			return
		}
		lhs := e.resolveAlias(n.list[1], 0)
		rhs := e.resolveAlias(n.list[2], 0)
		eff := op
		if !truth {
			switch op {
			case "bvsge":
				eff = "bvslt"
			case "bvsle":
				eff = "bvsgt"
			case "bvslt":
				eff = "bvsge"
			case "bvsgt":
				eff = "bvsle"
			default:
				return
			}
		}
		lv := e.evalInterval(lhs, 0)
		rv := e.evalInterval(rhs, 0)
		// Single-variable interval tightening.
		if lhs.isAtom() && e.bvVars[lhs.atom] {
			switch eff {
			case "bvsge":
				e.tighten(lhs.atom, scInterval{lo: rv.lo, hi: scMaxI64})
			case "bvsgt":
				e.tighten(lhs.atom, scInterval{lo: new(big.Int).Add(rv.lo, scOne), hi: scMaxI64})
			case "bvsle":
				e.tighten(lhs.atom, scInterval{lo: scMinI64, hi: rv.hi})
			case "bvslt":
				e.tighten(lhs.atom, scInterval{lo: scMinI64, hi: new(big.Int).Sub(rv.hi, scOne)})
			case "=":
				e.tighten(lhs.atom, rv)
			}
		}
		if rhs.isAtom() && e.bvVars[rhs.atom] {
			switch eff {
			case "bvsge":
				e.tighten(rhs.atom, scInterval{lo: scMinI64, hi: lv.hi})
			case "bvsgt":
				e.tighten(rhs.atom, scInterval{lo: scMinI64, hi: new(big.Int).Sub(lv.hi, scOne)})
			case "bvsle":
				e.tighten(rhs.atom, scInterval{lo: lv.lo, hi: scMaxI64})
			case "bvslt":
				e.tighten(rhs.atom, scInterval{lo: new(big.Int).Add(lv.lo, scOne), hi: scMaxI64})
			case "=":
				e.tighten(rhs.atom, lv)
			}
		}
		// Linear difference constraint x - y <= c.
		if lhs.isAtom() && rhs.isAtom() && e.bvVars[lhs.atom] && e.bvVars[rhs.atom] {
			switch eff {
			case "bvsle":
				e.addDiff(lhs.atom, rhs.atom, scZero)
			case "bvslt":
				e.addDiff(lhs.atom, rhs.atom, scNegOne)
			case "bvsge":
				e.addDiff(rhs.atom, lhs.atom, scZero)
			case "bvsgt":
				e.addDiff(rhs.atom, lhs.atom, scNegOne)
			case "=":
				e.addDiff(lhs.atom, rhs.atom, scZero)
				e.addDiff(rhs.atom, lhs.atom, scZero)
			}
		}
	}
}

// proveMidpointAdd proves a + (b - a) / k does not overflow when a >= 0, b >= 0, a <= b, k >= 1.
func (e *scEnv) proveMidpointAdd(x, y *sNode) bool {
	check := func(aNode, divNode *sNode) bool {
		a := e.resolveAlias(aNode, 0)
		d := e.resolveAlias(divNode, 0)
		if d.isAtom() || len(d.list) != 3 || d.list[0].atom != "bvsdiv" {
			return false
		}
		num := e.resolveAlias(d.list[1], 0)
		den := e.resolveAlias(d.list[2], 0)
		k, ok := parseBV64Literal(den.atom)
		if !ok || !den.isAtom() || k.Cmp(scOne) < 0 {
			return false
		}
		if num.isAtom() || len(num.list) != 3 || num.list[0].atom != "bvsub" {
			return false
		}
		b := e.resolveAlias(num.list[1], 0)
		a2 := e.resolveAlias(num.list[2], 0)
		if !a.isAtom() || !b.isAtom() || !a2.isAtom() || a.atom != a2.atom {
			return false
		}
		ai := e.evalInterval(a, 0)
		bi := e.evalInterval(b, 0)
		if ai.lo.Sign() < 0 || bi.lo.Sign() < 0 {
			return false
		}
		diffBA, has := e.diffBound(a.atom, b.atom)
		// a <= b <=> a - b <= 0.
		if !has || diffBA.Sign() > 0 {
			return false
		}
		// Mathematical proof over integers:
		// 0 <= a <= b <= MaxInt64 and k >= 1 => 0 <= a + (b - a)/k <= a + (b - a) = b <= MaxInt64.
		return bi.hi.Cmp(scMaxI64) <= 0
	}
	return check(x, y) || check(y, x)
}

func (e *scEnv) provePred(n *sNode, depth int) bool {
	if e.unreachable {
		return true
	}
	if n == nil || depth > 32 {
		return false
	}
	if n.isAtom() {
		return n.atom == "true"
	}
	op := n.list[0].atom
	switch op {
	case "=>":
		if len(n.list) == 3 {
			sub := e.clone()
			sub.assumeBool(n.list[1], true, 0)
			if sub.unreachable {
				return true
			}
			return sub.provePred(n.list[2], depth+1)
		}
	case "and":
		for _, arg := range n.list[1:] {
			if !e.provePred(arg, depth+1) {
				return false
			}
		}
		return true
	case "or":
		for _, arg := range n.list[1:] {
			if e.provePred(arg, depth+1) {
				return true
			}
		}
		return false
	case "add_ok":
		if len(n.list) == 3 {
			a := e.evalInterval(n.list[1], 0)
			b := e.evalInterval(n.list[2], 0)
			sum := scInterval{lo: new(big.Int).Add(a.lo, b.lo), hi: new(big.Int).Add(a.hi, b.hi)}
			if sum.inInt64() {
				return true
			}
			return e.proveMidpointAdd(n.list[1], n.list[2])
		}
	case "sub_ok":
		if len(n.list) == 3 {
			diffIV := e.evalInterval(&sNode{list: []*sNode{{atom: "bvsub"}, n.list[1], n.list[2]}}, 0)
			if diffIV.inInt64() {
				return true
			}
		}
	case "mul_ok":
		if len(n.list) == 3 {
			prodIV := e.evalInterval(&sNode{list: []*sNode{{atom: "bvmul"}, n.list[1], n.list[2]}}, 0)
			if prodIV.inInt64() {
				return true
			}
		}
	case "neg_ok":
		if len(n.list) == 2 {
			a := e.evalInterval(n.list[1], 0)
			if a.lo.Cmp(scMinI64) > 0 {
				return true
			}
		}
	case "div_ok", "mod_ok":
		if len(n.list) == 3 {
			a := e.evalInterval(n.list[1], 0)
			b := e.evalInterval(n.list[2], 0)
			if !b.contains(scZero) && !(a.contains(scMinI64) && b.contains(scNegOne)) {
				return true
			}
		}
	}
	return false
}

// --- Exact 64-bit signed / 128-bit refutation evaluator ---

func evalBVExact(n *sNode, bv map[string]int64, bl map[string]bool) (int64, bool) {
	if n == nil {
		return 0, false
	}
	if n.isAtom() {
		if v, ok := parseBV64Literal(n.atom); ok {
			return v.Int64(), true
		}
		v, ok := bv[n.atom]
		return v, ok
	}
	op := n.list[0].atom
	switch op {
	case "bvneg":
		if len(n.list) == 2 {
			a, ok := evalBVExact(n.list[1], bv, bl)
			return -a, ok
		}
	case "bvadd":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			return a + b, ok1 && ok2
		}
	case "bvsub":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			return a - b, ok1 && ok2
		}
	case "bvmul":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			return a * b, ok1 && ok2
		}
	case "bvsdiv":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			if !ok1 || !ok2 || b == 0 {
				return 0, false
			}
			if a == math.MinInt64 && b == -1 {
				return math.MinInt64, true
			}
			return a / b, true
		}
	case "bvsrem":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			if !ok1 || !ok2 || b == 0 {
				return 0, false
			}
			if a == math.MinInt64 && b == -1 {
				return 0, true
			}
			return a % b, true
		}
	case "ite":
		if len(n.list) == 4 {
			c, ok := evalBoolExact(n.list[1], bv, bl)
			if !ok {
				return 0, false
			}
			if c {
				return evalBVExact(n.list[2], bv, bl)
			}
			return evalBVExact(n.list[3], bv, bl)
		}
	}
	return 0, false
}

func evalBoolExact(n *sNode, bv map[string]int64, bl map[string]bool) (bool, bool) {
	if n == nil {
		return false, false
	}
	if n.isAtom() {
		if n.atom == "true" {
			return true, true
		}
		if n.atom == "false" {
			return false, true
		}
		v, ok := bl[n.atom]
		return v, ok
	}
	op := n.list[0].atom
	switch op {
	case "not":
		if len(n.list) == 2 {
			v, ok := evalBoolExact(n.list[1], bv, bl)
			return !v, ok
		}
	case "and":
		for _, a := range n.list[1:] {
			v, ok := evalBoolExact(a, bv, bl)
			if !ok {
				return false, false
			}
			if !v {
				return false, true
			}
		}
		return true, true
	case "or":
		for _, a := range n.list[1:] {
			v, ok := evalBoolExact(a, bv, bl)
			if !ok {
				return false, false
			}
			if v {
				return true, true
			}
		}
		return false, true
	case "=>":
		if len(n.list) == 3 {
			l, ok1 := evalBoolExact(n.list[1], bv, bl)
			if !ok1 {
				return false, false
			}
			if !l {
				return true, true
			}
			return evalBoolExact(n.list[2], bv, bl)
		}
	case "bvsge", "bvsle", "bvslt", "bvsgt":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			if !ok1 || !ok2 {
				return false, false
			}
			switch op {
			case "bvsge":
				return a >= b, true
			case "bvsle":
				return a <= b, true
			case "bvslt":
				return a < b, true
			case "bvsgt":
				return a > b, true
			}
		}
	case "=":
		if len(n.list) == 3 {
			if a, ok1 := evalBVExact(n.list[1], bv, bl); ok1 {
				if b, ok2 := evalBVExact(n.list[2], bv, bl); ok2 {
					return a == b, true
				}
			}
			if a, ok1 := evalBoolExact(n.list[1], bv, bl); ok1 {
				if b, ok2 := evalBoolExact(n.list[2], bv, bl); ok2 {
					return a == b, true
				}
			}
			return false, false
		}
	case "add_ok":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			if !ok1 || !ok2 {
				return false, false
			}
			sum := new(big.Int).Add(big.NewInt(a), big.NewInt(b))
			return sum.Cmp(scMinI64) >= 0 && sum.Cmp(scMaxI64) <= 0, true
		}
	case "sub_ok":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			if !ok1 || !ok2 {
				return false, false
			}
			diff := new(big.Int).Sub(big.NewInt(a), big.NewInt(b))
			return diff.Cmp(scMinI64) >= 0 && diff.Cmp(scMaxI64) <= 0, true
		}
	case "mul_ok":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			if !ok1 || !ok2 {
				return false, false
			}
			prod := new(big.Int).Mul(big.NewInt(a), big.NewInt(b))
			return prod.Cmp(scMinI64) >= 0 && prod.Cmp(scMaxI64) <= 0, true
		}
	case "neg_ok":
		if len(n.list) == 2 {
			a, ok := evalBVExact(n.list[1], bv, bl)
			return a != math.MinInt64, ok
		}
	case "div_ok", "mod_ok":
		if len(n.list) == 3 {
			a, ok1 := evalBVExact(n.list[1], bv, bl)
			b, ok2 := evalBVExact(n.list[2], bv, bl)
			if !ok1 || !ok2 {
				return false, false
			}
			return b != 0 && !(a == math.MinInt64 && b == -1), true
		}
	}
	return false, false
}

// SelfCheckVC performs a fast, deterministic, zero-solver verification pass on
// a QF_BV verification condition:
//   - SelfCheckProved: proved sound by interval + linear difference constraints.
//   - SelfCheckRefuted: a concrete boundary witness violates vc.Formula under all assumptions.
//   - SelfCheckUnknown: neither proved nor refuted within lightweight bounds.
func SelfCheckVC(u *FuncUnit, vc VC) (SelfCheckStatus, string) {
	if u == nil || !u.Supported {
		return SelfCheckUnknown, "unsupported unit"
	}
	if u.Logic != "" && u.Logic != "QF_BV" {
		return SelfCheckUnknown, "unsupported logic " + u.Logic
	}

	env := newSCEnv()
	for _, d := range u.Decls {
		dn, err := parseSNode(d)
		if err != nil || len(dn.list) != 3 || dn.list[0].atom != "declare-const" {
			return SelfCheckUnknown, "unparsed declaration"
		}
		name := dn.list[1].atom
		sortNode := dn.list[2]
		if sortNode.isAtom() && sortNode.atom == "Bool" {
			env.boolVars[name] = true
		} else if !sortNode.isAtom() && len(sortNode.list) == 3 && sortNode.list[0].atom == "_" && sortNode.list[1].atom == "BitVec" && sortNode.list[2].atom == "64" {
			env.bvVars[name] = true
			env.intervals[name] = scTopInt64()
		}
	}

	var assertNodes []*sNode
	var defOrder []struct {
		name string
		expr *sNode
	}
	for _, a := range u.Assumptions {
		an, err := parseSNode(a)
		if err != nil || len(an.list) != 2 || an.list[0].atom != "assert" {
			return SelfCheckUnknown, "unparsed assumption"
		}
		body := an.list[1]
		assertNodes = append(assertNodes, body)
		if !body.isAtom() && len(body.list) == 3 && body.list[0].atom == "=" && body.list[1].isAtom() {
			lhsName := body.list[1].atom
			rhs := body.list[2]
			if (env.bvVars[lhsName] || env.boolVars[lhsName]) && !strings.HasPrefix(lhsName, "param_") {
				env.defs[lhsName] = rhs
				defOrder = append(defOrder, struct {
					name string
					expr *sNode
				}{name: lhsName, expr: rhs})
				continue
			}
		}
		env.assumeBool(body, true, 0)
	}

	formulaNode, err := parseSNode(vc.Formula)
	if err != nil {
		return SelfCheckUnknown, "unparsed VC formula"
	}

	// 1. Sound proof attempt via intervals + linear difference constraints.
	if env.provePred(formulaNode, 0) {
		return SelfCheckProved, "self-checked via interval/difference constraints"
	}

	// 2. Deterministic boundary refutation probe to catch forged PROVED entries.
	paramSet := make(map[string]bool, len(u.ParamSMT))
	var params []string
	for _, p := range u.ParamSMT {
		if !paramSet[p] {
			paramSet[p] = true
			params = append(params, p)
		}
	}
	sort.Strings(params)
	if len(params) == 0 || len(params) > 4 {
		return SelfCheckUnknown, "boundary probe skipped"
	}

	bvCandidates := func(name string) []int64 {
		iv, ok := env.intervals[name]
		if !ok {
			iv = scTopInt64()
		}
		raw := []int64{0, 1, -1, math.MaxInt64, math.MinInt64}
		if iv.lo.IsInt64() {
			lo := iv.lo.Int64()
			raw = append(raw, lo)
			if lo < math.MaxInt64 {
				raw = append(raw, lo+1)
			}
		}
		if iv.hi.IsInt64() {
			hi := iv.hi.Int64()
			raw = append(raw, hi)
			if hi > math.MinInt64 {
				raw = append(raw, hi-1)
			}
		}
		seen := make(map[int64]bool, len(raw))
		var out []int64
		for _, v := range raw {
			bv := big.NewInt(v)
			if !iv.contains(bv) || seen[v] {
				continue
			}
			seen[v] = true
			out = append(out, v)
			if len(out) >= 6 {
				break
			}
		}
		return out
	}

	boolVals := []bool{false, true}
	bvMap := make(map[string]int64, len(env.bvVars))
	blMap := make(map[string]bool, len(env.boolVars))
	const maxProbes = 1296
	probes := 0
	var refutation string

	var search func(idx int) bool
	search = func(idx int) bool {
		if probes >= maxProbes {
			return false
		}
		if idx == len(params) {
			probes++
			// Evaluate derived bindings in order.
			for _, d := range defOrder {
				if env.bvVars[d.name] {
					v, ok := evalBVExact(d.expr, bvMap, blMap)
					if !ok {
						return false
					}
					bvMap[d.name] = v
				} else if env.boolVars[d.name] {
					v, ok := evalBoolExact(d.expr, bvMap, blMap)
					if !ok {
						return false
					}
					blMap[d.name] = v
				}
			}
			for _, a := range assertNodes {
				v, ok := evalBoolExact(a, bvMap, blMap)
				if !ok || !v {
					return false
				}
			}
			okVal, evalOK := evalBoolExact(formulaNode, bvMap, blMap)
			if evalOK && !okVal {
				var parts []string
				for _, p := range params {
					if env.bvVars[p] {
						parts = append(parts, fmt.Sprintf("%s=%d", p, bvMap[p]))
					} else if env.boolVars[p] {
						parts = append(parts, fmt.Sprintf("%s=%t", p, blMap[p]))
					}
				}
				refutation = strings.Join(parts, ", ")
				return true
			}
			return false
		}
		p := params[idx]
		if env.bvVars[p] {
			for _, v := range bvCandidates(p) {
				bvMap[p] = v
				if search(idx + 1) {
					return true
				}
			}
		} else if env.boolVars[p] {
			for _, v := range boolVals {
				blMap[p] = v
				if search(idx + 1) {
					return true
				}
			}
		}
		return false
	}

	if search(0) {
		return SelfCheckRefuted, fmt.Sprintf("counterexample found (%s)", refutation)
	}
	return SelfCheckUnknown, "not discharged by lightweight self-check"
}
