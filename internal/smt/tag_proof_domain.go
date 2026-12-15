package smt

import (
	"fmt"
	"math"
	"strconv"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

type symDomain struct {
	kind    string // "bool", "int", "str", "union"
	allowF  bool
	allowT  bool
	lo      int64
	hi      int64
	exclInt map[int64]bool
	fixStr  bool
	strVal  string
	exclStr map[string]bool
	union   []symVal
}

func symDomainFromType(cp *checker.CheckedProgram, fi *checker.FuncInfo, sym string) (symDomain, bool) {
	var t *types.Type
	if strings.HasPrefix(sym, "param:") {
		name := strings.TrimPrefix(sym, "param:")
		for i := range fi.Decl.Params {
			if fi.Decl.Params[i].Name == name && i < len(fi.Params) {
				t = fi.Params[i]
				break
			}
		}
	} else if strings.HasPrefix(sym, "schema:") {
		rest := strings.TrimPrefix(sym, "schema:")
		if dot := strings.IndexByte(rest, '.'); dot > 0 {
			if sc, ok := cp.Schemas[rest[:dot]]; ok && sc != nil {
				if sf, exists := sc.FieldMap[rest[dot+1:]]; exists {
					t = sf.Type
				}
			}
		}
	}
	if t != nil && t.Kind == types.KOption {
		t = t.Elem
	}
	if t == nil {
		return symDomain{}, false
	}
	switch t.Kind {
	case types.KBool:
		return symDomain{kind: "bool", allowF: true, allowT: true}, true
	case types.KInt:
		return symDomain{kind: "int", lo: math.MinInt64, hi: math.MaxInt64, exclInt: map[int64]bool{}}, true
	case types.KString:
		return symDomain{kind: "str", exclStr: map[string]bool{}}, true
	case types.KNamed:
		if t.IsUnion {
			if len(t.Literals) == 0 {
				return symDomain{}, false
			}
			vals := make([]symVal, 0, len(t.Literals))
			for _, lit := range t.Literals {
				switch lit.Kind {
				case ast.LitBool:
					vals = append(vals, symVal{kind: "bool", b: lit.Bool})
				case ast.LitInt:
					vals = append(vals, symVal{kind: "int", i: lit.Int})
				case ast.LitString:
					vals = append(vals, symVal{kind: "str", s: lit.Str})
				default:
					return symDomain{}, false
				}
			}
			return symDomain{kind: "union", union: vals}, true
		}
		switch t.Base {
		case types.KBool:
			if len(t.Constraints) != 0 {
				return symDomain{}, false
			}
			return symDomain{kind: "bool", allowF: true, allowT: true}, true
		case types.KInt:
			d := symDomain{kind: "int", lo: math.MinInt64, hi: math.MaxInt64, exclInt: map[int64]bool{}}
			for _, c := range t.Constraints {
				if c.Kind == "range" && !c.IsFloat {
					if c.MinInt > d.lo {
						d.lo = c.MinInt
					}
					if c.MaxInt < d.hi {
						d.hi = c.MaxInt
					}
				} else {
					return symDomain{}, false
				}
			}
			return d, true
		case types.KString:
			d := symDomain{kind: "str", exclStr: map[string]bool{}}
			for _, c := range t.Constraints {
				if c.Kind == "nonempty" {
					d.exclStr[""] = true
				} else {
					// Conservative for regex/len/prefix/suffix/contains so we never synthesize an invalid witness.
					return symDomain{}, false
				}
			}
			return d, true
		}
	}
	return symDomain{}, false
}

func (d *symDomain) apply(op string, c symVal) (applied bool, empty bool) {
	switch d.kind {
	case "union":
		var kept []symVal
		for _, v := range d.union {
			tv := evalConstRel(op, v, c)
			if tv == triUnknown {
				return false, false
			}
			if tv == triTrue {
				kept = append(kept, v)
			}
		}
		d.union = kept
		return true, len(d.union) == 0
	case "bool":
		if c.kind != "bool" || (op != "==" && op != "!=") {
			return false, false
		}
		if evalConstRel(op, symVal{kind: "bool", b: false}, c) == triFalse {
			d.allowF = false
		}
		if evalConstRel(op, symVal{kind: "bool", b: true}, c) == triFalse {
			d.allowT = false
		}
		return true, !d.allowF && !d.allowT
	case "int":
		if c.kind != "int" {
			return false, false
		}
		switch op {
		case "==":
			if c.i > d.lo {
				d.lo = c.i
			}
			if c.i < d.hi {
				d.hi = c.i
			}
		case "!=":
			d.exclInt[c.i] = true
		case "<":
			if c.i == math.MinInt64 {
				d.lo = 1
				d.hi = 0
			} else if c.i-1 < d.hi {
				d.hi = c.i - 1
			}
		case "<=":
			if c.i < d.hi {
				d.hi = c.i
			}
		case ">":
			if c.i == math.MaxInt64 {
				d.lo = 1
				d.hi = 0
			} else if c.i+1 > d.lo {
				d.lo = c.i + 1
			}
		case ">=":
			if c.i > d.lo {
				d.lo = c.i
			}
		default:
			return false, false
		}
		return true, len(d.sample(1)) == 0
	case "str":
		if c.kind != "str" {
			return false, false
		}
		switch op {
		case "==":
			if d.fixStr && d.strVal != c.s {
				return true, true
			}
			d.fixStr = true
			d.strVal = c.s
			return true, d.exclStr[d.strVal]
		case "!=":
			d.exclStr[c.s] = true
			return true, d.fixStr && d.exclStr[d.strVal]
		default:
			return false, false
		}
	}
	return false, false
}

func (d *symDomain) sample(limit int) []symVal {
	var out []symVal
	switch d.kind {
	case "union":
		for _, v := range d.union {
			out = append(out, v)
			if len(out) >= limit {
				break
			}
		}
	case "bool":
		if d.allowT {
			out = append(out, symVal{kind: "bool", b: true})
		}
		if len(out) < limit && d.allowF {
			out = append(out, symVal{kind: "bool", b: false})
		}
	case "int":
		if d.lo > d.hi {
			return nil
		}
		v := d.lo
		for {
			if !d.exclInt[v] {
				out = append(out, symVal{kind: "int", i: v})
				if len(out) >= limit {
					break
				}
			}
			if v == d.hi {
				break
			}
			v++
		}
	case "str":
		if d.fixStr {
			if !d.exclStr[d.strVal] {
				out = append(out, symVal{kind: "str", s: d.strVal})
			}
			return out
		}
		for _, cand := range []string{"a", "b", "c", ""} {
			if !d.exclStr[cand] {
				out = append(out, symVal{kind: "str", s: cand})
				if len(out) >= limit {
					return out
				}
			}
		}
		for i := 0; len(out) < limit; i++ {
			cand := fmt.Sprintf("v%d", i)
			if !d.exclStr[cand] {
				out = append(out, symVal{kind: "str", s: cand})
			}
		}
	}
	return out
}

func formatSymVal(v symVal) string {
	switch v.kind {
	case "bool":
		return strconv.FormatBool(v.b)
	case "int":
		return strconv.FormatInt(v.i, 10)
	case "str":
		return strconv.Quote(v.s)
	default:
		return "?"
	}
}

func displaySymName(sym string) string {
	sym = strings.TrimPrefix(sym, "schema:")
	sym = strings.TrimPrefix(sym, "param:")
	return sym
}

func factsHaveDirectContradiction(cp *checker.CheckedProgram, fi *checker.FuncInfo, facts []pathFact) bool {
	doms := make(map[string]*symDomain)
	for _, f := range facts {
		if f.lhs.kind == "unknown" || f.rhs.kind == "unknown" {
			continue
		}
		if tv := evalConstRel(f.op, f.lhs, f.rhs); tv == triFalse {
			return true
		}
		if f.lhs.kind == "sym" && f.rhs.kind == "sym" {
			if f.lhs == f.rhs && !isFloatRel(f.lhs, f.rhs) && (f.op == "!=" || f.op == "<" || f.op == ">") {
				return true
			}
			continue
		}
		sym, op, c := "", f.op, f.rhs
		if f.lhs.kind == "sym" {
			sym = f.lhs.sym
		} else if f.rhs.kind == "sym" {
			sym = f.rhs.sym
			op = flipRelOp(f.op)
			c = f.lhs
		} else {
			continue
		}
		d, ok := doms[sym]
		if !ok {
			initD, known := symDomainFromType(cp, fi, sym)
			if !known {
				doms[sym] = nil
				continue
			}
			d = &initD
			doms[sym] = d
		}
		if d == nil {
			continue
		}
		if applied, empty := d.apply(op, c); applied && empty {
			return true
		}
	}
	return false
}

func solveBuiltinFacts(cp *checker.CheckedProgram, fi *checker.FuncInfo, facts []pathFact) (map[string]string, bool) {
	doms := make(map[string]*symDomain)
	ensureDom := func(sym string) (*symDomain, bool) {
		if d, ok := doms[sym]; ok {
			return d, true
		}
		initD, ok := symDomainFromType(cp, fi, sym)
		if !ok {
			return nil, false
		}
		d := &initD
		doms[sym] = d
		return d, true
	}
	var pairs []pathFact
	for _, f := range facts {
		if f.lhs.kind == "unknown" || f.rhs.kind == "unknown" {
			return nil, false
		}
		if tv := evalConstRel(f.op, f.lhs, f.rhs); tv != triUnknown {
			if tv == triFalse {
				return nil, false
			}
			continue
		}
		if f.lhs.kind == "sym" && f.rhs.kind == "sym" {
			if f.lhs == f.rhs && !isFloatRel(f.lhs, f.rhs) {
				if f.op == "!=" || f.op == "<" || f.op == ">" {
					return nil, false
				}
				if _, ok := ensureDom(f.lhs.sym); !ok {
					return nil, false
				}
				continue
			}
			if _, ok := ensureDom(f.lhs.sym); !ok {
				return nil, false
			}
			if _, ok := ensureDom(f.rhs.sym); !ok {
				return nil, false
			}
			pairs = append(pairs, f)
			continue
		}
		sym, op, c := "", f.op, f.rhs
		if f.lhs.kind == "sym" {
			sym = f.lhs.sym
		} else if f.rhs.kind == "sym" {
			sym = f.rhs.sym
			op = flipRelOp(f.op)
			c = f.lhs
		} else {
			return nil, false
		}
		d, ok := ensureDom(sym)
		if !ok {
			return nil, false
		}
		applied, empty := d.apply(op, c)
		if !applied || empty {
			return nil, false
		}
	}
	ce := make(map[string]string, len(doms))
	usedInPair := make(map[string]bool)
	for _, pf := range pairs {
		if usedInPair[pf.lhs.sym] || usedInPair[pf.rhs.sym] {
			return nil, false
		}
		usedInPair[pf.lhs.sym] = true
		usedInPair[pf.rhs.sym] = true
		ls := doms[pf.lhs.sym].sample(2)
		rs := doms[pf.rhs.sym].sample(2)
		found := false
		for _, lv := range ls {
			for _, rv := range rs {
				if evalConstRel(pf.op, lv, rv) == triTrue {
					ce[displaySymName(pf.lhs.sym)] = formatSymVal(lv)
					ce[displaySymName(pf.rhs.sym)] = formatSymVal(rv)
					found = true
					break
				}
			}
			if found {
				break
			}
		}
		if !found {
			return nil, false
		}
	}
	for sym, d := range doms {
		if usedInPair[sym] {
			continue
		}
		s := d.sample(1)
		if len(s) == 0 {
			return nil, false
		}
		ce[displaySymName(sym)] = formatSymVal(s[0])
	}
	return ce, true
}

func findBuiltinFalsifyingWitness(cp *checker.CheckedProgram, fi *checker.FuncInfo, pred ast.Expr, paramSubst map[string]string, st *bState) (map[string]string, bool) {
	const maxClauses = 16
	var collect func(e ast.Expr, wantTruth bool) [][]pathFact
	collect = func(e ast.Expr, wantTruth bool) [][]pathFact {
		switch x := e.(type) {
		case *ast.UnaryExpr:
			if x.Op == "!" {
				return collect(x.X, !wantTruth)
			}
			return nil
		case *ast.BinaryExpr:
			if (x.Op == "&&" && !wantTruth) || (x.Op == "||" && wantTruth) {
				out := append(collect(x.X, wantTruth), collect(x.Y, wantTruth)...)
				if len(out) > maxClauses {
					out = out[:maxClauses]
				}
				return out
			}
			if (x.Op == "&&" && wantTruth) || (x.Op == "||" && !wantTruth) {
				l := collect(x.X, wantTruth)
				r := collect(x.Y, wantTruth)
				var out [][]pathFact
				for _, lc := range l {
					for _, rc := range r {
						merged := make([]pathFact, 0, len(lc)+len(rc))
						merged = append(merged, lc...)
						merged = append(merged, rc...)
						out = append(out, merged)
						if len(out) >= maxClauses {
							return out
						}
					}
				}
				return out
			}
			lv := evalProvesVal(cp, x.X, paramSubst, st)
			rv := evalProvesVal(cp, x.Y, paramSubst, st)
			flt := isFloatRel(lv, rv) || typeIsFloat(cp.ExprTypes[x.X]) || typeIsFloat(cp.ExprTypes[x.Y])
			effOp := x.Op
			if negateRelOp(effOp) == "" {
				return nil
			}
			if !wantTruth {
				effOp = negateRelOpFor(effOp, flt)
			}
			if effOp == "" {
				return nil
			}
			if lv.kind == "unknown" || rv.kind == "unknown" {
				return nil
			}
			if tv := evalConstRel(effOp, lv, rv); tv != triUnknown {
				if tv == triTrue {
					return [][]pathFact{{}}
				}
				return nil
			}
			return [][]pathFact{{{op: effOp, lhs: lv, rhs: rv}}}
		default:
			v := evalProvesVal(cp, e, paramSubst, st)
			if v.kind == "bool" {
				if v.b == wantTruth {
					return [][]pathFact{{}}
				}
				return nil
			}
			if v.kind == "sym" {
				return [][]pathFact{{{op: "==", lhs: v, rhs: symVal{kind: "bool", b: wantTruth}}}}
			}
			return nil
		}
	}
	for _, extra := range collect(pred, false) {
		combined := make([]pathFact, 0, len(st.facts)+len(extra))
		combined = append(combined, st.facts...)
		combined = append(combined, extra...)
		if ce, ok := solveBuiltinFacts(cp, fi, combined); ok {
			return ce, true
		}
	}
	return nil, false
}
