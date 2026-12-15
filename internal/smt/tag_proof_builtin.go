package smt

import (
	"fmt"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

// --- Built-in sound 3-valued straight-line path discharger ---

type tri int

const (
	triUnknown tri = iota
	triTrue
	triFalse
)

type symVal struct {
	kind    string // "sym", "bool", "int", "str", "unknown"
	sym     string
	b       bool
	i       int64
	s       string
	isFloat bool
}

func typeIsFloat(t *types.Type) bool {
	for t != nil && t.Kind == types.KOption {
		t = t.Elem
	}
	return t != nil && t.PrimitiveKind() == types.KFloat
}

func schemaFieldType(cp *checker.CheckedProgram, capPath string) *types.Type {
	if cp == nil {
		return nil
	}
	scName, keyPath, ok := strings.Cut(capPath, ".")
	if !ok {
		return nil
	}
	sc := cp.Schemas[scName]
	if sc == nil {
		return nil
	}
	if sf, exists := sc.FieldMap[keyPath]; exists {
		return sf.Type
	}
	return nil
}

func isFloatRel(l, r symVal) bool {
	return l.isFloat || r.isFloat
}

func negateRelOpFor(op string, isFloat bool) string {
	if !isFloat {
		return negateRelOp(op)
	}
	// Under IEEE-754 NaN semantics, !(x == y) <=> (x != y), but ordering negations do not invert.
	switch op {
	case "==":
		return "!="
	case "!=":
		return "=="
	default:
		return ""
	}
}

type pathFact struct {
	op  string // "==", "!=", "<", "<=", ">", ">="
	lhs symVal
	rhs symVal
}

type coreCondKind int

const (
	condAtom coreCondKind = iota
	condNot
	condRel
	condAndOr
)

type coreBoolCond struct {
	kind  coreCondKind
	op    string
	atom  checker.CoreAtom
	inner *coreBoolCond
	lhs   *coreBoolCond
	rhs   *coreBoolCond
	left  checker.CoreAtom
	right checker.CoreAtom
}

type bState struct {
	vars           map[int]symVal
	params         map[string]symVal
	schema         map[string]symVal
	temps          map[string]symVal
	tempSchemaCap  map[string]string
	tempResultKind map[string]string
	tempConds      map[string]coreBoolCond
	facts          []pathFact
	cond           bool // true if branch condition was assumed on this path
	hasUnknownCond bool // true if an unsupported condition or fallible op was crossed
	unsat          bool // true if a direct constant contradiction was assumed
}

func (s *bState) clone() *bState {
	c := &bState{
		vars:           make(map[int]symVal, len(s.vars)),
		params:         make(map[string]symVal, len(s.params)),
		schema:         make(map[string]symVal, len(s.schema)),
		temps:          make(map[string]symVal, len(s.temps)),
		tempSchemaCap:  make(map[string]string, len(s.tempSchemaCap)),
		tempResultKind: make(map[string]string, len(s.tempResultKind)),
		tempConds:      make(map[string]coreBoolCond, len(s.tempConds)),
		facts:          append([]pathFact(nil), s.facts...),
		cond:           s.cond,
		hasUnknownCond: s.hasUnknownCond,
		unsat:          s.unsat,
	}
	for k, v := range s.vars {
		c.vars[k] = v
	}
	for k, v := range s.params {
		c.params[k] = v
	}
	for k, v := range s.schema {
		c.schema[k] = v
	}
	for k, v := range s.temps {
		c.temps[k] = v
	}
	for k, v := range s.tempSchemaCap {
		c.tempSchemaCap[k] = v
	}
	for k, v := range s.tempResultKind {
		c.tempResultKind[k] = v
	}
	for k, v := range s.tempConds {
		c.tempConds[k] = v
	}
	return c
}

func (s *bState) getSchema(cp *checker.CheckedProgram, capPath string) symVal {
	if v, ok := s.schema[capPath]; ok {
		return v
	}
	v := symVal{kind: "sym", sym: "schema:" + capPath, isFloat: typeIsFloat(schemaFieldType(cp, capPath))}
	s.schema[capPath] = v
	return v
}

func tryBuiltinTagProof(cp *checker.CheckedProgram, fi *checker.FuncInfo, pred ast.Expr, paramSubst map[string]string) (tri, string, map[string]string) {
	if cp == nil || cp.Core == nil || cp.Core.Funcs[fi.Decl.Name] == nil {
		return triUnknown, "", nil
	}
	cf := cp.Core.Funcs[fi.Decl.Name]
	init := &bState{
		vars:           make(map[int]symVal),
		params:         make(map[string]symVal),
		schema:         make(map[string]symVal),
		temps:          make(map[string]symVal),
		tempSchemaCap:  make(map[string]string),
		tempResultKind: make(map[string]string),
		tempConds:      make(map[string]coreBoolCond),
	}
	for _, p := range cf.Params {
		sv := symVal{kind: "sym", sym: "param:" + p.Name, isFloat: typeIsFloat(p.Type)}
		init.params[p.Name] = sv
		if p.SymID > 0 {
			init.vars[p.SymID] = sv
		}
	}
	isResult := fi.Return != nil && fi.Return.Kind == types.KResult
	var okExits []*bState
	overflowed := false
	const maxPaths = 64

	evalAtom := func(a checker.CoreAtom, st *bState) symVal {
		switch a.Kind {
		case checker.CoreAtomLit:
			switch a.Lit.Kind {
			case ast.LitBool:
				return symVal{kind: "bool", b: a.Lit.Bool}
			case ast.LitInt:
				return symVal{kind: "int", i: a.Lit.Int}
			case ast.LitString:
				return symVal{kind: "str", s: a.Lit.Str}
			case ast.LitFloat:
				return symVal{kind: "unknown", isFloat: true}
			}
		case checker.CoreAtomSym:
			if v, has := st.vars[a.SymID]; has {
				return v
			}
			return symVal{kind: "unknown", isFloat: typeIsFloat(a.Type)}
		case checker.CoreAtomConst:
			if a.Const != nil {
				switch a.Const.Kind {
				case ast.LitBool:
					return symVal{kind: "bool", b: a.Const.Bool}
				case ast.LitInt:
					return symVal{kind: "int", i: a.Const.Int}
				case ast.LitString:
					return symVal{kind: "str", s: a.Const.Str}
				case ast.LitFloat:
					return symVal{kind: "unknown", isFloat: true}
				}
			}
		case checker.CoreAtomTemp:
			if v, has := st.temps[a.Name]; has {
				return v
			}
		}
		return symVal{kind: "unknown", isFloat: typeIsFloat(a.Type)}
	}

	var assumeCond func(c coreBoolCond, truth bool, st *bState) []*bState
	assumeCond = func(c coreBoolCond, truth bool, st *bState) []*bState {
		if overflowed || st.unsat {
			return nil
		}
		st.cond = true
		switch c.kind {
		case condNot:
			if c.inner != nil {
				return assumeCond(*c.inner, !truth, st)
			}
			st.hasUnknownCond = true
			return []*bState{st}
		case condAndOr:
			if (c.op == "&&" && truth) || (c.op == "||" && !truth) {
				mid := assumeCond(*c.lhs, truth, st)
				var out []*bState
				for _, m := range mid {
					out = append(out, assumeCond(*c.rhs, truth, m)...)
					if len(out) > maxPaths {
						overflowed = true
						return nil
					}
				}
				return out
			}
			if (c.op == "&&" && !truth) || (c.op == "||" && truth) {
				c1 := assumeCond(*c.lhs, truth, st.clone())
				c2 := assumeCond(*c.rhs, truth, st)
				out := append(c1, c2...)
				if len(out) > maxPaths {
					overflowed = true
					return nil
				}
				return out
			}
			st.hasUnknownCond = true
			return []*bState{st}
		case condRel:
			l := evalAtom(c.left, st)
			r := evalAtom(c.right, st)
			flt := isFloatRel(l, r) || typeIsFloat(c.left.Type) || typeIsFloat(c.right.Type)
			if flt {
				l.isFloat = true
				r.isFloat = true
			}
			op := c.op
			if negateRelOp(op) == "" {
				op = ""
			} else if !truth {
				op = negateRelOpFor(op, flt)
			}
			if op != "" {
				if l.kind == "unknown" || r.kind == "unknown" {
					st.hasUnknownCond = true
					return []*bState{st}
				}
				if tv := evalConstRel(op, l, r); tv != triUnknown {
					if tv == triFalse {
						st.unsat = true
						return nil
					}
					return []*bState{st}
				}
				if l == r && l.kind == "sym" && !flt {
					if op == "!=" || op == "<" || op == ">" {
						st.unsat = true
						return nil
					}
					return []*bState{st}
				}
				st.facts = append(st.facts, pathFact{op: op, lhs: l, rhs: r})
				return []*bState{st}
			}
			st.hasUnknownCond = true
			return []*bState{st}
		default:
			if c.atom.Kind == checker.CoreAtomTemp {
				if sub, ok := st.tempConds[c.atom.Name]; ok {
					return assumeCond(sub, truth, st)
				}
			}
			v := evalAtom(c.atom, st)
			if v.kind == "bool" {
				if v.b != truth {
					st.unsat = true
					return nil
				}
				return []*bState{st}
			}
			if v.kind == "sym" {
				st.facts = append(st.facts, pathFact{op: "==", lhs: v, rhs: symVal{kind: "bool", b: truth}})
				return []*bState{st}
			}
			st.hasUnknownCond = true
			return []*bState{st}
		}
	}

	assumeAtom := func(a checker.CoreAtom, truth bool, st *bState) []*bState {
		if a.Kind == checker.CoreAtomTemp {
			if c, ok := st.tempConds[a.Name]; ok {
				return assumeCond(c, truth, st)
			}
		}
		return assumeCond(coreBoolCond{kind: condAtom, atom: a}, truth, st)
	}

	havocWrites := func(st *bState, writes []string) {
		for _, w := range writes {
			for k := range st.schema {
				if schemaCapOverlaps(w, k) {
					st.schema[k] = symVal{kind: "unknown", isFloat: st.schema[k].isFloat}
				}
			}
			if strings.Contains(w, ".") {
				st.schema[w] = symVal{kind: "unknown", isFloat: typeIsFloat(schemaFieldType(cp, w))}
			}
		}
	}

	var stepStmts func(stmts []checker.CoreStmt, states []*bState) []*bState
	var stepMatch func(m *checker.CoreStmt, states []*bState) []*bState

	stepMatch = func(m *checker.CoreStmt, states []*bState) []*bState {
		if m == nil || overflowed {
			return nil
		}
		if m.ValueMode {
			overflowed = true
			return nil
		}
		if len(m.Args) == 0 {
			return states
		}
		subj := m.Args[0]
		var out []*bState
		for _, st := range states {
			if overflowed {
				return nil
			}
			rems := []*bState{st.clone()}
			for i := range m.Arms {
				if overflowed {
					return nil
				}
				arm := &m.Arms[i]
				var armStates []*bState
				var nextRems []*bState
				if arm.Pattern.Kind == ast.PatLiterals && len(arm.Pattern.Literals) > 0 {
					for _, r := range rems {
						for _, lit := range arm.Pattern.Literals {
							rc := coreBoolCond{
								kind:  condRel,
								op:    "==",
								left:  subj,
								right: checker.CoreAtom{Kind: checker.CoreAtomLit, Lit: lit},
							}
							armStates = append(armStates, assumeCond(rc, true, r.clone())...)
						}
						curRem := []*bState{r}
						for _, lit := range arm.Pattern.Literals {
							if len(curRem) == 0 || overflowed {
								break
							}
							rc := coreBoolCond{
								kind:  condRel,
								op:    "==",
								left:  subj,
								right: checker.CoreAtom{Kind: checker.CoreAtomLit, Lit: lit},
							}
							var nr []*bState
							for _, cr := range curRem {
								nr = append(nr, assumeCond(rc, false, cr)...)
							}
							curRem = nr
						}
						nextRems = append(nextRems, curRem...)
					}
				} else if arm.Pattern.Kind == ast.PatWildcard {
					armStates = rems
					nextRems = nil
				} else {
					for _, r := range rems {
						a := r.clone()
						a.hasUnknownCond = true
						armStates = append(armStates, a)
						r.hasUnknownCond = true
						nextRems = append(nextRems, r)
					}
				}
				if overflowed || len(armStates) > maxPaths || len(nextRems) > maxPaths {
					overflowed = true
					return nil
				}
				if arm.BindSym > 0 {
					for _, as := range armStates {
						as.vars[arm.BindSym] = symVal{kind: "unknown", isFloat: typeIsFloat(arm.BindType)}
					}
				}
				if len(arm.Body) > 0 {
					armStates = stepStmts(arm.Body, armStates)
				}
				out = append(out, armStates...)
				if overflowed || len(out) > maxPaths {
					overflowed = true
					return nil
				}
				rems = nextRems
			}
		}
		return out
	}

	stepStmts = func(stmts []checker.CoreStmt, states []*bState) []*bState {
		if overflowed {
			return nil
		}
		cur := states
		for idx := range stmts {
			if len(cur) == 0 || overflowed {
				return nil
			}
			if len(cur) > maxPaths {
				overflowed = true
				return nil
			}
			s := &stmts[idx]
			var next []*bState
			switch s.Op {
			case checker.CoreOpBlock:
				next = stepStmts(s.Body, cur)

			case checker.CoreOpBind:
				if len(s.Args) != 1 {
					next = cur
					break
				}
				for _, st := range cur {
					v := evalAtom(s.Args[0], st)
					if s.DestSym > 0 {
						st.vars[s.DestSym] = v
					}
					next = append(next, st)
				}

			case checker.CoreOpAssign:
				if len(s.Args) != 1 {
					next = cur
					break
				}
				for _, st := range cur {
					v := evalAtom(s.Args[0], st)
					if s.DestSym > 0 {
						st.vars[s.DestSym] = v
					}
					next = append(next, st)
				}

			case checker.CoreOpUnary:
				if len(s.Args) != 1 {
					next = cur
					break
				}
				for _, st := range cur {
					inner := evalAtom(s.Args[0], st)
					if s.Text == "!" {
						if inner.kind == "bool" {
							st.temps[s.Dest] = symVal{kind: "bool", b: !inner.b}
						} else {
							st.temps[s.Dest] = symVal{kind: "unknown", isFloat: typeIsFloat(s.Type)}
						}
						sub := coreBoolCond{kind: condAtom, atom: s.Args[0]}
						if s.Args[0].Kind == checker.CoreAtomTemp {
							if c, ok := st.tempConds[s.Args[0].Name]; ok {
								sub = c
							}
						}
						st.tempConds[s.Dest] = coreBoolCond{kind: condNot, inner: &sub}
					} else if s.Text == "-" {
						if inner.kind == "int" && inner.i != -1<<63 {
							st.temps[s.Dest] = symVal{kind: "int", i: -inner.i}
						} else {
							if typeIsFloat(s.Args[0].Type) {
								st.temps[s.Dest] = symVal{kind: "unknown", isFloat: true}
							} else {
								st.hasUnknownCond = true
								st.temps[s.Dest] = symVal{kind: "unknown"}
							}
						}
					} else {
						st.hasUnknownCond = true
						st.temps[s.Dest] = symVal{kind: "unknown", isFloat: typeIsFloat(s.Type)}
					}
					next = append(next, st)
				}

			case checker.CoreOpBinary:
				if len(s.Args) != 2 {
					next = cur
					break
				}
				for _, st := range cur {
					if s.Text == "+" || s.Text == "-" || s.Text == "*" || s.Text == "/" || s.Text == "%" {
						if s.Text == "/" || s.Text == "%" {
							rv := evalAtom(s.Args[1], st)
							if rv.kind != "int" || rv.i == 0 || rv.i == -1 {
								st.hasUnknownCond = true
							}
						} else {
							st.hasUnknownCond = true
						}
						st.temps[s.Dest] = symVal{kind: "unknown", isFloat: typeIsFloat(s.Type)}
					} else if negateRelOp(s.Text) != "" {
						st.tempConds[s.Dest] = coreBoolCond{
							kind:  condRel,
							op:    s.Text,
							left:  s.Args[0],
							right: s.Args[1],
						}
						st.temps[s.Dest] = symVal{kind: "unknown"}
					} else {
						st.hasUnknownCond = true
						st.temps[s.Dest] = symVal{kind: "unknown", isFloat: typeIsFloat(s.Type)}
					}
					next = append(next, st)
				}

			case checker.CoreOpShortCircuit:
				if len(s.Args) != 2 {
					next = cur
					break
				}
				for _, st := range cur {
					var lc, rc coreBoolCond
					if s.Args[0].Kind == checker.CoreAtomTemp {
						if c, ok := st.tempConds[s.Args[0].Name]; ok {
							lc = c
						} else {
							lc = coreBoolCond{kind: condAtom, atom: s.Args[0]}
						}
					} else {
						lc = coreBoolCond{kind: condAtom, atom: s.Args[0]}
					}
					if len(s.RHSPrep) > 0 {
						// Evaluate RHSPrep on a temporary state to inspect its condition/effects.
						// Note: if RHSPrep has flow calls or opaque failures, record conservatively.
						if len(checker.CoreCollectFlowCalls(s.RHSPrep)) > 0 {
							st.hasUnknownCond = true
							for _, fc := range checker.CoreCollectFlowCalls(s.RHSPrep) {
								if callee := cp.Funcs[fc.Text]; callee != nil {
									havocWrites(st, callee.Writes)
								}
							}
						}
						rhsStates := stepStmts(s.RHSPrep, []*bState{st.clone()})
						if len(rhsStates) > 0 {
							rs := rhsStates[0]
							if rs.hasUnknownCond {
								st.hasUnknownCond = true
							}
							for k, v := range rs.tempConds {
								st.tempConds[k] = v
							}
							for k, v := range rs.temps {
								st.temps[k] = v
							}
						}
					}
					if s.Args[1].Kind == checker.CoreAtomTemp {
						if c, ok := st.tempConds[s.Args[1].Name]; ok {
							rc = c
						} else {
							rc = coreBoolCond{kind: condAtom, atom: s.Args[1]}
						}
					} else {
						rc = coreBoolCond{kind: condAtom, atom: s.Args[1]}
					}
					st.tempConds[s.Dest] = coreBoolCond{
						kind: condAndOr,
						op:   s.Text,
						lhs:  &lc,
						rhs:  &rc,
					}
					st.temps[s.Dest] = symVal{kind: "unknown"}
					next = append(next, st)
				}

			case checker.CoreOpSchemaRead:
				for _, st := range cur {
					if s.Dest != "" {
						st.tempSchemaCap[s.Dest] = s.Schema + "." + s.Key
					}
					next = append(next, st)
				}

			case checker.CoreOpTry:
				for _, st := range cur {
					var capPath string
					if len(s.Args) == 1 && s.Args[0].Kind == checker.CoreAtomTemp {
						capPath = st.tempSchemaCap[s.Args[0].Name]
					}
					if capPath != "" {
						st.temps[s.Dest] = st.getSchema(cp, capPath)
					} else {
						st.hasUnknownCond = true
						st.temps[s.Dest] = symVal{kind: "unknown", isFloat: typeIsFloat(s.Type)}
					}
					next = append(next, st)
				}

			case checker.CoreOpCall:
				for _, st := range cur {
					if s.CallKind == checker.CoreCallBuiltin && s.Dest != "" {
						if s.Text == "Ok" {
							st.tempResultKind[s.Dest] = "Ok"
						} else if s.Text == "Err" {
							st.tempResultKind[s.Dest] = "Err"
						}
					}
					if s.CallKind == checker.CoreCallFlow || s.IsFlowCall {
						st.hasUnknownCond = true
						if callee := cp.Funcs[s.Text]; callee != nil {
							havocWrites(st, callee.Writes)
						}
					}
					if s.Dest != "" {
						st.temps[s.Dest] = symVal{kind: "unknown", isFloat: typeIsFloat(s.Type)}
					}
					next = append(next, st)
				}

			case checker.CoreOpEmit:
				for _, st := range cur {
					if s.EmitKind == ast.EmitSet {
						capPath := s.Schema + "." + s.Key
						var v symVal
						if len(s.Args) >= 1 {
							v = evalAtom(s.Args[0], st)
						}
						havocWrites(st, []string{capPath})
						st.schema[capPath] = v
					} else {
						st.hasUnknownCond = true
						havocWrites(st, []string{s.Schema})
					}
					next = append(next, st)
				}

			case checker.CoreOpMatch:
				next = stepMatch(s, cur)

			case checker.CoreOpReturn:
				for _, st := range cur {
					if isResult {
						rk := ""
						if len(s.Args) == 1 && s.Args[0].Kind == checker.CoreAtomTemp {
							rk = st.tempResultKind[s.Args[0].Name]
						}
						if rk == "Err" {
							continue
						}
						if rk == "Ok" {
							okExits = append(okExits, st)
							continue
						}
						st.hasUnknownCond = true
						okExits = append(okExits, st)
					} else {
						okExits = append(okExits, st)
					}
				}

			case checker.CoreOpIf:
				for _, st := range cur {
					rems := []*bState{st.clone()}
					for _, br := range s.Branches {
						condHasCalls := len(checker.CoreCollectFlowCalls(br.Prep)) > 0
						var tStates, nextRems []*bState
						for _, r := range rems {
							if len(br.Prep) > 0 {
								prepOut := stepStmts(br.Prep, []*bState{r})
								if len(prepOut) == 0 || overflowed {
									overflowed = true
									return nil
								}
								r = prepOut[0]
							}
							if condHasCalls {
								r.cond = true
								tStates = append(tStates, r.clone())
								nextRems = append(nextRems, r)
							} else {
								tStates = append(tStates, assumeAtom(br.Cond, true, r.clone())...)
								nextRems = append(nextRems, assumeAtom(br.Cond, false, r)...)
							}
							if overflowed || len(tStates) > maxPaths || len(nextRems) > maxPaths {
								overflowed = true
								return nil
							}
						}
						next = append(next, stepStmts(br.Body, tStates)...)
						rems = nextRems
					}
					if len(s.Else) > 0 {
						next = append(next, stepStmts(s.Else, rems)...)
					} else {
						next = append(next, rems...)
					}
				}

			case checker.CoreOpWhile, checker.CoreOpForIn:
				overflowed = true
				return nil

			case checker.CoreOpExpr:
				next = cur

			default:
				for _, st := range cur {
					st.hasUnknownCond = true
					if s.Dest != "" {
						st.temps[s.Dest] = symVal{kind: "unknown", isFloat: typeIsFloat(s.Type)}
					}
					next = append(next, st)
				}
			}
			cur = next
		}
		return cur
	}

	fallthroughs := stepStmts(cf.Body, []*bState{init})
	if overflowed {
		return triUnknown, "", nil
	}
	if !isResult {
		okExits = append(okExits, fallthroughs...)
	}
	allTrue := true
	for _, st := range okExits {
		if st.unsat || factsHaveDirectContradiction(cp, fi, st.facts) {
			continue
		}
		tv := evalProvesBuiltin(cp, pred, paramSubst, st)
		if tv == triTrue {
			continue
		}
		allTrue = false
		if !st.hasUnknownCond {
			if tv == triFalse {
				if ce, ok := solveBuiltinFacts(cp, fi, st.facts); ok {
					return triFalse, fmt.Sprintf("reachable Ok exit contradicts proves (%s)", ast.FormatExpr(pred)), ce
				}
			} else if ce, ok := findBuiltinFalsifyingWitness(cp, fi, pred, paramSubst, st); ok {
				return triFalse, fmt.Sprintf("reachable Ok exit does not guarantee proves (%s)", ast.FormatExpr(pred)), ce
			}
		}
	}
	if allTrue {
		return triTrue, "", nil
	}
	return triUnknown, "", nil
}

func evalProvesVal(cp *checker.CheckedProgram, e ast.Expr, paramSubst map[string]string, st *bState) symVal {
	switch x := e.(type) {
	case *ast.LitExpr:
		switch x.Lit.Kind {
		case ast.LitBool:
			return symVal{kind: "bool", b: x.Lit.Bool}
		case ast.LitInt:
			return symVal{kind: "int", i: x.Lit.Int}
		case ast.LitString:
			return symVal{kind: "str", s: x.Lit.Str}
		case ast.LitFloat:
			return symVal{kind: "unknown", isFloat: true}
		}
	case *ast.IdentExpr:
		if flowParam, ok := paramSubst[x.Name]; ok {
			if v, has := st.params[flowParam]; has {
				return v
			}
			return symVal{kind: "unknown", isFloat: typeIsFloat(cp.ExprTypes[x])}
		}
		if sid, ok := cp.IdentSymID[x]; ok && sid > 0 {
			return symVal{kind: "unknown", isFloat: typeIsFloat(cp.ExprTypes[x])}
		}
		if ci, ok := cp.Consts[x.Name]; ok && ci.Value != nil {
			switch ci.Value.Kind {
			case ast.LitBool:
				return symVal{kind: "bool", b: ci.Value.Bool}
			case ast.LitInt:
				return symVal{kind: "int", i: ci.Value.Int}
			case ast.LitString:
				return symVal{kind: "str", s: ci.Value.Str}
			case ast.LitFloat:
				return symVal{kind: "unknown", isFloat: true}
			}
		}
	case *ast.FieldExpr:
		if parts, ok := ast.FlattenFieldChain(x); ok && len(parts) >= 2 {
			if _, isSchema := cp.Schemas[parts[0]]; isSchema {
				return st.getSchema(cp, parts[0]+"."+strings.Join(parts[1:], "."))
			}
		}
	case *ast.UnaryExpr:
		inner := evalProvesVal(cp, x.X, paramSubst, st)
		if x.Op == "!" && inner.kind == "bool" {
			return symVal{kind: "bool", b: !inner.b}
		}
		if x.Op == "-" && inner.kind == "int" && inner.i != -1<<63 {
			return symVal{kind: "int", i: -inner.i}
		}
	}
	return symVal{kind: "unknown", isFloat: typeIsFloat(cp.ExprTypes[e])}
}

func evalProvesBuiltin(cp *checker.CheckedProgram, e ast.Expr, paramSubst map[string]string, st *bState) tri {
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if x.Op == "!" {
			sub := evalProvesBuiltin(cp, x.X, paramSubst, st)
			if sub == triTrue {
				return triFalse
			}
			if sub == triFalse {
				return triTrue
			}
			return triUnknown
		}
	case *ast.BinaryExpr:
		if x.Op == "&&" {
			l := evalProvesBuiltin(cp, x.X, paramSubst, st)
			r := evalProvesBuiltin(cp, x.Y, paramSubst, st)
			if l == triFalse || (l != triUnknown && r == triFalse) {
				return triFalse
			}
			if l == triTrue && r == triTrue {
				return triTrue
			}
			return triUnknown
		}
		if x.Op == "||" {
			l := evalProvesBuiltin(cp, x.X, paramSubst, st)
			r := evalProvesBuiltin(cp, x.Y, paramSubst, st)
			if l == triTrue || (l != triUnknown && r == triTrue) {
				return triTrue
			}
			if l == triFalse && r == triFalse {
				return triFalse
			}
			return triUnknown
		}
		l := evalProvesVal(cp, x.X, paramSubst, st)
		r := evalProvesVal(cp, x.Y, paramSubst, st)
		return checkRelAgainstFacts(x.Op, l, r, st.facts)
	default:
		v := evalProvesVal(cp, e, paramSubst, st)
		if v.kind == "bool" {
			if v.b {
				return triTrue
			}
			return triFalse
		}
		return checkRelAgainstFacts("==", v, symVal{kind: "bool", b: true}, st.facts)
	}
	return triUnknown
}

func checkRelAgainstFacts(op string, l, r symVal, facts []pathFact) tri {
	if l.kind == "unknown" || r.kind == "unknown" {
		return triUnknown
	}
	if tv := evalConstRel(op, l, r); tv != triUnknown {
		return tv
	}
	flt := isFloatRel(l, r)
	if l == r && l.kind == "sym" && !flt {
		switch op {
		case "==", "<=", ">=":
			return triTrue
		case "!=", "<", ">":
			return triFalse
		}
	}
	for _, f := range facts {
		if factImplies(f, op, l, r) {
			return triTrue
		}
		if neg := negateRelOpFor(op, flt); neg != "" && factImplies(f, neg, l, r) {
			return triFalse
		}
	}
	return triUnknown
}

func evalConstRel(op string, l, r symVal) tri {
	if l.kind == "bool" && r.kind == "bool" {
		eq := l.b == r.b
		if op == "==" {
			return boolToTri(eq)
		}
		if op == "!=" {
			return boolToTri(!eq)
		}
	}
	if l.kind == "str" && r.kind == "str" {
		eq := l.s == r.s
		if op == "==" {
			return boolToTri(eq)
		}
		if op == "!=" {
			return boolToTri(!eq)
		}
	}
	if l.kind == "int" && r.kind == "int" {
		switch op {
		case "==":
			return boolToTri(l.i == r.i)
		case "!=":
			return boolToTri(l.i != r.i)
		case "<":
			return boolToTri(l.i < r.i)
		case "<=":
			return boolToTri(l.i <= r.i)
		case ">":
			return boolToTri(l.i > r.i)
		case ">=":
			return boolToTri(l.i >= r.i)
		}
	}
	return triUnknown
}

func factImplies(f pathFact, op string, l, r symVal) bool {
	check := func(fop string, fl, fr symVal) bool {
		if fl == l && fr == r {
			return opImplies(fop, op)
		}
		// Integer constant monotonicity on matching symbolic LHS.
		if fl == l && fl.kind == "sym" && fr.kind == "int" && r.kind == "int" {
			switch fop {
			case "==":
				return evalConstRel(op, fr, r) == triTrue
			case "<":
				return (op == "<" && fr.i <= r.i) || (op == "<=" && (fr.i == -1<<63 || fr.i-1 <= r.i)) || (op == "!=" && fr.i <= r.i)
			case "<=":
				return (op == "<=" && fr.i <= r.i) || (op == "<" && fr.i < r.i) || (op == "!=" && fr.i < r.i)
			case ">":
				return (op == ">" && fr.i >= r.i) || (op == ">=" && (fr.i == 1<<63-1 || fr.i+1 >= r.i)) || (op == "!=" && fr.i >= r.i)
			case ">=":
				return (op == ">=" && fr.i >= r.i) || (op == ">" && fr.i > r.i) || (op == "!=" && fr.i > r.i)
			}
		}
		return false
	}
	return check(f.op, f.lhs, f.rhs) || check(flipRelOp(f.op), f.rhs, f.lhs)
}

func opImplies(have, want string) bool {
	if have == want {
		return true
	}
	switch have {
	case "==":
		return want == "<=" || want == ">="
	case "<":
		return want == "<=" || want == "!="
	case ">":
		return want == ">=" || want == "!="
	}
	return false
}

func negateRelOp(op string) string {
	switch op {
	case "==":
		return "!="
	case "!=":
		return "=="
	case "<":
		return ">="
	case "<=":
		return ">"
	case ">":
		return "<="
	case ">=":
		return "<"
	default:
		return ""
	}
}

func flipRelOp(op string) string {
	switch op {
	case "==":
		return "=="
	case "!=":
		return "!="
	case "<":
		return ">"
	case "<=":
		return ">="
	case ">":
		return "<"
	case ">=":
		return "<="
	default:
		return ""
	}
}

func boolToTri(b bool) tri {
	if b {
		return triTrue
	}
	return triFalse
}
