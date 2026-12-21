package prove

import (
	"fmt"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"strings"
)

type cfgNode struct {
	label              string
	requires           []boundFact
	consumes           []boundFact
	invalidatesSlots   []string
	produces           []producedFact
	pendingProduces    []pendingProducedFact
	transferPendingSym int
	clearPendingSym    int
	killVarSym         int
	succs              []int
}

type flowCFG struct {
	nodes              []cfgNode
	entryRequires      []boundFact
	entryConsumes      []boundFact
	varFactKeys        map[int][]string
	pendingArgFactKeys map[int][]string
}

func (g *flowCFG) add(n cfgNode) int {
	id := len(g.nodes)
	g.nodes = append(g.nodes, n)
	return id
}

func (g *flowCFG) link(from, to int) {
	if from < 0 || to < 0 {
		return
	}
	for _, s := range g.nodes[from].succs {
		if s == to {
			return
		}
	}
	g.nodes[from].succs = append(g.nodes[from].succs, to)
}

func (g *flowCFG) recordVarDeps(factKey string, syms []int) {
	for _, sid := range syms {
		if sid <= 0 {
			continue
		}
		found := false
		for _, existing := range g.varFactKeys[sid] {
			if existing == factKey {
				found = true
				break
			}
		}
		if !found {
			g.varFactKeys[sid] = append(g.varFactKeys[sid], factKey)
		}
	}
}

func (g *flowCFG) recordPendingVarDeps(pendingKey string, syms []int) {
	for _, sid := range syms {
		if sid <= 0 {
			continue
		}
		found := false
		for _, existing := range g.pendingArgFactKeys[sid] {
			if existing == pendingKey {
				found = true
				break
			}
		}
		if !found {
			g.pendingArgFactKeys[sid] = append(g.pendingArgFactKeys[sid], pendingKey)
		}
	}
}

func invalidatedSlotsForWrite(pm *protocolModel, writeCap string) []string {
	var inv []string
	for _, sl := range pm.slots {
		if capListOverlaps(writeCap, sl.reads) {
			inv = append(inv, sl.id)
		}
	}
	for _, es := range pm.entrySlot {
		if _, exists := pm.slotByID[es.id]; !exists && capListOverlaps(writeCap, es.reads) {
			inv = append(inv, es.id)
		}
	}
	return uniqueSorted(inv)
}

func buildBoundFact(base string, argKeys, argDisps []string) boundFact {
	if len(argKeys) == 0 {
		return boundFact{factKey: base, base: base, display: base}
	}
	ak := strings.Join(argKeys, ",")
	disp := base + "(" + strings.Join(argDisps, ", ") + ")"
	return boundFact{factKey: base + "(" + ak + ")", base: base, argsKey: ak, display: disp}
}

type resolvedTagArg struct {
	key  string
	disp string
	deps []int
}

type tempPendingBundle struct {
	prods []producedFact
	deps  [][]int
}

func buildFlowCFG(cp *checker.CheckedProgram, fi *checker.FuncInfo, cf *checker.CoreFunc, pm *protocolModel) *flowCFG {
	type loopTarget struct {
		head int
		exit int
	}
	g := &flowCFG{
		varFactKeys:        make(map[int][]string),
		pendingArgFactKeys: make(map[int][]string),
	}
	entry := g.add(cfgNode{})
	assignedSyms := checker.CoreCollectMutatedSyms(cf.Body)
	aliases := make(map[int]string)
	aliasSyms := make(map[int][]int)
	pendingAlias := make(map[int]int)
	resolvePendingHolder := func(sid int) int {
		if orig, ok := pendingAlias[sid]; ok && orig > 0 {
			return orig
		}
		return sid
	}
	tempArgs := make(map[string]resolvedTagArg)
	tempPending := make(map[string]tempPendingBundle)
	exprSeq := 0

	paramSymByName := make(map[string]int, len(cf.Params))
	for _, p := range cf.Params {
		if p.SymID > 0 {
			paramSymByName[p.Name] = p.SymID
		}
	}
	bindEntryRef := func(ref string) boundFact {
		base := checker.TagBaseName(ref)
		argNames := checker.TagArgNames(ref)
		if len(argNames) == 0 {
			return boundFact{factKey: base, base: base, display: base}
		}
		keys := make([]string, len(argNames))
		disps := make([]string, len(argNames))
		var deps []int
		for i, an := range argNames {
			disps[i] = an
			if sid, ok := paramSymByName[an]; ok && sid > 0 {
				keys[i] = fmt.Sprintf("v%d:%s", sid, an)
				deps = append(deps, sid)
			} else {
				keys[i] = "id:" + an
			}
		}
		bf := buildBoundFact(base, keys, disps)
		g.recordVarDeps(bf.factKey, deps)
		return bf
	}
	for _, r := range cf.Requires {
		g.entryRequires = append(g.entryRequires, bindEntryRef(r))
	}
	for _, c := range cf.Consumes {
		g.entryConsumes = append(g.entryConsumes, bindEntryRef(c))
	}

	resolveCoreAtomArg := func(a checker.CoreAtom) resolvedTagArg {
		switch a.Kind {
		case checker.CoreAtomSym:
			if a.SymID > 0 {
				if ak, isAlias := aliases[a.SymID]; isAlias {
					return resolvedTagArg{key: ak, disp: a.Name, deps: aliasSyms[a.SymID]}
				}
				return resolvedTagArg{key: fmt.Sprintf("v%d:%s", a.SymID, a.Name), disp: a.Name, deps: []int{a.SymID}}
			}
			return resolvedTagArg{key: "id:" + a.Name, disp: a.Name}
		case checker.CoreAtomConst:
			if a.Const != nil {
				fmtLit := ast.FormatExpr(&ast.LitExpr{Lit: ast.Literal{Kind: a.Const.Kind, Str: a.Const.Str, Int: a.Const.Int, Float: a.Const.Float, Bool: a.Const.Bool}})
				return resolvedTagArg{key: "lit:" + fmtLit, disp: a.Name}
			}
			return resolvedTagArg{key: "id:" + a.Name, disp: a.Name}
		case checker.CoreAtomLit:
			fmtLit := types.FormatLiteral(a.Lit)
			return resolvedTagArg{key: "lit:" + fmtLit, disp: fmtLit}
		case checker.CoreAtomTemp:
			if r, ok := tempArgs[a.Name]; ok {
				return r
			}
		case checker.CoreAtomGlobal:
			return resolvedTagArg{key: "id:" + a.Name, disp: a.Name}
		}
		exprSeq++
		disp := a.String()
		if a.SourceExpr != nil {
			disp = ast.FormatExpr(a.SourceExpr)
		}
		return resolvedTagArg{key: fmt.Sprintf("expr#%d", exprSeq), disp: disp}
	}

	bindCoreCallRefWithDeps := func(callee *checker.FuncInfo, args []checker.CoreAtom, ref string) (boundFact, []int) {
		base := checker.TagBaseName(ref)
		argNames := checker.TagArgNames(ref)
		if len(argNames) == 0 {
			return boundFact{factKey: base, base: base, display: base}, nil
		}
		keys := make([]string, len(argNames))
		disps := make([]string, len(argNames))
		var deps []int
		for i, an := range argNames {
			paramIdx := -1
			for pi := range callee.Decl.Params {
				if callee.Decl.Params[pi].Name == an {
					paramIdx = pi
					break
				}
			}
			if paramIdx >= 0 && paramIdx < len(args) {
				ra := resolveCoreAtomArg(args[paramIdx])
				keys[i] = ra.key
				disps[i] = ra.disp
				deps = append(deps, ra.deps...)
			} else {
				keys[i] = "id:" + an
				disps[i] = an
			}
		}
		bf := buildBoundFact(base, keys, disps)
		g.recordVarDeps(bf.factKey, deps)
		return bf, deps
	}
	bindCoreCallRef := func(callee *checker.FuncInfo, args []checker.CoreAtom, ref string) boundFact {
		bf, _ := bindCoreCallRefWithDeps(callee, args, ref)
		return bf
	}

	var loopStack []loopTarget
	var walkStmts func([]checker.CoreStmt, int) []int
	toTails := func(id int) []int {
		if id < 0 {
			return nil
		}
		return []int{id}
	}
	join := func(ts []int) int {
		if len(ts) == 0 {
			return -1
		}
		if len(ts) == 1 {
			return ts[0]
		}
		m := g.add(cfgNode{})
		for _, t := range ts {
			g.link(t, m)
		}
		return m
	}

	walkStmts = func(stmts []checker.CoreStmt, cur int) []int {
		tails := []int{cur}
		for i := range stmts {
			c := join(tails)
			if c < 0 {
				return nil
			}
			st := &stmts[i]
			switch st.Op {
			case checker.CoreOpBlock:
				tails = walkStmts(st.Body, c)

			case checker.CoreOpField:
				if st.Dest != "" && len(st.Args) >= 1 {
					base := resolveCoreAtomArg(st.Args[0])
					if strings.HasPrefix(base.key, "v") || strings.HasPrefix(base.key, "field:") {
						tempArgs[st.Dest] = resolvedTagArg{
							key:  base.key + "." + st.Text,
							disp: base.disp + "." + st.Text,
							deps: base.deps,
						}
					} else {
						tempArgs[st.Dest] = resolvedTagArg{
							key:  "field:" + base.disp + "." + st.Text,
							disp: base.disp + "." + st.Text,
						}
					}
				}
				tails = toTails(c)

			case checker.CoreOpCall:
				if st.CallKind != checker.CoreCallFlow && !st.IsFlowCall {
					tails = toTails(c)
					continue
				}
				callee := cp.Funcs[st.Text]
				if callee == nil || callee.Decl == nil || !callee.Decl.IsFlow {
					tails = toTails(c)
					continue
				}
				var reqs, cons []boundFact
				var inv []string
				var prods []producedFact
				for _, r := range callee.Requires {
					reqs = append(reqs, bindCoreCallRef(callee, st.Args, r))
				}
				for _, cs := range callee.Consumes {
					cons = append(cons, bindCoreCallRef(callee, st.Args, cs))
				}
				for _, w := range callee.Writes {
					inv = append(inv, invalidatedSlotsForWrite(pm, w)...)
				}
				if callee.Return.Kind != types.KResult {
					for _, p := range callee.Produces {
						bf := bindCoreCallRef(callee, st.Args, p)
						prods = append(prods, producedFact{
							fact:   bf,
							slotID: pm.slotIDForProducer(callee.Decl.Name, bf.base),
						})
					}
				} else if len(callee.Produces) > 0 && st.Dest != "" {
					bProds := make([]producedFact, 0, len(callee.Produces))
					bDeps := make([][]int, 0, len(callee.Produces))
					for _, p := range callee.Produces {
						bf, deps := bindCoreCallRefWithDeps(callee, st.Args, p)
						bProds = append(bProds, producedFact{
							fact:   bf,
							slotID: pm.slotIDForProducer(callee.Decl.Name, bf.base),
						})
						bDeps = append(bDeps, deps)
					}
					tempPending[st.Dest] = tempPendingBundle{prods: bProds, deps: bDeps}
				}
				n := g.add(cfgNode{
					label:            fmt.Sprintf("%s() (%s:%d)", callee.Decl.Name, filepath.Base(st.Pos.File), st.Pos.Line),
					requires:         reqs,
					consumes:         cons,
					invalidatesSlots: uniqueSorted(inv),
					produces:         prods,
				})
				g.link(c, n)
				tails = toTails(n)

			case checker.CoreOpTry:
				if len(st.Args) == 1 {
					arg := st.Args[0]
					if arg.Kind == checker.CoreAtomTemp {
						if bundle, ok := tempPending[arg.Name]; ok && len(bundle.prods) > 0 {
							delete(tempPending, arg.Name)
							pn := g.add(cfgNode{
								label:    fmt.Sprintf("try (%s:%d)", filepath.Base(st.Pos.File), st.Pos.Line),
								produces: bundle.prods,
							})
							g.link(c, pn)
							tails = toTails(pn)
							continue
						}
					} else if arg.Kind == checker.CoreAtomSym && arg.SymID > 0 {
						holder := resolvePendingHolder(arg.SymID)
						tn := g.add(cfgNode{
							label:              fmt.Sprintf("%s? (%s:%d)", arg.Name, filepath.Base(st.Pos.File), st.Pos.Line),
							transferPendingSym: holder,
						})
						g.link(c, tn)
						tails = toTails(tn)
						continue
					}
				}
				tails = toTails(c)

			case checker.CoreOpShortCircuit:
				if len(st.RHSPrep) > 0 {
					rhsTails := walkStmts(st.RHSPrep, c)
					m := g.add(cfgNode{})
					g.link(c, m)
					for _, rt := range rhsTails {
						g.link(rt, m)
					}
					tails = toTails(m)
				} else {
					tails = toTails(c)
				}

			case checker.CoreOpBind:
				if st.DestSym > 0 && len(st.Args) == 1 {
					val := st.Args[0]
					if !st.Mutable && val.Kind == checker.CoreAtomSym && val.SymID > 0 && !assignedSyms[val.SymID] {
						ra := resolveCoreAtomArg(val)
						aliases[st.DestSym] = ra.key
						aliasSyms[st.DestSym] = ra.deps
						pendingAlias[st.DestSym] = resolvePendingHolder(val.SymID)
					}
					var pend []pendingProducedFact
					if val.Kind == checker.CoreAtomTemp {
						if bundle, ok := tempPending[val.Name]; ok {
							delete(tempPending, val.Name)
							for pi, pf := range bundle.prods {
								pp := pendingProducedFact{holderSym: st.DestSym, pf: pf}
								pend = append(pend, pp)
								g.recordPendingVarDeps(makePendingKey(st.DestSym, pf), bundle.deps[pi])
							}
						}
					}
					n := g.add(cfgNode{
						label:           fmt.Sprintf("let %s = ... (%s:%d)", st.Dest, filepath.Base(st.Pos.File), st.Pos.Line),
						killVarSym:      st.DestSym,
						pendingProduces: pend,
					})
					g.link(c, n)
					c = n
				}
				tails = toTails(c)

			case checker.CoreOpAssign:
				if st.DestSym > 0 && len(st.Args) == 1 {
					val := st.Args[0]
					var pend []pendingProducedFact
					if val.Kind == checker.CoreAtomTemp {
						if bundle, ok := tempPending[val.Name]; ok {
							delete(tempPending, val.Name)
							for pi, pf := range bundle.prods {
								pp := pendingProducedFact{holderSym: st.DestSym, pf: pf}
								pend = append(pend, pp)
								g.recordPendingVarDeps(makePendingKey(st.DestSym, pf), bundle.deps[pi])
							}
						}
					}
					n := g.add(cfgNode{
						label:           fmt.Sprintf("%s = ... (%s:%d)", st.Dest, filepath.Base(st.Pos.File), st.Pos.Line),
						killVarSym:      st.DestSym,
						clearPendingSym: st.DestSym,
						pendingProduces: pend,
					})
					g.link(c, n)
					c = n
				}
				tails = toTails(c)

			case checker.CoreOpReturn:
				return nil

			case checker.CoreOpEmit:
				wcap := st.Schema
				if st.EmitKind == ast.EmitSet {
					wcap = st.Schema + "." + st.Key
				}
				n := g.add(cfgNode{
					label:            fmt.Sprintf("emit %s (%s:%d)", wcap, filepath.Base(st.Pos.File), st.Pos.Line),
					invalidatesSlots: invalidatedSlotsForWrite(pm, wcap),
				})
				g.link(c, n)
				tails = toTails(n)

			case checker.CoreOpIf:
				var out []int
				condCur := c
				for _, br := range st.Branches {
					if condCur < 0 {
						break
					}
					condCur = join(walkStmts(br.Prep, condCur))
					if condCur >= 0 {
						out = append(out, walkStmts(br.Body, condCur)...)
					}
				}
				if condCur >= 0 {
					if len(st.Else) > 0 {
						out = append(out, walkStmts(st.Else, condCur)...)
					} else {
						out = append(out, condCur)
					}
				}
				tails = out

			case checker.CoreOpWhile:
				head := g.add(cfgNode{label: fmt.Sprintf("while (%s:%d)", filepath.Base(st.Pos.File), st.Pos.Line)})
				exit := g.add(cfgNode{})
				g.link(c, head)
				cc := join(walkStmts(st.LoopPrep, head))
				if cc >= 0 {
					g.link(cc, exit)
					loopStack = append(loopStack, loopTarget{head: head, exit: exit})
					bTails := walkStmts(st.Body, cc)
					loopStack = loopStack[:len(loopStack)-1]
					for _, bt := range bTails {
						g.link(bt, head)
					}
				}
				tails = toTails(exit)

			case checker.CoreOpForIn:
				headNode := cfgNode{label: fmt.Sprintf("for (%s:%d)", filepath.Base(st.Pos.File), st.Pos.Line)}
				if st.IterSym > 0 {
					headNode.killVarSym = st.IterSym
				}
				head := g.add(headNode)
				exit := g.add(cfgNode{})
				g.link(c, head)
				g.link(head, exit)
				loopStack = append(loopStack, loopTarget{head: head, exit: exit})
				bTails := walkStmts(st.Body, head)
				loopStack = loopStack[:len(loopStack)-1]
				for _, bt := range bTails {
					g.link(bt, head)
				}
				tails = toTails(exit)

			case checker.CoreOpBranch:
				if len(loopStack) > 0 {
					top := loopStack[len(loopStack)-1]
					if st.Text == "break" {
						g.link(c, top.exit)
					} else {
						g.link(c, top.head)
					}
				}
				return nil

			case checker.CoreOpMatch:
				if len(st.Arms) == 0 || len(st.Args) == 0 {
					tails = toTails(c)
					continue
				}
				subj := st.Args[0]
				var directProds []producedFact
				var subjHolder int
				if subj.Kind == checker.CoreAtomTemp {
					if bundle, ok := tempPending[subj.Name]; ok {
						directProds = bundle.prods
						delete(tempPending, subj.Name)
					}
				} else if subj.Kind == checker.CoreAtomSym && subj.SymID > 0 {
					subjHolder = resolvePendingHolder(subj.SymID)
				}
				var armTails []int
				seenTail := make(map[int]bool)
				addTail := func(id int) {
					if id >= 0 && !seenTail[id] {
						seenTail[id] = true
						armTails = append(armTails, id)
					}
				}
				for ai := range st.Arms {
					arm := &st.Arms[ai]
					armCur := c
					if arm.BindSym > 0 {
						kn := g.add(cfgNode{
							label:      fmt.Sprintf("match %s (%s:%d)", arm.BindName, filepath.Base(arm.Pos.File), arm.Pos.Line),
							killVarSym: arm.BindSym,
						})
						g.link(armCur, kn)
						armCur = kn
					}
					if arm.Pattern.Kind == ast.PatOk {
						if len(directProds) > 0 {
							pn := g.add(cfgNode{
								label:    fmt.Sprintf("Ok(...) (%s:%d)", filepath.Base(arm.Pos.File), arm.Pos.Line),
								produces: directProds,
							})
							g.link(armCur, pn)
							armCur = pn
						} else if subjHolder > 0 {
							tn := g.add(cfgNode{
								label:              fmt.Sprintf("Ok(...) (%s:%d)", filepath.Base(arm.Pos.File), arm.Pos.Line),
								transferPendingSym: subjHolder,
							})
							g.link(armCur, tn)
							armCur = tn
						}
					}
					for _, t := range walkStmts(arm.Body, armCur) {
						addTail(t)
					}
				}
				if len(armTails) == 0 {
					return nil
				}
				tails = toTails(join(armTails))

			default:
				tails = toTails(c)
			}
		}
		return tails
	}

	_ = walkStmts(cf.Body, entry)
	return g
}
