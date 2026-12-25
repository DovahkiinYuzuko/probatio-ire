package prove

import (
	"fmt"
	"probatio-ire/internal/checker"
	"strings"
)

type boundFact struct {
	factKey string // e.g. "Auth" or "UserAuthed(v1:a)"
	base    string // e.g. "Auth" or "UserAuthed"
	argsKey string // e.g. "" or "v1:a"
	display string // e.g. "Auth" or "UserAuthed(a)"
}

type producedFact struct {
	fact   boundFact
	slotID string // producer-specific slot ID from protocolModel
}

type pendingProducedFact struct {
	holderSym int
	pf        producedFact
}

func makeSlotFactKey(slotID, argsKey string) string {
	if argsKey == "" {
		return slotID
	}
	return slotID + "(" + argsKey + ")"
}

func makePendingKey(holderSym int, pf producedFact) string {
	return fmt.Sprintf("p%d:%s", holderSym, makeSlotFactKey(pf.slotID, pf.fact.argsKey))
}

func runIntraproceduralBFS(cp *checker.CheckedProgram, opts Options, rep *Report) {
	if opts.MaxSteps <= 0 {
		opts.MaxSteps = DefaultMaxSteps
	}
	if opts.MaxStates <= 0 {
		opts.MaxStates = DefaultMaxStates
	}
	pm := buildProtocolModel(cp)

	for _, name := range cp.FuncOrder {
		fi := cp.Funcs[name]
		if fi == nil || !fi.Decl.IsFlow || cp.Core == nil || cp.Core.Funcs[name] == nil {
			continue
		}
		g := buildFlowCFG(cp, fi, cp.Core.Funcs[name], pm)

		var factKeys []string
		var slotFactKeys []string
		var pendingKeys []string
		factToSlots := make(map[string][]string)
		factSeen := make(map[string]bool)
		pendingSeen := make(map[string]bool)
		slotIDToPendingKeys := make(map[string][]string)
		type pendingEntry struct {
			pendingKey  string
			factKey     string
			slotFactKey string
		}
		holderSymToPending := make(map[int][]pendingEntry)
		registerFact := func(bf boundFact) {
			if factSeen[bf.factKey] {
				return
			}
			factSeen[bf.factKey] = true
			factKeys = append(factKeys, bf.factKey)
			for _, sid := range pm.slotsForBase(bf.base, true) {
				sfk := makeSlotFactKey(sid, bf.argsKey)
				factToSlots[bf.factKey] = append(factToSlots[bf.factKey], sfk)
				slotFactKeys = append(slotFactKeys, sfk)
			}
		}
		for _, bf := range g.entryRequires {
			registerFact(bf)
		}
		for _, bf := range g.entryConsumes {
			registerFact(bf)
		}
		for i := range g.nodes {
			gn := &g.nodes[i]
			for _, bf := range gn.requires {
				registerFact(bf)
			}
			for _, bf := range gn.consumes {
				registerFact(bf)
			}
			for _, pf := range gn.produces {
				registerFact(pf.fact)
				sfk := makeSlotFactKey(pf.slotID, pf.fact.argsKey)
				slotFactKeys = append(slotFactKeys, sfk)
				factToSlots[pf.fact.factKey] = uniqueSorted(append(factToSlots[pf.fact.factKey], sfk))
			}
			for _, pp := range gn.pendingProduces {
				registerFact(pp.pf.fact)
				sfk := makeSlotFactKey(pp.pf.slotID, pp.pf.fact.argsKey)
				slotFactKeys = append(slotFactKeys, sfk)
				factToSlots[pp.pf.fact.factKey] = uniqueSorted(append(factToSlots[pp.pf.fact.factKey], sfk))
				pk := makePendingKey(pp.holderSym, pp.pf)
				if !pendingSeen[pk] {
					pendingSeen[pk] = true
					pendingKeys = append(pendingKeys, pk)
					slotIDToPendingKeys[pp.pf.slotID] = append(slotIDToPendingKeys[pp.pf.slotID], pk)
					holderSymToPending[pp.holderSym] = append(holderSymToPending[pp.holderSym], pendingEntry{
						pendingKey:  pk,
						factKey:     pp.pf.fact.factKey,
						slotFactKey: sfk,
					})
				}
			}
		}

		// Map each slot ID (e.g. Auth#1) to all slotFactKeys using that provenance slot,
		// and each base tag name to all live slotFactKeys and pendingKeys carrying that base.
		slotIDToKeys := make(map[string][]string)
		baseToSlotFactKeys := make(map[string][]string)
		baseToFactKeys := make(map[string][]string)
		baseToPendingKeys := make(map[string][]string)
		for _, fk := range factKeys {
			base := checker.TagBaseName(fk)
			baseToFactKeys[base] = append(baseToFactKeys[base], fk)
		}
		for _, sfk := range uniqueSorted(slotFactKeys) {
			sid := sfk
			if idx := strings.IndexByte(sfk, '('); idx >= 0 {
				sid = sfk[:idx]
			}
			slotIDToKeys[sid] = append(slotIDToKeys[sid], sfk)
			base := pm.slotFor(sid).base
			baseToSlotFactKeys[base] = append(baseToSlotFactKeys[base], sfk)
		}
		for sid, pks := range slotIDToPendingKeys {
			base := pm.slotFor(sid).base
			baseToPendingKeys[base] = append(baseToPendingKeys[base], pks...)
		}

		liveCodec := newTagCodec(slotFactKeys)
		factCodec := newTagCodec(factKeys)
		pendingCodec := newTagCodec(pendingKeys)
		initLive := make([]uint64, liveCodec.numWords)
		initBorrowed := make([]uint64, factCodec.numWords)
		initPending := make([]uint64, pendingCodec.numWords)
		for _, bf := range g.entryRequires {
			liveCodec.setTag(initLive, makeSlotFactKey(pm.entrySlotID(bf.base), bf.argsKey))
			factCodec.setTag(initBorrowed, bf.factKey)
		}
		for _, bf := range g.entryConsumes {
			liveCodec.setTag(initLive, makeSlotFactKey(pm.entrySlotID(bf.base), bf.argsKey))
			factCodec.clearTag(initBorrowed, bf.factKey)
		}

		isFactLive := func(words []uint64, factKey string) bool {
			for _, sfk := range factToSlots[factKey] {
				if liveCodec.hasTag(words, sfk) {
					return true
				}
			}
			return false
		}
		clearFactLive := func(words []uint64, factKey string) {
			for _, sfk := range factToSlots[factKey] {
				liveCodec.clearTag(words, sfk)
			}
		}

		type cfgState struct {
			pc       int
			live     string
			borrowed string
			consumed string
			pending  string
		}
		type qitem struct {
			st    cfgState
			depth int
		}
		zeroFactKey := factCodec.encodeWords(make([]uint64, factCodec.numWords))
		start := cfgState{
			pc:       0,
			live:     liveCodec.encodeWords(initLive),
			borrowed: factCodec.encodeWords(initBorrowed),
			consumed: zeroFactKey,
			pending:  pendingCodec.encodeWords(initPending),
		}
		visited := map[cfgState]bool{start: true}
		parent := make(map[cfgState]cfgState)
		q := []qitem{{st: start, depth: 0}}
		reported := make(map[string]bool)
		flowBounded := false
		liveWords := make([]uint64, liveCodec.numWords)
		borrowedWords := make([]uint64, factCodec.numWords)
		consumedWords := make([]uint64, factCodec.numWords)
		pendingWords := make([]uint64, pendingCodec.numWords)
		clearDescendants := func(parentBases []string, skip map[string]bool) {
			if len(pm.descendants) == 0 {
				return
			}
			for _, pb := range parentBases {
				for _, d := range pm.descendants[pb] {
					if skip[d] {
						continue
					}
					for _, sfk := range baseToSlotFactKeys[d] {
						liveCodec.clearTag(liveWords, sfk)
					}
					for _, fk := range baseToFactKeys[d] {
						factCodec.clearTag(borrowedWords, fk)
					}
					for _, pk := range baseToPendingKeys[d] {
						pendingCodec.clearTag(pendingWords, pk)
					}
				}
			}
		}

		reconstructCFGTrace := func(end cfgState) []string {
			var rev []string
			for s := end; ; {
				if lbl := g.nodes[s.pc].label; lbl != "" {
					rev = append(rev, lbl)
				}
				prev, ok := parent[s]
				if !ok {
					break
				}
				s = prev
			}
			for i, j := 0, len(rev)-1; i < j; i, j = i+1, j-1 {
				rev[i], rev[j] = rev[j], rev[i]
			}
			return rev
		}

		for head := 0; head < len(q); head++ {
			cur := q[head]
			n := g.nodes[cur.st.pc]
			liveWords = liveCodec.decodeWords(cur.st.live, liveWords)
			borrowedWords = factCodec.decodeWords(cur.st.borrowed, borrowedWords)
			consumedWords = factCodec.decodeWords(cur.st.consumed, consumedWords)
			pendingWords = pendingCodec.decodeWords(cur.st.pending, pendingWords)
			var stepTrace []string
			traceBuilt := false
			getTrace := func() []string {
				if !traceBuilt {
					stepTrace = reconstructCFGTrace(cur.st)
					traceBuilt = true
				}
				return stepTrace
			}
			for _, req := range n.requires {
				if !isFactLive(liveWords, req.factKey) {
					code := "GATE_BYPASS"
					msg := fmt.Sprintf("flow %q calls %s without proof tag %q", name, n.label, req.display)
					if factCodec.hasTag(consumedWords, req.factKey) {
						code = "DOUBLE_CONSUME"
						msg = fmt.Sprintf("flow %q requires %q at %s after it was already consumed", name, req.display, n.label)
					}
					key := fmt.Sprintf("%s:%d:%s", code, cur.st.pc, req.factKey)
					if !reported[key] {
						reported[key] = true
						rep.Findings = append(rep.Findings, Finding{
							Severity: "FAIL",
							Code:     code,
							Subject:  name,
							Message:  msg,
							Trace:    getTrace(),
						})
					}
				}
			}
			for _, cons := range n.consumes {
				if !isFactLive(liveWords, cons.factKey) {
					code := "GATE_BYPASS"
					msg := fmt.Sprintf("flow %q consumes absent proof tag %q at %s", name, cons.display, n.label)
					if factCodec.hasTag(consumedWords, cons.factKey) {
						code = "DOUBLE_CONSUME"
						msg = fmt.Sprintf("flow %q consumes proof tag %q more than once at %s", name, cons.display, n.label)
					}
					key := fmt.Sprintf("%s:%d:%s", code, cur.st.pc, cons.factKey)
					if !reported[key] {
						reported[key] = true
						rep.Findings = append(rep.Findings, Finding{
							Severity: "FAIL",
							Code:     code,
							Subject:  name,
							Message:  msg,
							Trace:    getTrace(),
						})
					}
				} else if factCodec.hasTag(borrowedWords, cons.factKey) {
					key := fmt.Sprintf("BORROW_CONSUME:%d:%s", cur.st.pc, cons.factKey)
					if !reported[key] {
						reported[key] = true
						rep.Findings = append(rep.Findings, Finding{
							Severity: "FAIL",
							Code:     "GATE_BYPASS",
							Subject:  name,
							Message:  fmt.Sprintf("flow %q consumes borrowed proof tag %q (declared via requires, not consumes) at %s", name, cons.display, n.label),
							Trace:    getTrace(),
						})
					}
				}
				clearFactLive(liveWords, cons.factKey)
				factCodec.clearTag(borrowedWords, cons.factKey)
				factCodec.setTag(consumedWords, cons.factKey)
				clearDescendants([]string{cons.base}, nil)
			}
			for _, invSlot := range n.invalidatesSlots {
				for _, sfk := range slotIDToKeys[invSlot] {
					liveCodec.clearTag(liveWords, sfk)
				}
				for _, pk := range slotIDToPendingKeys[invSlot] {
					pendingCodec.clearTag(pendingWords, pk)
				}
				clearDescendants([]string{pm.slotFor(invSlot).base}, nil)
			}
			if n.killVarSym > 0 {
				for _, fk := range g.varFactKeys[n.killVarSym] {
					clearFactLive(liveWords, fk)
					factCodec.clearTag(borrowedWords, fk)
					factCodec.clearTag(consumedWords, fk)
				}
				for _, pk := range g.pendingArgFactKeys[n.killVarSym] {
					pendingCodec.clearTag(pendingWords, pk)
				}
				for _, pe := range holderSymToPending[n.killVarSym] {
					pendingCodec.clearTag(pendingWords, pe.pendingKey)
				}
			}
			if n.clearPendingSym > 0 {
				for _, pe := range holderSymToPending[n.clearPendingSym] {
					pendingCodec.clearTag(pendingWords, pe.pendingKey)
				}
			}
			if n.transferPendingSym > 0 {
				var transferBases []string
				transferSkip := make(map[string]bool)
				for _, pe := range holderSymToPending[n.transferPendingSym] {
					if pendingCodec.hasTag(pendingWords, pe.pendingKey) {
						tb := checker.TagBaseName(pe.factKey)
						transferBases = append(transferBases, tb)
						transferSkip[tb] = true
					}
				}
				if len(transferBases) > 0 {
					clearDescendants(transferBases, transferSkip)
				}
				for _, pe := range holderSymToPending[n.transferPendingSym] {
					if pendingCodec.hasTag(pendingWords, pe.pendingKey) {
						clearFactLive(liveWords, pe.factKey)
						liveCodec.setTag(liveWords, pe.slotFactKey)
						factCodec.clearTag(borrowedWords, pe.factKey)
						factCodec.clearTag(consumedWords, pe.factKey)
						pendingCodec.clearTag(pendingWords, pe.pendingKey)
					}
				}
			}
			if len(n.produces) > 0 {
				prodBases := make([]string, 0, len(n.produces))
				prodSkip := make(map[string]bool, len(n.produces))
				for _, pf := range n.produces {
					prodBases = append(prodBases, pf.fact.base)
					prodSkip[pf.fact.base] = true
				}
				clearDescendants(prodBases, prodSkip)
				for _, pf := range n.produces {
					clearFactLive(liveWords, pf.fact.factKey)
					liveCodec.setTag(liveWords, makeSlotFactKey(pf.slotID, pf.fact.argsKey))
					factCodec.clearTag(borrowedWords, pf.fact.factKey)
					factCodec.clearTag(consumedWords, pf.fact.factKey)
				}
			}
			for _, pp := range n.pendingProduces {
				pendingCodec.setTag(pendingWords, makePendingKey(pp.holderSym, pp.pf))
			}
			if len(n.succs) == 0 {
				continue
			}
			if cur.depth+1 > opts.MaxSteps {
				flowBounded = true
				continue
			}
			lk := liveCodec.encodeWords(liveWords)
			bk := factCodec.encodeWords(borrowedWords)
			ck := factCodec.encodeWords(consumedWords)
			pk := pendingCodec.encodeWords(pendingWords)
			for _, succ := range n.succs {
				ns := cfgState{pc: succ, live: lk, borrowed: bk, consumed: ck, pending: pk}
				if visited[ns] {
					continue
				}
				if len(visited) >= opts.MaxStates {
					flowBounded = true
					continue
				}
				visited[ns] = true
				parent[ns] = cur.st
				q = append(q, qitem{st: ns, depth: cur.depth + 1})
			}
		}
		if flowBounded {
			rep.ModelCheck.Bounded = true
			rep.Findings = append(rep.Findings, Finding{
				Severity: "UNVERIFIED",
				Code:     "SEARCH_BOUNDED",
				Subject:  "flow:" + name,
				Message:  fmt.Sprintf("intraprocedural exploration of flow %q reached bound (max_steps=%d, max_states=%d)", name, opts.MaxSteps, opts.MaxStates),
			})
		}
	}
}
