package prove

import (
	"fmt"
	"math/bits"
	"probatio-ire/internal/checker"
	"strings"
)

type bfsParent struct {
	prev string
	step string
}

func formatDeadlockHint(baseSig string) string {
	if baseSig == "" {
		return "if {} is an intentional terminal state, declare `terminal;` at top level; otherwise add a flow transition out of this state"
	}
	declTags := strings.ReplaceAll(baseSig, ",", ", ")
	hint := fmt.Sprintf("if {%s} is an intentional terminal state, declare `terminal %s` at top level; otherwise add a flow transition out of this state", baseSig, declTags)
	if strings.Contains(baseSig, ",") {
		hint += "; if one tag depends on another, declare `scoped under <Parent>` on the dependent tag so it expires with its parent"
	}
	return hint
}

func runGlobalTagBFS(cp *checker.CheckedProgram, opts Options, rep *Report) {
	runGlobalTagBFSFrom(cp, opts, nil, rep)
}

func runGlobalTagBFSFrom(cp *checker.CheckedProgram, opts Options, initTags []string, rep *Report) {
	if opts.MaxSteps <= 0 {
		opts.MaxSteps = DefaultMaxSteps
	}
	if opts.MaxStates <= 0 {
		opts.MaxStates = DefaultMaxStates
	}
	pm := buildProtocolModel(cp)
	tags := pm.tags
	tagBaseSet := pm.tagBaseSet
	flows := pm.flows
	rep.ModelCheck.BoundTagsAbstracted = pm.boundAbstracted

	includeEntry := len(initTags) > 0
	slotNames := make([]string, 0, len(pm.slots))
	for _, sl := range pm.slots {
		slotNames = append(slotNames, sl.id)
	}
	if includeEntry {
		for _, raw := range initTags {
			b := checker.TagBaseName(strings.TrimSpace(raw))
			if b != "" {
				slotNames = append(slotNames, pm.entrySlotID(b))
			}
		}
	}
	codec := newTagCodec(slotNames)

	baseGroupMasks := make(map[string][]uint64, len(tagBaseSet))
	groupMaskFor := func(base string) []uint64 {
		if m, ok := baseGroupMasks[base]; ok {
			return m
		}
		m := make([]uint64, codec.numWords)
		for _, sid := range pm.slotsForBase(base, includeEntry) {
			codec.setTag(m, sid)
		}
		baseGroupMasks[base] = m
		return m
	}
	formatBaseWords := func(words []uint64) string {
		if codec.numWords == 0 {
			return ""
		}
		var bases []string
		for wi, w := range words {
			for w != 0 {
				bit := bits.TrailingZeros64(w)
				idx := wi*64 + bit
				if idx < len(codec.names) {
					bases = append(bases, pm.slotFor(codec.names[idx]).base)
				}
				w &= w - 1
			}
		}
		return strings.Join(uniqueSorted(bases), ",")
	}
	formatBaseKey := func(key string) string {
		return formatBaseWords(codec.decodeWords(key, nil))
	}

	var forbidTuples [][]string
	var forbidGroups [][][]uint64
	for _, rawTuple := range opts.Forbid {
		var norm []string
		valid := true
		for _, rawTag := range rawTuple {
			t := strings.TrimSpace(rawTag)
			if t == "" {
				continue
			}
			b := checker.TagBaseName(t)
			if !tagBaseSet[b] {
				rep.Findings = append(rep.Findings, Finding{
					Severity: "FAIL",
					Code:     "UNKNOWN_FORBID_TAG",
					Subject:  t,
					Message:  fmt.Sprintf("forbidden invariant references undeclared proof tag %q", t),
				})
				valid = false
			}
			norm = append(norm, b)
		}
		if valid && len(norm) > 0 {
			sorted := uniqueSorted(norm)
			groups := make([][]uint64, len(sorted))
			for i, bt := range sorted {
				groups[i] = groupMaskFor(bt)
			}
			forbidTuples = append(forbidTuples, sorted)
			forbidGroups = append(forbidGroups, groups)
		}
	}
	forbidReported := make([]bool, len(forbidTuples))

	terminalBaseKeys := make(map[string]bool, len(cp.Terminals))
	for _, termTags := range cp.Terminals {
		valid := true
		var norm []string
		for _, raw := range termTags {
			b := checker.TagBaseName(raw)
			if !tagBaseSet[b] {
				valid = false
				break
			}
			norm = append(norm, b)
		}
		if valid {
			terminalBaseKeys[strings.Join(uniqueSorted(norm), ",")] = true
		}
	}

	type compiledFlow struct {
		name          string
		needGroups    [][]uint64
		needUnionMask []uint64
		clearMask     []uint64
		addMask       []uint64
	}
	cflows := make([]compiledFlow, len(flows))
	for i, fi := range flows {
		cf := compiledFlow{
			name:          fi.Decl.Name,
			needUnionMask: make([]uint64, codec.numWords),
			clearMask:     make([]uint64, codec.numWords),
			addMask:       make([]uint64, codec.numWords),
		}
		var needBases []string
		for _, r := range fi.Requires {
			needBases = append(needBases, checker.TagBaseName(r))
		}
		clearBaseMask := func(mask []uint64, base string) {
			for _, sid := range pm.slotsForBase(base, includeEntry) {
				codec.setTag(mask, sid)
			}
		}
		for _, c := range fi.Consumes {
			b := checker.TagBaseName(c)
			needBases = append(needBases, b)
			clearBaseMask(cf.clearMask, b)
			for _, d := range pm.descendants[b] {
				clearBaseMask(cf.clearMask, d)
			}
		}
		for _, nb := range uniqueSorted(needBases) {
			gm := groupMaskFor(nb)
			cf.needGroups = append(cf.needGroups, gm)
			for w := 0; w < codec.numWords; w++ {
				cf.needUnionMask[w] |= gm[w]
			}
		}
		for _, w := range fi.Writes {
			for _, sid := range codec.names {
				sl := pm.slotFor(sid)
				if capListOverlaps(w, sl.reads) {
					codec.setTag(cf.clearMask, sid)
					for _, d := range pm.descendants[sl.base] {
						clearBaseMask(cf.clearMask, d)
					}
				}
			}
		}
		for _, p := range fi.Produces {
			b := checker.TagBaseName(p)
			clearBaseMask(cf.clearMask, b)
			for _, d := range pm.descendants[b] {
				clearBaseMask(cf.clearMask, d)
			}
			codec.setTag(cf.addMask, pm.slotIDForProducer(fi.Decl.Name, b))
		}
		cflows[i] = cf
	}

	satisfiesAllGroups := func(words []uint64, groups [][]uint64) bool {
		for _, g := range groups {
			if !maskIntersects(words, g) {
				return false
			}
		}
		return true
	}

	type node struct {
		state string
		depth int
	}
	initWords := make([]uint64, codec.numWords)
	for _, raw := range initTags {
		b := checker.TagBaseName(strings.TrimSpace(raw))
		if b != "" {
			codec.setTag(initWords, pm.entrySlotID(b))
		}
	}
	initKey := codec.encodeWords(initWords)
	stateOrder := []string{initKey}
	visited := map[string]bool{initKey: true}
	parent := make(map[string]bfsParent)
	queue := []node{{state: initKey, depth: 0}}
	seenMask := make([]uint64, codec.numWords)
	seenFlow := make([]bool, len(flows))
	enabledCounts := make(map[string]int)
	hasGatedEnabled := make(map[string]bool)
	hasClearingChange := make(map[string]bool)
	entryNext := make(map[string][]string)
	entryNextSeen := make(map[string]map[string]bool)
	entryTruncated := make(map[string]bool)
	enabledGatedFlows := make(map[string][]int)

	curWords := make([]uint64, codec.numWords)
	nextWords := make([]uint64, codec.numWords)
	keyBuf := make([]byte, codec.numWords*8)

	reconstructTrace := func(goalKey string) []string {
		if goalKey == initKey {
			return nil
		}
		var rev []string
		for k := goalKey; ; {
			p, ok := parent[k]
			if !ok {
				break
			}
			rev = append(rev, fmt.Sprintf("%s() -> {%s}", p.step, formatBaseKey(k)))
			if p.prev == initKey {
				break
			}
			k = p.prev
		}
		for i, j := 0, len(rev)-1; i < j; i, j = i+1, j-1 {
			rev[i], rev[j] = rev[j], rev[i]
		}
		return rev
	}

	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		if cur.depth > rep.ModelCheck.MaxDepthReached {
			rep.ModelCheck.MaxDepthReached = cur.depth
		}
		curWords = codec.decodeWords(cur.state, curWords)
		for w := 0; w < codec.numWords; w++ {
			seenMask[w] |= curWords[w]
		}
		for i, tuple := range forbidTuples {
			if forbidReported[i] || !satisfiesAllGroups(curWords, forbidGroups[i]) {
				continue
			}
			forbidReported[i] = true
			rep.Findings = append(rep.Findings, Finding{
				Severity: "FAIL",
				Code:     "FORBIDDEN_STATE",
				Subject:  strings.Join(tuple, ","),
				Message:  fmt.Sprintf("reachable protocol state {%s} violates forbidden tag combination (%s)", formatBaseWords(curWords), strings.Join(tuple, ", ")),
				Trace:    reconstructTrace(cur.state),
			})
		}
		enabledCount := 0
		for i := range cflows {
			cf := &cflows[i]
			if !satisfiesAllGroups(curWords, cf.needGroups) {
				continue
			}
			enabledCount++
			seenFlow[i] = true
			isGated := len(cf.needGroups) > 0
			if isGated {
				hasGatedEnabled[cur.state] = true
				enabledGatedFlows[cur.state] = append(enabledGatedFlows[cur.state], i)
			}
			for w := 0; w < codec.numWords; w++ {
				nextWords[w] = (curWords[w] &^ cf.clearMask[w]) | cf.addMask[w]
			}
			codec.encodeWordsInto(nextWords, keyBuf)
			nk := string(keyBuf)
			if nk != cur.state && maskIntersects(curWords, cf.clearMask) {
				hasClearingChange[cur.state] = true
			}
			if !isGated && nk != cur.state {
				if entryNextSeen[cur.state] == nil {
					entryNextSeen[cur.state] = make(map[string]bool)
				}
				if !entryNextSeen[cur.state][nk] {
					entryNextSeen[cur.state][nk] = true
					entryNext[cur.state] = append(entryNext[cur.state], nk)
				}
			}
			if visited[nk] {
				continue
			}
			if cur.depth+1 > opts.MaxSteps || len(visited) >= opts.MaxStates {
				rep.ModelCheck.Bounded = true
				if !isGated {
					entryTruncated[cur.state] = true
				}
				continue
			}
			visited[nk] = true
			stateOrder = append(stateOrder, nk)
			parent[nk] = bfsParent{prev: cur.state, step: cf.name}
			queue = append(queue, node{state: nk, depth: cur.depth + 1})
		}
		enabledCounts[cur.state] = enabledCount
	}

	if len(cflows) > 0 {
		isZeroWords := func(ws []uint64) bool {
			for _, w := range ws {
				if w != 0 {
					return false
				}
			}
			return true
		}

		// Precompute exact R^+(u) reachability over the entryNext graph in O((V + E) * W)
		// via iterative Tarjan SCC + single-pass reverse-topological bitmask OR DP.
		nStates := len(stateOrder)
		wordWidth := codec.numWords
		stateID := make(map[string]int, nStates)
		for i, sk := range stateOrder {
			stateID[sk] = i
		}
		adj := make([][]int, nStates)
		localTrunc := make([]bool, nStates)
		localNeed := make([]uint64, nStates*wordWidth)
		for u, sk := range stateOrder {
			localTrunc[u] = entryTruncated[sk]
			if flowsAt := enabledGatedFlows[sk]; len(flowsAt) > 0 && wordWidth > 0 {
				base := u * wordWidth
				for _, fiIdx := range flowsAt {
					nm := cflows[fiIdx].needUnionMask
					for w := 0; w < wordWidth; w++ {
						localNeed[base+w] |= nm[w]
					}
				}
			}
			if nxts := entryNext[sk]; len(nxts) > 0 {
				edges := make([]int, 0, len(nxts))
				for _, nk := range nxts {
					if vid, ok := stateID[nk]; ok {
						edges = append(edges, vid)
					}
				}
				adj[u] = edges
			}
		}
		compID, compTrunc, compNeed := computeEntryReachabilitySCC(nStates, wordWidth, adj, localTrunc, localNeed)

		wordsBuf := make([]uint64, wordWidth)
		isStuckState := func(u int, sk string, words []uint64) bool {
			if sk == initKey && isZeroWords(words) {
				return enabledCounts[sk] == 0
			}
			if hasGatedEnabled[sk] || hasClearingChange[sk] || entryTruncated[sk] {
				return false
			}
			c := compID[u]
			if compTrunc[c] {
				return false
			}
			if wordWidth > 0 {
				needSlice := compNeed[c*wordWidth : (c+1)*wordWidth]
				if maskIntersects(words, needSlice) {
					return false
				}
			}
			return true
		}
		for u, sk := range stateOrder {
			words := codec.decodeWords(sk, wordsBuf)
			if !isStuckState(u, sk, words) {
				continue
			}
			baseSig := formatBaseWords(words)
			if terminalBaseKeys[baseSig] {
				rep.TerminalStates++
			} else {
				rep.ModelCheck.DeadlockStateCount++
				if rep.ModelCheck.DeadlockStateCount == 1 {
					rep.Findings = append(rep.Findings, Finding{
						Severity: "FAIL",
						Code:     "DEADLOCK_STATE",
						Subject:  "{" + baseSig + "}",
						Message:  "reached state with no enabled flow transitions",
						Hint:     formatDeadlockHint(baseSig),
						Trace:    reconstructTrace(sk),
					})
				}
			}
		}
	}

	rep.ModelCheck.StatesExplored = len(visited)
	unreachSev := "FAIL"
	unreachSuffix := ""
	if rep.ModelCheck.Bounded {
		unreachSev = "UNVERIFIED"
		unreachSuffix = " within configured search bound"
		rep.Findings = append(rep.Findings, Finding{
			Severity: "UNVERIFIED",
			Code:     "SEARCH_BOUNDED",
			Subject:  "global_tag_bfs",
			Message:  fmt.Sprintf("state exploration reached bound (max_steps=%d, max_states=%d)", opts.MaxSteps, opts.MaxStates),
		})
	}
	for _, t := range tags {
		if maskIntersects(seenMask, groupMaskFor(checker.TagBaseName(t))) {
			rep.ModelCheck.ReachableTags = append(rep.ModelCheck.ReachableTags, t)
		} else {
			rep.ModelCheck.UnreachableTags = append(rep.ModelCheck.UnreachableTags, t)
			rep.Findings = append(rep.Findings, Finding{
				Severity: unreachSev,
				Code:     "UNREACHABLE_TAG",
				Subject:  t,
				Message:  fmt.Sprintf("proof tag %q is never produced in any reachable protocol state from {}%s", t, unreachSuffix),
			})
		}
	}
	for i, fi := range flows {
		name := fi.Decl.Name
		if seenFlow[i] {
			rep.ModelCheck.ReachableFlows = append(rep.ModelCheck.ReachableFlows, name)
		} else {
			rep.ModelCheck.UnreachableFlows = append(rep.ModelCheck.UnreachableFlows, name)
			need := append(append([]string(nil), fi.Requires...), fi.Consumes...)
			rep.Findings = append(rep.Findings, Finding{
				Severity: unreachSev,
				Code:     "UNREACHABLE_FLOW",
				Subject:  name,
				Message:  fmt.Sprintf("flow %q can never be enabled from {} (needs: %s)%s", name, strings.Join(need, ", "), unreachSuffix),
			})
		}
	}
}

// computeEntryReachabilitySCC runs iterative Tarjan's SCC algorithm on adj and
// propagates localTrunc and localNeed bitmasks in reverse-topological order.
// Because Tarjan emits components in reverse topological order (u -> v implies
// compID[u] >= compID[v]), a single forward pass over component IDs suffices.
func computeEntryReachabilitySCC(n, wordWidth int, adj [][]int, localTrunc []bool, localNeed []uint64) (compID []int, compTrunc []bool, compNeed []uint64) {
	disc := make([]int, n)
	low := make([]int, n)
	onStack := make([]bool, n)
	compID = make([]int, n)
	for i := range compID {
		compID[i] = -1
	}
	var tarjanStack []int
	var comps [][]int
	timer := 0

	type frame struct {
		u       int
		edgeIdx int
	}
	callStack := make([]frame, 0, 64)

	for start := 0; start < n; start++ {
		if disc[start] != 0 {
			continue
		}
		timer++
		disc[start] = timer
		low[start] = timer
		tarjanStack = append(tarjanStack, start)
		onStack[start] = true
		callStack = append(callStack, frame{u: start, edgeIdx: 0})

		for len(callStack) > 0 {
			top := &callStack[len(callStack)-1]
			u := top.u
			edges := adj[u]
			if top.edgeIdx < len(edges) {
				v := edges[top.edgeIdx]
				top.edgeIdx++
				if disc[v] == 0 {
					timer++
					disc[v] = timer
					low[v] = timer
					tarjanStack = append(tarjanStack, v)
					onStack[v] = true
					callStack = append(callStack, frame{u: v, edgeIdx: 0})
				} else if onStack[v] && disc[v] < low[u] {
					low[u] = disc[v]
				}
				continue
			}
			callStack = callStack[:len(callStack)-1]
			if len(callStack) > 0 {
				parent := callStack[len(callStack)-1].u
				if low[u] < low[parent] {
					low[parent] = low[u]
				}
			}
			if low[u] == disc[u] {
				cid := len(comps)
				var nodes []int
				for {
					w := tarjanStack[len(tarjanStack)-1]
					tarjanStack = tarjanStack[:len(tarjanStack)-1]
					onStack[w] = false
					compID[w] = cid
					nodes = append(nodes, w)
					if w == u {
						break
					}
				}
				comps = append(comps, nodes)
			}
		}
	}

	numComps := len(comps)
	compTrunc = make([]bool, numComps)
	compNeed = make([]uint64, numComps*wordWidth)
	for cid, nodes := range comps {
		cBase := cid * wordWidth
		for _, u := range nodes {
			if localTrunc[u] {
				compTrunc[cid] = true
			}
			if wordWidth > 0 {
				uBase := u * wordWidth
				for w := 0; w < wordWidth; w++ {
					compNeed[cBase+w] |= localNeed[uBase+w]
				}
			}
			for _, v := range adj[u] {
				vc := compID[v]
				if vc == cid {
					continue
				}
				if compTrunc[vc] {
					compTrunc[cid] = true
				}
				if wordWidth > 0 {
					vBase := vc * wordWidth
					for w := 0; w < wordWidth; w++ {
						compNeed[cBase+w] |= compNeed[vBase+w]
					}
				}
			}
		}
	}
	return compID, compTrunc, compNeed
}
