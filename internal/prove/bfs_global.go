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
		name       string
		needGroups [][]uint64
		clearMask  []uint64
		addMask    []uint64
	}
	cflows := make([]compiledFlow, len(flows))
	for i, fi := range flows {
		cf := compiledFlow{
			name:      fi.Decl.Name,
			clearMask: make([]uint64, codec.numWords),
			addMask:   make([]uint64, codec.numWords),
		}
		var needBases []string
		for _, r := range fi.Requires {
			needBases = append(needBases, checker.TagBaseName(r))
		}
		for _, c := range fi.Consumes {
			b := checker.TagBaseName(c)
			needBases = append(needBases, b)
			for _, sid := range pm.slotsForBase(b, includeEntry) {
				codec.setTag(cf.clearMask, sid)
			}
		}
		for _, nb := range uniqueSorted(needBases) {
			cf.needGroups = append(cf.needGroups, groupMaskFor(nb))
		}
		for _, w := range fi.Writes {
			for _, sid := range codec.names {
				if capListOverlaps(w, pm.slotFor(sid).reads) {
					codec.setTag(cf.clearMask, sid)
				}
			}
		}
		for _, p := range fi.Produces {
			b := checker.TagBaseName(p)
			for _, sid := range pm.slotsForBase(b, includeEntry) {
				codec.setTag(cf.clearMask, sid)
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
		isStuckState := func(sk string, words []uint64) bool {
			if sk == initKey && isZeroWords(words) {
				return enabledCounts[sk] == 0
			}
			if hasGatedEnabled[sk] || hasClearingChange[sk] || entryTruncated[sk] {
				return false
			}
			miniVis := map[string]bool{sk: true}
			miniQ := []string{sk}
			for mhead := 0; mhead < len(miniQ); mhead++ {
				u := miniQ[mhead]
				for _, nxt := range entryNext[u] {
					if entryTruncated[nxt] {
						return false
					}
					for _, fiIdx := range enabledGatedFlows[nxt] {
						for _, ng := range cflows[fiIdx].needGroups {
							if maskIntersects(words, ng) {
								return false
							}
						}
					}
					if !miniVis[nxt] {
						miniVis[nxt] = true
						miniQ = append(miniQ, nxt)
					}
				}
			}
			return true
		}
		for _, sk := range stateOrder {
			words := codec.decodeWords(sk, nil)
			if !isStuckState(sk, words) {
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
