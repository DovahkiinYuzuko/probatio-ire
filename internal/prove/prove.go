// Package prove implements Quint-style finite-state BFS model checking over
// Probatio Ire flow proof-tag transition graphs, plus shortest counterexample
// trace extraction for intraprocedural gate-bypass and double-consume errors,
// interval arithmetic summary rollups, and optional external SMT solver checks.
package prove

import (
	"context"
	"encoding/binary"
	"fmt"
	"math/bits"
	"path/filepath"
	"sort"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/types"
)

const (
	DefaultMaxSteps  = 64
	DefaultMaxStates = 10000
)

// Options configures `probatio-ire prove`.
type Options struct {
	MaxSteps  int
	MaxStates int
	Solver    string     // empty disables external SMT solver
	Forbid    [][]string // forbidden simultaneous proof-tag tuples
	Goal      string     // optional flow or tag name for reverse goal synthesis
}

// Finding represents a property failure or boundedness notice emitted by Prove.
type Finding struct {
	Severity string   `json:"severity"` // "FAIL" or "UNVERIFIED"
	Code     string   `json:"code"`     // GATE_BYPASS, DOUBLE_CONSUME, UNREACHABLE_TAG, UNREACHABLE_FLOW, DEADLOCK_STATE, SEARCH_BOUNDED, SMT_COUNTEREXAMPLE
	Subject  string   `json:"subject"`
	Message  string   `json:"message"`
	Trace    []string `json:"trace,omitempty"`
}

// IntervalSummary aggregates static int64 overflow checking outcomes.
type IntervalSummary struct {
	Proved         int `json:"proved"`
	RuntimeChecked int `json:"runtime_checked"`
	Failed         int `json:"failed"`
}

// ModelCheckStats records state-space exploration metrics.
type ModelCheckStats struct {
	StatesExplored      int      `json:"states_explored"`
	MaxDepthReached     int      `json:"max_depth_reached"`
	Bounded             bool     `json:"bounded"`
	BoundTagsAbstracted bool     `json:"bound_tags_abstracted"`
	ReachableTags       []string `json:"reachable_tags"`
	UnreachableTags     []string `json:"unreachable_tags,omitempty"`
	ReachableFlows      []string `json:"reachable_flows"`
	UnreachableFlows    []string `json:"unreachable_flows,omitempty"`
	DeadlockStateCount  int      `json:"deadlock_state_count"`
}

// Report is the full structured output of `probatio-ire prove`.
type Report struct {
	Target         string                     `json:"target"`
	Verdict        string                     `json:"verdict"` // "PASS", "FAIL", "UNVERIFIED"
	ModelCheck     ModelCheckStats            `json:"model_check"`
	TerminalStates int                        `json:"terminal_states,omitempty"`
	Interval       IntervalSummary            `json:"interval"`
	ArithOps       []checker.ArithCheckRecord `json:"arith_ops,omitempty"`
	Solver         string                     `json:"solver,omitempty"`
	SMT            []smt.FuncResult           `json:"smt,omitempty"`
	SMTUnits       []*smt.FuncUnit            `json:"-"`
	TagProofs      []smt.TagProofResult       `json:"tag_proofs,omitempty"`
	GoalPlan       *SynthResult               `json:"goal_plan,omitempty"`
	Findings       []Finding                  `json:"findings"`
}

// Run executes finite-state tag transition model checking, per-flow intraprocedural
// path BFS, interval rollup, and optional SMT-LIB2 solver checking.
func Run(ctx context.Context, target string, cp *checker.CheckedProgram, opts Options) Report {
	if opts.MaxSteps <= 0 {
		opts.MaxSteps = DefaultMaxSteps
	}
	if opts.MaxStates <= 0 {
		opts.MaxStates = DefaultMaxStates
	}
	rep := Report{
		Target:   target,
		Findings: []Finding{},
		Solver:   opts.Solver,
		ArithOps: cp.CheckedOps,
	}

	// 1. Interval arithmetic summary
	for _, rec := range cp.CheckedOps {
		switch rec.Status {
		case "PROVED":
			rep.Interval.Proved++
		case "FAIL":
			rep.Interval.Failed++
			rep.Findings = append(rep.Findings, Finding{
				Severity: "FAIL",
				Code:     "ARITH_ALWAYS_TRAPS",
				Subject:  fmt.Sprintf("%s (%s:%d)", rec.Func, rec.File, rec.Line),
				Message:  fmt.Sprintf("integer operation %q always overflows or divides by zero", rec.Op),
			})
		default:
			rep.Interval.RuntimeChecked++
		}
	}

	// 2. Global Quint-style BFS over declared flow proof-tag protocol
	runGlobalTagBFS(cp, opts, &rep)

	// 2b. Optional reverse goal synthesis
	if strings.TrimSpace(opts.Goal) != "" {
		sp := Synthesize(cp, opts.Goal, nil, opts)
		rep.GoalPlan = &sp
		if !sp.Reachable {
			if sp.Bounded && sp.Error == "" {
				rep.Findings = append(rep.Findings, Finding{
					Severity: "UNVERIFIED",
					Code:     "GOAL_SEARCH_BOUNDED",
					Subject:  sp.Goal,
					Message:  fmt.Sprintf("goal %q not reached within search bound (max_steps=%d, max_states=%d)", sp.Goal, opts.MaxSteps, opts.MaxStates),
				})
			} else {
				msg := fmt.Sprintf("goal %s %q is unreachable from {}", sp.GoalKind, sp.Goal)
				if sp.Error != "" {
					msg = sp.Error
				}
				rep.Findings = append(rep.Findings, Finding{
					Severity: "FAIL",
					Code:     "GOAL_UNREACHABLE",
					Subject:  sp.Goal,
					Message:  msg,
				})
			}
		}
	}

	// 3. Per-flow intraprocedural BFS for shortest gate-bypass & double-consume traces
	runIntraproceduralBFS(cp, opts, &rep)

	// 3b. Predicate-carrying proof tags (`tag Name(...) proves (<expr>)`)
	rep.TagProofs = smt.CheckTagProofs(ctx, cp, opts.Solver)
	for _, tp := range rep.TagProofs {
		switch tp.Status {
		case "COUNTEREXAMPLE":
			var trace []string
			var ks []string
			for k := range tp.Counterexample {
				ks = append(ks, k)
			}
			sort.Strings(ks)
			for _, k := range ks {
				trace = append(trace, fmt.Sprintf("%s = %s", k, tp.Counterexample[k]))
			}
			msg := fmt.Sprintf("flow %q does not guarantee %s proves (%s)", tp.Flow, tp.Tag, tp.Predicate)
			if tp.Detail != "" {
				msg += ": " + tp.Detail
			}
			rep.Findings = append(rep.Findings, Finding{
				Severity: "FAIL",
				Code:     "TAG_PROOF_COUNTEREXAMPLE",
				Subject:  fmt.Sprintf("%s -> %s (%s:%d)", tp.Flow, tp.Tag, tp.File, tp.Line),
				Message:  msg,
				Trace:    trace,
			})
		case "UNVERIFIED":
			msg := fmt.Sprintf("tag proof %s proves (%s) is unverified", tp.Tag, tp.Predicate)
			if tp.Detail != "" {
				msg += ": " + tp.Detail
			}
			rep.Findings = append(rep.Findings, Finding{
				Severity: "UNVERIFIED",
				Code:     "TAG_PROOF_UNVERIFIED",
				Subject:  fmt.Sprintf("%s -> %s (%s:%d)", tp.Flow, tp.Tag, tp.File, tp.Line),
				Message:  msg,
			})
		}
	}

	// 4. Optional external SMT-LIB2 solver discharge for pure functions
	if opts.Solver != "" {
		units := smt.EmitProgram(cp)
		rep.SMTUnits = units
		for _, u := range units {
			fr := smt.CheckUnit(ctx, opts.Solver, u)
			rep.SMT = append(rep.SMT, fr)
			if fr.Status == "COUNTEREXAMPLE" {
				for _, vr := range fr.Results {
					if vr.Status == "COUNTEREXAMPLE" {
						var trace []string
						var ks []string
						for k := range vr.Counterexample {
							ks = append(ks, k)
						}
						sort.Strings(ks)
						for _, k := range ks {
							trace = append(trace, fmt.Sprintf("%s = %s", k, vr.Counterexample[k]))
						}
						rep.Findings = append(rep.Findings, Finding{
							Severity: "FAIL",
							Code:     "SMT_COUNTEREXAMPLE",
							Subject:  fmt.Sprintf("%s (%s:%d)", fr.Name, vr.File, vr.Line),
							Message:  fmt.Sprintf("solver counterexample found for %s (%s)", vr.ID, vr.Op),
							Trace:    trace,
						})
					}
				}
			} else if fr.Status != "PROVED" {
				msg := fmt.Sprintf("solver status %s for pure function %s", fr.Status, fr.Name)
				if len(fr.Reasons) > 0 {
					msg += ": " + strings.Join(fr.Reasons, "; ")
				} else {
					var details []string
					for _, vr := range fr.Results {
						if vr.Status != "PROVED" {
							if vr.Detail != "" {
								details = append(details, fmt.Sprintf("%s: %s", vr.ID, vr.Detail))
							} else {
								details = append(details, fmt.Sprintf("%s: %s", vr.ID, vr.Status))
							}
						}
					}
					if len(details) > 0 {
						msg += ": " + strings.Join(details, "; ")
					}
				}
				rep.Findings = append(rep.Findings, Finding{
					Severity: "UNVERIFIED",
					Code:     "SMT_UNVERIFIED",
					Subject:  fr.Name,
					Message:  msg,
				})
			}
		}
	}

	hasFail := false
	hasUnver := false
	for _, f := range rep.Findings {
		if f.Severity == "FAIL" {
			hasFail = true
		} else if f.Severity == "UNVERIFIED" {
			hasUnver = true
		}
	}
	switch {
	case hasFail:
		rep.Verdict = "FAIL"
	case hasUnver:
		rep.Verdict = "UNVERIFIED"
	default:
		rep.Verdict = "PASS"
	}
	return rep
}

type tagCodec struct {
	names    []string       // sorted unique base tag names indexed 0..N-1
	index    map[string]int // base tag name -> bit index
	numWords int            // (N + 63) / 64
}

func newTagCodec(baseNames []string) *tagCodec {
	names := uniqueSorted(baseNames)
	idx := make(map[string]int, len(names))
	for i, name := range names {
		idx[name] = i
	}
	return &tagCodec{
		names:    names,
		index:    idx,
		numWords: (len(names) + 63) / 64,
	}
}

func (c *tagCodec) setTag(words []uint64, base string) bool {
	idx, ok := c.index[base]
	if !ok {
		return false
	}
	words[idx/64] |= uint64(1) << uint(idx%64)
	return true
}

func (c *tagCodec) clearTag(words []uint64, base string) {
	if idx, ok := c.index[base]; ok {
		words[idx/64] &^= uint64(1) << uint(idx%64)
	}
}

func (c *tagCodec) hasTag(words []uint64, base string) bool {
	idx, ok := c.index[base]
	if !ok {
		return false
	}
	return (words[idx/64] & (uint64(1) << uint(idx%64))) != 0
}

func (c *tagCodec) encodeWordsInto(words []uint64, buf []byte) {
	for i := 0; i < c.numWords; i++ {
		binary.LittleEndian.PutUint64(buf[i*8:], words[i])
	}
}

func (c *tagCodec) encodeWords(words []uint64) string {
	if c.numWords == 0 {
		return ""
	}
	buf := make([]byte, c.numWords*8)
	c.encodeWordsInto(words, buf)
	return string(buf)
}

func (c *tagCodec) encodeBaseTags(tags []string) (string, bool) {
	words := make([]uint64, c.numWords)
	for _, raw := range tags {
		if !c.setTag(words, checker.TagBaseName(raw)) {
			return "", false
		}
	}
	return c.encodeWords(words), true
}

func (c *tagCodec) decodeWords(key string, dst []uint64) []uint64 {
	if cap(dst) < c.numWords {
		dst = make([]uint64, c.numWords)
	} else {
		dst = dst[:c.numWords]
	}
	var tmp [8]byte
	for i := 0; i < c.numWords; i++ {
		copy(tmp[:], key[i*8:(i+1)*8])
		dst[i] = binary.LittleEndian.Uint64(tmp[:])
	}
	return dst
}

func (c *tagCodec) formatKey(key string) string {
	if c.numWords == 0 {
		return ""
	}
	words := c.decodeWords(key, nil)
	var parts []string
	for wi, w := range words {
		for w != 0 {
			bit := bits.TrailingZeros64(w)
			idx := wi*64 + bit
			if idx < len(c.names) {
				parts = append(parts, c.names[idx])
			}
			w &= w - 1
		}
	}
	return strings.Join(parts, ",")
}

func maskSubset(sup, sub []uint64) bool {
	for i := range sub {
		if (sup[i] & sub[i]) != sub[i] {
			return false
		}
	}
	return true
}

type bfsParent struct {
	prev string
	step string
}

func runGlobalTagBFS(cp *checker.CheckedProgram, opts Options, rep *Report) {
	runGlobalTagBFSFrom(cp, opts, nil, rep)
}

func maskIntersects(a, b []uint64) bool {
	for i := range a {
		if (a[i] & b[i]) != 0 {
			return true
		}
	}
	return false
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

		// Map each slot ID (e.g. Auth#1) to all slotFactKeys using that provenance slot.
		slotIDToKeys := make(map[string][]string)
		for _, sfk := range uniqueSorted(slotFactKeys) {
			sid := sfk
			if idx := strings.IndexByte(sfk, '('); idx >= 0 {
				sid = sfk[:idx]
			}
			slotIDToKeys[sid] = append(slotIDToKeys[sid], sfk)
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
			}
			for _, invSlot := range n.invalidatesSlots {
				for _, sfk := range slotIDToKeys[invSlot] {
					liveCodec.clearTag(liveWords, sfk)
				}
				for _, pk := range slotIDToPendingKeys[invSlot] {
					pendingCodec.clearTag(pendingWords, pk)
				}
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
			for _, pf := range n.produces {
				clearFactLive(liveWords, pf.fact.factKey)
				liveCodec.setTag(liveWords, makeSlotFactKey(pf.slotID, pf.fact.argsKey))
				factCodec.clearTag(borrowedWords, pf.fact.factKey)
				factCodec.clearTag(consumedWords, pf.fact.factKey)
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

func prereqsSatisfied(held map[string]bool, refs []string) bool {
	for _, r := range refs {
		if !held[checker.TagBaseName(r)] {
			return false
		}
	}
	return true
}

func capListOverlaps(writeCap string, readCaps []string) bool {
	ws, wk, _ := strings.Cut(writeCap, ".")
	for _, rc := range readCaps {
		rs, rk, _ := strings.Cut(rc, ".")
		if ws != rs {
			continue
		}
		if wk == "" || rk == "" || wk == rk || strings.HasPrefix(wk, rk+".") || strings.HasPrefix(rk, wk+".") {
			return true
		}
	}
	return false
}

func encodeTagSet(m map[string]bool) string {
	if len(m) == 0 {
		return ""
	}
	xs := make([]string, 0, len(m))
	for k := range m {
		xs = append(xs, k)
	}
	sort.Strings(xs)
	return strings.Join(xs, ",")
}

func decodeTagSet(s string) map[string]bool {
	m := make(map[string]bool)
	if s == "" {
		return m
	}
	for _, part := range strings.Split(s, ",") {
		if part != "" {
			m[part] = true
		}
	}
	return m
}

func uniqueSorted(xs []string) []string {
	if len(xs) == 0 {
		return nil
	}
	m := make(map[string]bool, len(xs))
	for _, x := range xs {
		m[x] = true
	}
	out := make([]string, 0, len(m))
	for x := range m {
		out = append(out, x)
	}
	sort.Strings(out)
	return out
}

// FormatText formats a prove Report for human inspection.
func FormatText(rep Report) string {
	var b strings.Builder
	fmt.Fprintf(&b, "probatio-ire prove: %s (%s)\n", rep.Verdict, rep.Target)
	terminalSuffix := ""
	if rep.TerminalStates > 0 {
		terminalSuffix = fmt.Sprintf(" terminal_states=%d", rep.TerminalStates)
	}
	fmt.Fprintf(&b, "  model-check: states=%d max_depth=%d bounded=%v reachable_tags=%d unreachable_tags=%d reachable_flows=%d unreachable_flows=%d deadlocks=%d%s\n",
		rep.ModelCheck.StatesExplored,
		rep.ModelCheck.MaxDepthReached,
		rep.ModelCheck.Bounded,
		len(rep.ModelCheck.ReachableTags),
		len(rep.ModelCheck.UnreachableTags),
		len(rep.ModelCheck.ReachableFlows),
		len(rep.ModelCheck.UnreachableFlows),
		rep.ModelCheck.DeadlockStateCount,
		terminalSuffix,
	)
	if rep.ModelCheck.BoundTagsAbstracted {
		b.WriteString("  note: parameterized Tag(x) bindings are abstracted to base tags in global BFS (variable/literal bindings and borrows are checked intraprocedurally and by the type checker)\n")
	}
	fmt.Fprintf(&b, "  interval int64: proved=%d runtime_checked=%d failed=%d\n",
		rep.Interval.Proved, rep.Interval.RuntimeChecked, rep.Interval.Failed)
	if len(rep.TagProofs) > 0 {
		p, c, u := 0, 0, 0
		for _, tp := range rep.TagProofs {
			switch tp.Status {
			case "PROVED":
				p++
			case "COUNTEREXAMPLE":
				c++
			default:
				u++
			}
		}
		fmt.Fprintf(&b, "  tag proofs: proved=%d counterexample=%d unverified=%d\n", p, c, u)
	}
	if rep.Solver != "" {
		proved, ce, unv := 0, 0, 0
		for _, r := range rep.SMT {
			switch r.Status {
			case "PROVED":
				proved++
			case "COUNTEREXAMPLE":
				ce++
			default:
				unv++
			}
		}
		fmt.Fprintf(&b, "  smt (%s): proved=%d counterexample=%d unverified=%d\n", rep.Solver, proved, ce, unv)
	}
	if rep.GoalPlan != nil {
		gp := rep.GoalPlan
		if gp.Reachable {
			names := make([]string, 0, len(gp.Steps))
			for _, st := range gp.Steps {
				names = append(names, st.Flow+"()")
			}
			fmt.Fprintf(&b, "  goal (%s): reachable in %d step(s): %s\n", gp.Goal, len(gp.Steps), strings.Join(names, " -> "))
		} else {
			fmt.Fprintf(&b, "  goal (%s): unreachable\n", gp.Goal)
		}
	}
	for _, f := range rep.Findings {
		fmt.Fprintf(&b, "  [%s] %s (%s): %s\n", f.Severity, f.Code, f.Subject, f.Message)
		for i, step := range f.Trace {
			fmt.Fprintf(&b, "    %d. %s\n", i+1, step)
		}
	}
	return b.String()
}
