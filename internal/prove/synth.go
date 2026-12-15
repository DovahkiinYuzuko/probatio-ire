package prove

import (
	"bytes"
	"encoding/json"
	"fmt"
	"sort"
	"strings"
	"unicode"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

// SynthStep describes one flow invocation along a synthesized protocol plan.
type SynthStep struct {
	Flow        string   `json:"flow"`
	Params      []string `json:"params,omitempty"`
	Requires    []string `json:"requires,omitempty"`
	Consumes    []string `json:"consumes,omitempty"`
	Produces    []string `json:"produces,omitempty"`
	Invalidates []string `json:"invalidates,omitempty"`
	AfterTags   []string `json:"after_tags"`
}

// SynthResult is the outcome of reverse goal synthesis over the abstract proof-tag transition graph.
type SynthResult struct {
	Goal                string      `json:"goal"`
	GoalKind            string      `json:"goal_kind"` // "flow", "tag", or "unknown"
	FromTags            []string    `json:"from_tags"`
	Reachable           bool        `json:"reachable"`
	AlreadySatisfied    bool        `json:"already_satisfied,omitempty"`
	Bounded             bool        `json:"bounded,omitempty"`
	BoundTagsAbstracted bool        `json:"bound_tags_abstracted,omitempty"`
	StatesExplored      int         `json:"states_explored"`
	Steps               []SynthStep `json:"steps"`
	Error               string      `json:"error,omitempty"`
}

type tagSlot struct {
	id    string
	base  string
	reads []string
}

type protocolModel struct {
	tags            []string
	tagBaseSet      map[string]bool
	slots           []tagSlot
	slotByID        map[string]tagSlot
	baseSlots       map[string][]string
	entrySlot       map[string]tagSlot
	producerSlot    map[string]map[string]string
	producerReads   map[string][]string
	flows           []*checker.FuncInfo
	boundAbstracted bool
}

func buildProtocolModel(cp *checker.CheckedProgram) *protocolModel {
	pm := &protocolModel{
		tags:          append([]string(nil), cp.TagOrder...),
		tagBaseSet:    make(map[string]bool, len(cp.TagOrder)),
		slotByID:      make(map[string]tagSlot),
		baseSlots:     make(map[string][]string),
		entrySlot:     make(map[string]tagSlot),
		producerSlot:  make(map[string]map[string]string),
		producerReads: make(map[string][]string),
	}
	sort.Strings(pm.tags)
	allBases := make(map[string]bool, len(pm.tags))
	for _, t := range pm.tags {
		base := checker.TagBaseName(t)
		pm.tagBaseSet[base] = true
		allBases[base] = true
		if cp.TagParams[base] != "" || len(cp.TagParamNames[base]) > 0 || checker.TagHasParam(t) {
			pm.boundAbstracted = true
		}
	}

	sigReadsByBase := make(map[string]map[string][]string)
	flowSig := make(map[string]map[string]string)
	for _, name := range cp.FuncOrder {
		if name == "main" {
			continue
		}
		fi := cp.Funcs[name]
		if fi == nil || !fi.Decl.IsFlow {
			continue
		}
		reads := uniqueSorted(fi.Reads)
		sigKey := strings.Join(reads, "\x00")
		for _, p := range fi.Produces {
			b := checker.TagBaseName(p)
			allBases[b] = true
			pm.producerReads[b] = append(pm.producerReads[b], reads...)
			if sigReadsByBase[b] == nil {
				sigReadsByBase[b] = make(map[string][]string)
			}
			sigReadsByBase[b][sigKey] = reads
			if flowSig[name] == nil {
				flowSig[name] = make(map[string]string)
			}
			flowSig[name][b] = sigKey
		}
		for _, r := range fi.Requires {
			allBases[checker.TagBaseName(r)] = true
		}
		for _, c := range fi.Consumes {
			allBases[checker.TagBaseName(c)] = true
		}
		pm.flows = append(pm.flows, fi)
	}
	sort.Slice(pm.flows, func(i, j int) bool {
		return pm.flows[i].Decl.Name < pm.flows[j].Decl.Name
	})

	baseList := make([]string, 0, len(allBases))
	for b := range allBases {
		baseList = append(baseList, b)
	}
	sort.Strings(baseList)

	for _, b := range baseList {
		unionReads := uniqueSorted(pm.producerReads[b])
		pm.producerReads[b] = unionReads
		unionKey := strings.Join(unionReads, "\x00")
		sigMap := sigReadsByBase[b]
		if len(sigMap) <= 1 {
			sl := tagSlot{id: b, base: b, reads: unionReads}
			pm.slots = append(pm.slots, sl)
			pm.slotByID[b] = sl
			pm.baseSlots[b] = []string{b}
			pm.entrySlot[b] = sl
			for fname, bm := range flowSig {
				if _, ok := bm[b]; ok {
					if pm.producerSlot[fname] == nil {
						pm.producerSlot[fname] = make(map[string]string)
					}
					pm.producerSlot[fname][b] = b
				}
			}
			continue
		}
		keys := make([]string, 0, len(sigMap))
		for k := range sigMap {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		sigToID := make(map[string]string, len(keys))
		matchedUnion := false
		for idx, k := range keys {
			sid := fmt.Sprintf("%s#%d", b, idx)
			sl := tagSlot{id: sid, base: b, reads: sigMap[k]}
			pm.slots = append(pm.slots, sl)
			pm.slotByID[sid] = sl
			pm.baseSlots[b] = append(pm.baseSlots[b], sid)
			sigToID[k] = sid
			if k == unionKey {
				pm.entrySlot[b] = sl
				matchedUnion = true
			}
		}
		if !matchedUnion {
			// Dedicated entry provenance slot carrying union reads for unknown caller-supplied provenance.
			pm.entrySlot[b] = tagSlot{id: b + "#entry", base: b, reads: unionReads}
		}
		for fname, bm := range flowSig {
			if sk, ok := bm[b]; ok {
				if pm.producerSlot[fname] == nil {
					pm.producerSlot[fname] = make(map[string]string)
				}
				pm.producerSlot[fname][b] = sigToID[sk]
			}
		}
	}
	sort.Slice(pm.slots, func(i, j int) bool {
		return pm.slots[i].id < pm.slots[j].id
	})
	return pm
}

func (pm *protocolModel) slotFor(id string) tagSlot {
	if sl, ok := pm.slotByID[id]; ok {
		return sl
	}
	if base, suffix, ok := strings.Cut(id, "#"); ok && suffix == "entry" {
		if sl, exists := pm.entrySlot[base]; exists {
			return sl
		}
	}
	base := id
	if b, _, ok := strings.Cut(id, "#"); ok {
		base = b
	}
	return tagSlot{id: id, base: base, reads: pm.producerReads[base]}
}

func (pm *protocolModel) slotIDForProducer(flowName, base string) string {
	if bm := pm.producerSlot[flowName]; bm != nil {
		if sid, ok := bm[base]; ok {
			return sid
		}
	}
	return base
}

func (pm *protocolModel) entrySlotID(base string) string {
	if sl, ok := pm.entrySlot[base]; ok {
		return sl.id
	}
	return base
}

func (pm *protocolModel) slotsForBase(base string, includeEntry bool) []string {
	out := append([]string(nil), pm.baseSlots[base]...)
	if includeEntry {
		if es, ok := pm.entrySlot[base]; ok {
			found := false
			for _, id := range out {
				if id == es.id {
					found = true
					break
				}
			}
			if !found {
				out = append(out, es.id)
			}
		}
	}
	if len(out) == 0 {
		return []string{base}
	}
	return out
}

func (pm *protocolModel) hasBase(held map[string]bool, base string) bool {
	for sid := range held {
		if pm.slotFor(sid).base == base {
			return true
		}
	}
	return false
}

func (pm *protocolModel) prereqsSatisfied(held map[string]bool, refs []string) bool {
	for _, r := range refs {
		if !pm.hasBase(held, checker.TagBaseName(r)) {
			return false
		}
	}
	return true
}

func (pm *protocolModel) baseNamesOf(held map[string]bool) []string {
	if len(held) == 0 {
		return []string{}
	}
	m := make(map[string]bool, len(held))
	for sid := range held {
		m[pm.slotFor(sid).base] = true
	}
	out := make([]string, 0, len(m))
	for b := range m {
		out = append(out, b)
	}
	sort.Strings(out)
	return out
}

func (pm *protocolModel) applyFlowTransition(held map[string]bool, fi *checker.FuncInfo) (nextSet map[string]bool, invalidated []string) {
	nextSet = make(map[string]bool, len(held)+len(fi.Produces))
	for sid := range held {
		nextSet[sid] = true
	}
	clearBase := func(base string) {
		for sid := range nextSet {
			if pm.slotFor(sid).base == base {
				delete(nextSet, sid)
			}
		}
	}
	for _, c := range fi.Consumes {
		clearBase(checker.TagBaseName(c))
	}
	for _, w := range fi.Writes {
		for sid := range nextSet {
			sl := pm.slotFor(sid)
			if capListOverlaps(w, sl.reads) {
				delete(nextSet, sid)
				invalidated = append(invalidated, sl.base)
			}
		}
	}
	for _, p := range fi.Produces {
		b := checker.TagBaseName(p)
		clearBase(b)
		nextSet[pm.slotIDForProducer(fi.Decl.Name, b)] = true
	}
	return nextSet, uniqueSorted(invalidated)
}

func formatFlowParams(fi *checker.FuncInfo) []string {
	if fi == nil || fi.Decl == nil || len(fi.Params) == 0 {
		return nil
	}
	out := make([]string, 0, len(fi.Params))
	for i, pt := range fi.Params {
		name := fmt.Sprintf("arg%d", i)
		if i < len(fi.Decl.Params) && fi.Decl.Params[i].Name != "" {
			name = fi.Decl.Params[i].Name
		}
		out = append(out, fmt.Sprintf("%s: %s", name, pt.String()))
	}
	return out
}

func makeSynthStep(pm *protocolModel, fi *checker.FuncInfo, invalidated []string, nextSet map[string]bool) SynthStep {
	after := pm.baseNamesOf(nextSet)
	return SynthStep{
		Flow:        fi.Decl.Name,
		Params:      formatFlowParams(fi),
		Requires:    append([]string(nil), fi.Requires...),
		Consumes:    append([]string(nil), fi.Consumes...),
		Produces:    append([]string(nil), fi.Produces...),
		Invalidates: invalidated,
		AfterTags:   after,
	}
}

// Synthesize finds a shortest sequence of non-main flow calls from initTags that
// either enables and calls the named goal flow or reaches a state holding the named
// goal proof tag (abstracted to base tag names, consistent with global tag BFS).
func Synthesize(cp *checker.CheckedProgram, goal string, initTags []string, opts Options) SynthResult {
	if opts.MaxSteps <= 0 {
		opts.MaxSteps = DefaultMaxSteps
	}
	if opts.MaxStates <= 0 {
		opts.MaxStates = DefaultMaxStates
	}
	goal = strings.TrimSpace(goal)
	res := SynthResult{
		Goal:     goal,
		GoalKind: "unknown",
		FromTags: []string{},
		Steps:    []SynthStep{},
	}
	pm := buildProtocolModel(cp)
	tagBaseSet := pm.tagBaseSet
	flows := pm.flows
	res.BoundTagsAbstracted = pm.boundAbstracted

	if goal == "" {
		res.Error = "goal must not be empty"
		return res
	}
	goalBase := checker.TagBaseName(goal)
	if goal == "main" {
		res.Error = `goal flow "main" is the entrypoint; specify a non-main flow or declared tag`
		return res
	}
	if fi, ok := cp.Funcs[goal]; ok && fi != nil && fi.Decl.IsFlow {
		res.GoalKind = "flow"
	} else if tagBaseSet[goalBase] {
		res.GoalKind = "tag"
	} else {
		res.Error = fmt.Sprintf("unknown goal %q (not a non-main flow or declared proof tag)", goal)
		return res
	}

	initSet := make(map[string]bool)
	for _, raw := range initTags {
		t := strings.TrimSpace(raw)
		if t == "" {
			continue
		}
		base := checker.TagBaseName(t)
		if !tagBaseSet[base] {
			res.Error = fmt.Sprintf("unknown initial tag %q", t)
			return res
		}
		initSet[pm.entrySlotID(base)] = true
	}
	res.FromTags = pm.baseNamesOf(initSet)

	var forbidTuples [][]string
	for _, rawTuple := range opts.Forbid {
		var norm []string
		for _, rawTag := range rawTuple {
			t := strings.TrimSpace(rawTag)
			if t == "" {
				continue
			}
			b := checker.TagBaseName(t)
			if !tagBaseSet[b] {
				res.Error = fmt.Sprintf("unknown forbidden tag %q", t)
				return res
			}
			norm = append(norm, b)
		}
		if len(norm) > 0 {
			forbidTuples = append(forbidTuples, uniqueSorted(norm))
		}
	}
	isForbidden := func(set map[string]bool) bool {
		for _, tuple := range forbidTuples {
			all := true
			for _, b := range tuple {
				if !pm.hasBase(set, b) {
					all = false
					break
				}
			}
			if all {
				return true
			}
		}
		return false
	}
	matchesGoal := func(fi *checker.FuncInfo, nextSet map[string]bool) bool {
		return (res.GoalKind == "flow" && fi.Decl.Name == goal) || (res.GoalKind == "tag" && pm.hasBase(nextSet, goalBase))
	}

	if isForbidden(initSet) {
		res.StatesExplored = 1
		return res
	}
	if res.GoalKind == "tag" && pm.hasBase(initSet, goalBase) {
		res.Reachable = true
		res.AlreadySatisfied = true
		res.StatesExplored = 1
		return res
	}

	type qnode struct {
		state string
		depth int
		steps []SynthStep
	}
	initKey := encodeTagSet(initSet)
	visited := map[string]bool{initKey: true}
	queue := []qnode{{state: initKey, depth: 0}}
	depthCapped := make(map[string]bool)
	var depthFrontier []string
	var stateFrontier []string

	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		held := decodeTagSet(cur.state)
		for _, fi := range flows {
			if !pm.prereqsSatisfied(held, fi.Requires) || !pm.prereqsSatisfied(held, fi.Consumes) {
				continue
			}
			nextSet, inv := pm.applyFlowTransition(held, fi)
			if isForbidden(nextSet) {
				continue
			}
			if matchesGoal(fi, nextSet) {
				if cur.depth+1 > opts.MaxSteps {
					res.Bounded = true
					continue
				}
				step := makeSynthStep(pm, fi, inv, nextSet)
				plan := make([]SynthStep, len(cur.steps)+1)
				copy(plan, cur.steps)
				plan[len(cur.steps)] = step
				res.Reachable = true
				res.StatesExplored = len(visited)
				res.Steps = plan
				return res
			}
			nk := encodeTagSet(nextSet)
			if visited[nk] {
				continue
			}
			if cur.depth+1 >= opts.MaxSteps {
				if !depthCapped[nk] {
					depthCapped[nk] = true
					depthFrontier = append(depthFrontier, nk)
				}
				continue
			}
			if len(visited) >= opts.MaxStates {
				stateFrontier = append(stateFrontier, cur.state)
				continue
			}
			visited[nk] = true
			step := makeSynthStep(pm, fi, inv, nextSet)
			plan := make([]SynthStep, len(cur.steps)+1)
			copy(plan, cur.steps)
			plan[len(cur.steps)] = step
			queue = append(queue, qnode{state: nk, depth: cur.depth + 1, steps: plan})
		}
	}

	hasExpansion := func(frontier []string, skipDepthCapped bool) bool {
		seen := make(map[string]bool, len(frontier))
		for _, fk := range frontier {
			if seen[fk] {
				continue
			}
			seen[fk] = true
			held := decodeTagSet(fk)
			for _, fi := range flows {
				if !pm.prereqsSatisfied(held, fi.Requires) || !pm.prereqsSatisfied(held, fi.Consumes) {
					continue
				}
				nextSet, _ := pm.applyFlowTransition(held, fi)
				if isForbidden(nextSet) {
					continue
				}
				nk := encodeTagSet(nextSet)
				if matchesGoal(fi, nextSet) {
					return true
				}
				if !visited[nk] && (!skipDepthCapped || !depthCapped[nk]) {
					return true
				}
			}
		}
		return false
	}
	if !res.Bounded && (hasExpansion(stateFrontier, false) || hasExpansion(depthFrontier, true)) {
		res.Bounded = true
	}

	res.StatesExplored = len(visited)
	return res
}

// FormatSynth renders a SynthResult in "text", "json", "ire", or "mermaid" format.
func FormatSynth(cp *checker.CheckedProgram, res SynthResult, format string) (string, error) {
	switch format {
	case "json":
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		if err := enc.Encode(res); err != nil {
			return "", err
		}
		return buf.String(), nil

	case "text":
		var b strings.Builder
		fromStr := "{" + strings.Join(res.FromTags, ", ") + "}"
		if res.Error != "" {
			fmt.Fprintf(&b, "probatio-ire synthesize: ERROR (%s): %s\n", res.Goal, res.Error)
			return b.String(), nil
		}
		if !res.Reachable {
			status := "UNREACHABLE"
			if res.Bounded {
				status = "UNVERIFIED (search bounded)"
			}
			fmt.Fprintf(&b, "probatio-ire synthesize: %s (%s %q from %s, states=%d)\n",
				status, res.GoalKind, res.Goal, fromStr, res.StatesExplored)
			return b.String(), nil
		}
		if res.AlreadySatisfied {
			fmt.Fprintf(&b, "probatio-ire synthesize: REACHABLE (tag %q already present in %s)\n", res.Goal, fromStr)
			return b.String(), nil
		}
		fmt.Fprintf(&b, "probatio-ire synthesize: REACHABLE (%s %q from %s in %d step(s), states=%d)\n",
			res.GoalKind, res.Goal, fromStr, len(res.Steps), res.StatesExplored)
		if res.BoundTagsAbstracted {
			b.WriteString("  note: parameterized Tag(...) bindings are abstracted to base tags; pass consistent arguments across steps\n")
		}
		for i, st := range res.Steps {
			var notes []string
			if len(st.Requires) > 0 {
				notes = append(notes, "requires "+strings.Join(st.Requires, ", "))
			}
			if len(st.Consumes) > 0 {
				notes = append(notes, "consumes "+strings.Join(st.Consumes, ", "))
			}
			if len(st.Invalidates) > 0 {
				notes = append(notes, "invalidates "+strings.Join(st.Invalidates, ", "))
			}
			suffix := ""
			if len(notes) > 0 {
				suffix = " [" + strings.Join(notes, "; ") + "]"
			}
			fmt.Fprintf(&b, "  %d. %s(%s) -> {%s}%s\n",
				i+1, st.Flow, strings.Join(st.Params, ", "), strings.Join(st.AfterTags, ", "), suffix)
		}
		return b.String(), nil

	case "ire":
		if res.Error != "" {
			return "", fmt.Errorf("%s", res.Error)
		}
		if !res.Reachable {
			return "", fmt.Errorf("goal %q is not reachable from {%s}", res.Goal, strings.Join(res.FromTags, ", "))
		}
		var b strings.Builder
		fmt.Fprintf(&b, "// Synthesized shortest plan for %s %q from {%s}\n",
			res.GoalKind, res.Goal, strings.Join(res.FromTags, ", "))
		if res.BoundTagsAbstracted {
			b.WriteString("// Note: bind matching argument values for parameterized tags.\n")
		}
		fnName := "plan_" + sanitizeSynthIdent(res.Goal)
		readSet := make(map[string]bool)
		writeSet := make(map[string]bool)
		if cp != nil {
			for _, st := range res.Steps {
				if fi, ok := cp.Funcs[st.Flow]; ok && fi != nil {
					for _, r := range fi.Reads {
						readSet[r] = true
					}
					for _, w := range fi.Writes {
						writeSet[w] = true
					}
				}
			}
		}
		var reads, writes []string
		for r := range readSet {
			reads = append(reads, r)
		}
		for w := range writeSet {
			writes = append(writes, w)
		}
		sort.Strings(reads)
		sort.Strings(writes)
		if len(reads) == 0 && len(writes) == 0 {
			fmt.Fprintf(&b, "flow %s() -> Result<Unit, Error> {\n", fnName)
		} else {
			fmt.Fprintf(&b, "flow %s() -> Result<Unit, Error>\n", fnName)
			if len(reads) > 0 {
				fmt.Fprintf(&b, "  read %s\n", strings.Join(reads, ", "))
			}
			if len(writes) > 0 {
				fmt.Fprintf(&b, "  write %s\n", strings.Join(writes, ", "))
			}
			b.WriteString("{\n")
		}
		for _, st := range res.Steps {
			args := make([]string, 0, len(st.Params))
			for _, p := range st.Params {
				args = append(args, "/* "+p+" */")
			}
			trySuffix := ""
			if cp != nil {
				if fi, ok := cp.Funcs[st.Flow]; ok && fi != nil && fi.Return.Kind == types.KResult {
					trySuffix = "?"
				}
			}
			fmt.Fprintf(&b, "  %s(%s)%s\n", st.Flow, strings.Join(args, ", "), trySuffix)
		}
		b.WriteString("  return Ok(unit())\n")
		b.WriteString("}\n")
		return b.String(), nil

	case "mermaid":
		if res.Error != "" {
			return "", fmt.Errorf("%s", res.Error)
		}
		if !res.Reachable {
			return "", fmt.Errorf("goal %q is not reachable from {%s}", res.Goal, strings.Join(res.FromTags, ", "))
		}
		var b strings.Builder
		b.WriteString("flowchart LR\n")
		fmt.Fprintf(&b, "  S0[\"{%s}\"]\n", strings.Join(res.FromTags, ", "))
		for i, st := range res.Steps {
			fmt.Fprintf(&b, "  S%d[\"{%s}\"]\n", i+1, strings.Join(st.AfterTags, ", "))
			fmt.Fprintf(&b, "  S%d -->|\"%s()\"| S%d\n", i, strings.ReplaceAll(st.Flow, `"`, `'`), i+1)
		}
		return b.String(), nil

	default:
		return "", fmt.Errorf("unsupported format %q (use text, json, ire, or mermaid)", format)
	}
}

func sanitizeSynthIdent(s string) string {
	var b strings.Builder
	for _, r := range s {
		if unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	if b.Len() == 0 {
		return "goal"
	}
	return b.String()
}
