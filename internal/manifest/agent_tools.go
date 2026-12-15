package manifest

import (
	"bytes"
	"encoding/json"
	"fmt"
	"sort"
	"strconv"
	"strings"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

// BoundTagInput specifies a held proof tag together with verified parameter values
// keyed by the tag's declared parameter names (or matching flow parameter names).
type BoundTagInput struct {
	Tag    string            `json:"tag"`
	Values map[string]string `json:"values,omitempty"`
}

// AgentToolStep describes one flow invocation along a shortest unlock sequence.
type AgentToolStep struct {
	Flow     string   `json:"flow"`
	Produces []string `json:"produces,omitempty"`
	Requires []string `json:"requires,omitempty"`
	Consumes []string `json:"consumes,omitempty"`
}

// BlockedToolEntry explains why a flow tool is currently excluded from an agent's
// callable projection and, when reachable, the shortest sequence of flows to unlock it.
type BlockedToolEntry struct {
	Name         string          `json:"name"`
	Reason       string          `json:"reason"`
	MissingTags  []string        `json:"missing_tags,omitempty"`
	ShortestPath []AgentToolStep `json:"shortest_path,omitempty"`
	Reachable    bool            `json:"reachable"`
	Note         string          `json:"note,omitempty"`
}

// AgentProjectionDocument is the state-filtered JSON Schema tool view for an AI agent
// holding a specific set of proof tags and optional parameter witness bindings.
type AgentProjectionDocument struct {
	Version        int                `json:"version"`
	Schema         string             `json:"schema"`
	HeldTags       []string           `json:"held_tags"`
	AvailableTools []ToolSchemaEntry  `json:"available_tools"`
	BlockedTools   []BlockedToolEntry `json:"blocked_tools"`
}

// ProjectAgentTools partitions non-main flows in cp into immediately callable tools
// (pinning JSON Schema `const` / `enum` constraints for parameter values backed by
// supplied BoundTagInput entries) and blocked tools annotated with missing tags and
// deterministic shortest unlock paths respecting requires, consumes, produces, and
// write-triggered invalidation.
func ProjectAgentTools(m *Manifest, cp *checker.CheckedProgram, heldTags []string, bindings []BoundTagInput) AgentProjectionDocument {
	baseSchema := BuildToolsSchema(m, cp)
	heldSet := make(map[string]bool, len(heldTags)+len(bindings))
	for _, t := range heldTags {
		base := checker.TagBaseName(strings.TrimSpace(t))
		if base != "" {
			heldSet[base] = true
		}
	}
	bindingsByTag := make(map[string][]map[string]string)
	for _, b := range bindings {
		base := checker.TagBaseName(strings.TrimSpace(b.Tag))
		if base == "" {
			continue
		}
		heldSet[base] = true
		if len(b.Values) > 0 {
			cpVals := make(map[string]string, len(b.Values))
			for k, v := range b.Values {
				cpVals[strings.TrimSpace(k)] = v
			}
			bindingsByTag[base] = append(bindingsByTag[base], cpVals)
		}
	}

	heldSorted := mapKeysSorted(heldSet)
	if heldSorted == nil {
		heldSorted = []string{}
	}
	doc := AgentProjectionDocument{
		Version:        1,
		Schema:         jsonSchemaDraft202012,
		HeldTags:       heldSorted,
		AvailableTools: []ToolSchemaEntry{},
		BlockedTools:   []BlockedToolEntry{},
	}
	if cp == nil {
		return doc
	}

	producerReads := collectTagProducerReads(cp)
	flowNames := sortedNonMainFlows(cp)

	for _, entry := range baseSchema.Tools {
		fi := cp.Funcs[entry.Name]
		if fi == nil {
			continue
		}
		prereqs := make([]string, 0, len(fi.Requires)+len(fi.Consumes))
		prereqs = append(prereqs, fi.Requires...)
		prereqs = append(prereqs, fi.Consumes...)

		missingSet := make(map[string]bool)
		var missing []string
		for _, ref := range prereqs {
			base := checker.TagBaseName(ref)
			if !heldSet[base] && !missingSet[base] {
				missingSet[base] = true
				missing = append(missing, ref)
			}
		}
		if len(missing) == 0 {
			projected := cloneToolEntry(entry)
			if ok, conflict := pinBoundParams(&projected, fi, cp, prereqs, bindingsByTag); !ok {
				doc.BlockedTools = append(doc.BlockedTools, BlockedToolEntry{
					Name:      entry.Name,
					Reason:    conflict,
					Reachable: false,
				})
				continue
			}
			doc.AvailableTools = append(doc.AvailableTools, projected)
			continue
		}

		path, reachable, note := findShortestUnlockPath(cp, flowNames, producerReads, heldSet, fi)
		reason := fmt.Sprintf("missing required proof tag(s): %s", strings.Join(missing, ", "))
		doc.BlockedTools = append(doc.BlockedTools, BlockedToolEntry{
			Name:         entry.Name,
			Reason:       reason,
			MissingTags:  missing,
			ShortestPath: path,
			Reachable:    reachable,
			Note:         note,
		})
	}

	return doc
}

// CheckAgentCall verifies whether flowName is currently callable under heldTags and
// bindings, returning the pinned ToolSchemaEntry when allowed or the BlockedToolEntry
// when gated by missing proof tags.
func CheckAgentCall(m *Manifest, cp *checker.CheckedProgram, flowName string, heldTags []string, bindings []BoundTagInput) (allowed bool, tool *ToolSchemaEntry, blocked *BlockedToolEntry, err error) {
	if cp == nil {
		return false, nil, nil, fmt.Errorf("unknown flow %q", flowName)
	}
	fi, ok := cp.Funcs[flowName]
	if !ok || fi == nil || !fi.Decl.IsFlow || flowName == "main" {
		return false, nil, nil, fmt.Errorf("unknown flow %q", flowName)
	}
	doc := ProjectAgentTools(m, cp, heldTags, bindings)
	for i := range doc.AvailableTools {
		if doc.AvailableTools[i].Name == flowName {
			t := doc.AvailableTools[i]
			return true, &t, nil, nil
		}
	}
	for i := range doc.BlockedTools {
		if doc.BlockedTools[i].Name == flowName {
			b := doc.BlockedTools[i]
			return false, nil, &b, nil
		}
	}
	return false, nil, nil, fmt.Errorf("unknown flow %q", flowName)
}

// FormatAgentProjectionJSON renders doc as deterministic indented JSON without HTML escaping.
func FormatAgentProjectionJSON(doc AgentProjectionDocument) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(doc); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// FormatAgentProjectionText renders doc as a concise human-readable summary listing
// held tags, callable tools (with any pinned parameters), and blocked tools with unlock paths.
func FormatAgentProjectionText(doc AgentProjectionDocument) string {
	var b strings.Builder
	if len(doc.HeldTags) == 0 {
		b.WriteString("Held tags: (none)\n")
	} else {
		fmt.Fprintf(&b, "Held tags: %s\n", strings.Join(doc.HeldTags, ", "))
	}
	fmt.Fprintf(&b, "Available tools (%d):\n", len(doc.AvailableTools))
	for _, t := range doc.AvailableTools {
		if len(t.XProbatio.PinnedParams) == 0 {
			fmt.Fprintf(&b, "  - %s\n", t.Name)
			continue
		}
		keys := make([]string, 0, len(t.XProbatio.PinnedParams))
		for k := range t.XProbatio.PinnedParams {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		parts := make([]string, 0, len(keys))
		for _, k := range keys {
			raw, _ := json.Marshal(t.XProbatio.PinnedParams[k])
			parts = append(parts, fmt.Sprintf("%s=%s", k, string(raw)))
		}
		fmt.Fprintf(&b, "  - %s (pinned: %s)\n", t.Name, strings.Join(parts, ", "))
	}
	fmt.Fprintf(&b, "Blocked tools (%d):\n", len(doc.BlockedTools))
	for _, bl := range doc.BlockedTools {
		fmt.Fprintf(&b, "  - %s: %s", bl.Name, bl.Reason)
		if bl.Reachable && len(bl.ShortestPath) > 0 {
			steps := make([]string, 0, len(bl.ShortestPath))
			for _, st := range bl.ShortestPath {
				steps = append(steps, st.Flow)
			}
			fmt.Fprintf(&b, " | unlock: %s", strings.Join(steps, " -> "))
		} else if !bl.Reachable {
			b.WriteString(" | unreachable")
		}
		b.WriteByte('\n')
	}
	return b.String()
}

func sortedNonMainFlows(cp *checker.CheckedProgram) []string {
	var out []string
	for _, name := range sortedCopy(cp.FuncOrder) {
		fi := cp.Funcs[name]
		if fi != nil && fi.Decl != nil && fi.Decl.IsFlow && name != "main" {
			out = append(out, name)
		}
	}
	return out
}

func collectTagProducerReads(cp *checker.CheckedProgram) map[string][]string {
	tmp := make(map[string]map[string]bool)
	for _, name := range sortedNonMainFlows(cp) {
		fi := cp.Funcs[name]
		if len(fi.Produces) == 0 || len(fi.Reads) == 0 {
			continue
		}
		for _, prod := range fi.Produces {
			base := checker.TagBaseName(prod)
			if tmp[base] == nil {
				tmp[base] = make(map[string]bool)
			}
			for _, r := range fi.Reads {
				tmp[base][r] = true
			}
		}
	}
	out := make(map[string][]string, len(tmp))
	for base, set := range tmp {
		out[base] = mapKeysSorted(set)
	}
	return out
}

func flowReadyForTags(fi *checker.FuncInfo, held map[string]bool) bool {
	for _, r := range fi.Requires {
		if !held[checker.TagBaseName(r)] {
			return false
		}
	}
	for _, c := range fi.Consumes {
		if !held[checker.TagBaseName(c)] {
			return false
		}
	}
	return true
}

func applyFlowStep(fi *checker.FuncInfo, held map[string]bool, producerReads map[string][]string) map[string]bool {
	next := make(map[string]bool, len(held)+len(fi.Produces))
	for t := range held {
		next[t] = true
	}
	for _, c := range fi.Consumes {
		delete(next, checker.TagBaseName(c))
	}
	if len(fi.Writes) > 0 {
		for t := range next {
			rds := producerReads[t]
			if len(rds) == 0 {
				continue
			}
			for _, w := range fi.Writes {
				if capOverlapsAny(w, rds) {
					delete(next, t)
					break
				}
			}
		}
	}
	for _, p := range fi.Produces {
		base := checker.TagBaseName(p)
		if base != "" {
			next[base] = true
		}
	}
	return next
}

func tagStateKey(held map[string]bool) string {
	if len(held) == 0 {
		return ""
	}
	return strings.Join(mapKeysSorted(held), "\x00")
}

func findShortestUnlockPath(cp *checker.CheckedProgram, flowNames []string, producerReads map[string][]string, initial map[string]bool, target *checker.FuncInfo) ([]AgentToolStep, bool, string) {
	const maxVisitedStates = 4096

	type node struct {
		state map[string]bool
		steps []string
	}
	start := make(map[string]bool, len(initial))
	for k := range initial {
		start[k] = true
	}
	visited := map[string]bool{tagStateKey(start): true}
	queue := []node{{state: start}}

	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		for _, fname := range flowNames {
			if fname == target.Decl.Name {
				continue
			}
			fi := cp.Funcs[fname]
			if fi == nil || len(fi.Produces) == 0 {
				continue
			}
			if !flowReadyForTags(fi, cur.state) {
				continue
			}
			nxt := applyFlowStep(fi, cur.state, producerReads)
			key := tagStateKey(nxt)
			if visited[key] {
				continue
			}
			steps := make([]string, len(cur.steps)+1)
			copy(steps, cur.steps)
			steps[len(cur.steps)] = fname
			if flowReadyForTags(target, nxt) {
				out := make([]AgentToolStep, 0, len(steps))
				for _, sn := range steps {
					sf := cp.Funcs[sn]
					out = append(out, AgentToolStep{
						Flow:     sn,
						Produces: sortedCopy(sf.Produces),
						Requires: sortedCopy(sf.Requires),
						Consumes: sortedCopy(sf.Consumes),
					})
				}
				return out, true, ""
			}
			if len(visited) >= maxVisitedStates {
				return nil, false, fmt.Sprintf("unlock search exceeded state limit (%d)", maxVisitedStates)
			}
			visited[key] = true
			queue = append(queue, node{state: nxt, steps: steps})
		}
	}
	return nil, false, "no valid sequence of declared flows satisfies all prerequisites without invalidating or consuming them"
}

func pinBoundParams(entry *ToolSchemaEntry, fi *checker.FuncInfo, cp *checker.CheckedProgram, prereqs []string, bindingsByTag map[string][]map[string]string) (bool, string) {
	props, _ := entry.InputSchema["properties"].(map[string]any)
	if len(props) == 0 {
		return true, ""
	}
	flowParamTypes := make(map[string]*types.Type, len(fi.Params))
	for i, pt := range fi.Params {
		if i < len(fi.Decl.Params) && fi.Decl.Params[i].Name != "" {
			flowParamTypes[fi.Decl.Params[i].Name] = pt
		}
	}

	type typedCandidate struct {
		sortKey string
		value   any
	}
	type boundRelation struct {
		params []string
		tuples []map[string]typedCandidate
	}

	tupleKey := func(params []string, tup map[string]typedCandidate) string {
		parts := make([]string, len(params))
		for i, p := range params {
			parts[i] = p + "=" + tup[p].sortKey
		}
		return strings.Join(parts, "\x00")
	}

	var relations []boundRelation
	for _, ref := range prereqs {
		base := checker.TagBaseName(ref)
		argNames := checker.TagArgNames(ref)
		if len(argNames) == 0 {
			continue
		}
		tagBindings := bindingsByTag[base]
		if len(tagBindings) == 0 {
			continue
		}
		declNames := cp.TagParamNames[base]
		declTypes := cp.TagParamTypes[base]

		paramSet := make(map[string]bool)
		for _, flowParam := range argNames {
			if _, hasProp := props[flowParam]; hasProp {
				paramSet[flowParam] = true
			}
		}
		if len(paramSet) == 0 {
			continue
		}
		relParams := mapKeysSorted(paramSet)
		seenTuples := make(map[string]bool)
		var tuples []map[string]typedCandidate
		sawAnyBindingForRel := false

		for _, vals := range tagBindings {
			tup := make(map[string]typedCandidate, len(relParams))
			consistent := true
			matchedAny := false
			for i, flowParam := range argNames {
				if !paramSet[flowParam] {
					continue
				}
				var targetType *types.Type
				if i < len(declTypes) && declTypes[i] != nil {
					targetType = declTypes[i]
				}
				if targetType == nil {
					targetType = flowParamTypes[flowParam]
				}
				declParam := ""
				if i < len(declNames) {
					declParam = declNames[i]
				}
				raw, ok := vals[declParam]
				if !ok || declParam == "" {
					raw, ok = vals[flowParam]
				}
				if !ok {
					continue
				}
				matchedAny = true
				typed, sk := parseBoundTagValue(raw, targetType)
				if prev, exists := tup[flowParam]; exists && prev.sortKey != sk {
					consistent = false
					break
				}
				tup[flowParam] = typedCandidate{sortKey: sk, value: typed}
			}
			if !matchedAny {
				continue
			}
			sawAnyBindingForRel = true
			if !consistent || len(tup) != len(relParams) {
				continue
			}
			tk := tupleKey(relParams, tup)
			if !seenTuples[tk] {
				seenTuples[tk] = true
				tuples = append(tuples, tup)
			}
		}
		if !sawAnyBindingForRel {
			continue
		}
		if len(tuples) == 0 {
			return false, fmt.Sprintf("conflicting bound tag parameter values for %s", strings.Join(relParams, ", "))
		}
		sort.Slice(tuples, func(i, j int) bool {
			return tupleKey(relParams, tuples[i]) < tupleKey(relParams, tuples[j])
		})
		relations = append(relations, boundRelation{params: relParams, tuples: tuples})
	}
	if len(relations) == 0 {
		return true, ""
	}

	// Group relations into connected components over shared flow parameters.
	paramToRels := make(map[string][]int)
	for ri, rel := range relations {
		for _, p := range rel.params {
			paramToRels[p] = append(paramToRels[p], ri)
		}
	}
	visitedRel := make([]bool, len(relations))
	type compResult struct {
		params []string
		tuples []map[string]typedCandidate
	}
	var components []compResult
	for start := 0; start < len(relations); start++ {
		if visitedRel[start] {
			continue
		}
		visitedRel[start] = true
		q := []int{start}
		var compRels []int
		for head := 0; head < len(q); head++ {
			ri := q[head]
			compRels = append(compRels, ri)
			for _, p := range relations[ri].params {
				for _, nxt := range paramToRels[p] {
					if !visitedRel[nxt] {
						visitedRel[nxt] = true
						q = append(q, nxt)
					}
				}
			}
		}
		sort.Ints(compRels)

		curParams := append([]string(nil), relations[compRels[0]].params...)
		curTuples := relations[compRels[0]].tuples
		for _, ri := range compRels[1:] {
			nxt := relations[ri]
			mergedSet := make(map[string]bool, len(curParams)+len(nxt.params))
			for _, p := range curParams {
				mergedSet[p] = true
			}
			for _, p := range nxt.params {
				mergedSet[p] = true
			}
			mergedParams := mapKeysSorted(mergedSet)
			var shared []string
			for _, p := range curParams {
				for _, np := range nxt.params {
					if p == np {
						shared = append(shared, p)
						break
					}
				}
			}
			seenJoined := make(map[string]bool)
			var joined []map[string]typedCandidate
			for _, lt := range curTuples {
				for _, rt := range nxt.tuples {
					match := true
					for _, sp := range shared {
						if lt[sp].sortKey != rt[sp].sortKey {
							match = false
							break
						}
					}
					if !match {
						continue
					}
					mt := make(map[string]typedCandidate, len(mergedParams))
					for k, v := range lt {
						mt[k] = v
					}
					for k, v := range rt {
						mt[k] = v
					}
					tk := tupleKey(mergedParams, mt)
					if !seenJoined[tk] {
						seenJoined[tk] = true
						joined = append(joined, mt)
					}
				}
			}
			if len(joined) == 0 {
				return false, fmt.Sprintf("conflicting bound tag parameter values for %s", strings.Join(mergedParams, ", "))
			}
			sort.Slice(joined, func(i, j int) bool {
				return tupleKey(mergedParams, joined[i]) < tupleKey(mergedParams, joined[j])
			})
			curParams = mergedParams
			curTuples = joined
		}
		components = append(components, compResult{params: curParams, tuples: curTuples})
	}

	pinned := make(map[string]any)
	var pinnedTuples []map[string]any
	var anyOfGroups [][]any

	for _, comp := range components {
		multiValParams := 0
		for _, p := range comp.params {
			candMap := make(map[string]typedCandidate)
			for _, tup := range comp.tuples {
				c := tup[p]
				candMap[c.sortKey] = c
			}
			cands := make([]typedCandidate, 0, len(candMap))
			for _, c := range candMap {
				cands = append(cands, c)
			}
			sort.Slice(cands, func(i, j int) bool { return cands[i].sortKey < cands[j].sortKey })
			if len(cands) > 1 {
				multiValParams++
			}
			propMap, ok := props[p].(map[string]any)
			if !ok {
				continue
			}
			propCopy := cloneMap(propMap)
			delete(propCopy, "const")
			delete(propCopy, "enum")
			if len(cands) == 1 {
				propCopy["const"] = cands[0].value
				pinned[p] = cands[0].value
			} else {
				enumVals := make([]any, len(cands))
				for i, c := range cands {
					enumVals[i] = c.value
				}
				propCopy["enum"] = enumVals
				pinned[p] = enumVals
			}
			props[p] = propCopy
		}
		if multiValParams >= 2 {
			branches := make([]any, 0, len(comp.tuples))
			reqSlice := make([]string, len(comp.params))
			copy(reqSlice, comp.params)
			for _, tup := range comp.tuples {
				branchProps := make(map[string]any, len(comp.params))
				pt := make(map[string]any, len(comp.params))
				for _, p := range comp.params {
					branchProps[p] = map[string]any{"const": tup[p].value}
					pt[p] = tup[p].value
				}
				branches = append(branches, map[string]any{
					"properties": branchProps,
					"required":   reqSlice,
				})
				pinnedTuples = append(pinnedTuples, pt)
			}
			anyOfGroups = append(anyOfGroups, branches)
		}
	}

	if len(anyOfGroups) == 1 {
		entry.InputSchema["anyOf"] = anyOfGroups[0]
	} else if len(anyOfGroups) > 1 {
		allOf := make([]any, len(anyOfGroups))
		for i, grp := range anyOfGroups {
			allOf[i] = map[string]any{"anyOf": grp}
		}
		entry.InputSchema["allOf"] = allOf
	}
	if len(pinned) > 0 {
		entry.XProbatio.PinnedParams = pinned
	}
	if len(pinnedTuples) > 0 {
		entry.XProbatio.PinnedTuples = pinnedTuples
	}
	return true, ""
}

func parseBoundTagValue(raw string, t *types.Type) (any, string) {
	kind := types.KString
	if t != nil {
		base := t
		if base.Kind == types.KOption && base.Elem != nil {
			base = base.Elem
		}
		kind = base.PrimitiveKind()
	}
	switch kind {
	case types.KInt:
		if v, err := strconv.ParseInt(strings.TrimSpace(raw), 10, 64); err == nil {
			return v, fmt.Sprintf("i:%020d", uint64(v)^(1<<63))
		}
	case types.KFloat:
		if v, err := strconv.ParseFloat(strings.TrimSpace(raw), 64); err == nil {
			return v, fmt.Sprintf("f:%024.17g", v)
		}
	case types.KBool:
		if v, err := strconv.ParseBool(strings.TrimSpace(raw)); err == nil {
			return v, fmt.Sprintf("b:%t", v)
		}
	}
	return raw, "s:" + raw
}

func cloneToolEntry(e ToolSchemaEntry) ToolSchemaEntry {
	out := e
	out.InputSchema = cloneMap(e.InputSchema)
	out.XProbatio.Reads = append([]string(nil), e.XProbatio.Reads...)
	out.XProbatio.Writes = append([]string(nil), e.XProbatio.Writes...)
	out.XProbatio.Requires = append([]string(nil), e.XProbatio.Requires...)
	out.XProbatio.Consumes = append([]string(nil), e.XProbatio.Consumes...)
	out.XProbatio.Produces = append([]string(nil), e.XProbatio.Produces...)
	if len(e.XProbatio.TagProves) > 0 {
		out.XProbatio.TagProves = make(map[string]string, len(e.XProbatio.TagProves))
		for k, v := range e.XProbatio.TagProves {
			out.XProbatio.TagProves[k] = v
		}
	}
	if len(e.XProbatio.PinnedParams) > 0 {
		out.XProbatio.PinnedParams = cloneMap(e.XProbatio.PinnedParams)
	}
	if len(e.XProbatio.PinnedTuples) > 0 {
		pts := make([]map[string]any, len(e.XProbatio.PinnedTuples))
		for i, pt := range e.XProbatio.PinnedTuples {
			pts[i] = cloneMap(pt)
		}
		out.XProbatio.PinnedTuples = pts
	}
	return out
}

func cloneMap(m map[string]any) map[string]any {
	if m == nil {
		return nil
	}
	out := make(map[string]any, len(m))
	for k, v := range m {
		out[k] = cloneAny(v)
	}
	return out
}

func cloneAny(v any) any {
	switch x := v.(type) {
	case map[string]any:
		return cloneMap(x)
	case []any:
		if x == nil {
			return []any(nil)
		}
		cp := make([]any, len(x))
		for i := range x {
			cp[i] = cloneAny(x[i])
		}
		return cp
	case []string:
		if x == nil {
			return []string(nil)
		}
		cp := make([]string, len(x))
		copy(cp, x)
		return cp
	default:
		return v
	}
}
