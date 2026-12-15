package manifest

import (
	"bytes"
	"encoding/json"
	"fmt"
	"sort"
	"strings"
)

// DAGNode is a typed vertex in the capability and proof-tag dependency graph.
type DAGNode struct {
	ID    string `json:"id"`
	Kind  string `json:"kind"` // "schema", "flow", or "tag"
	Label string `json:"label"`
}

// DAGEdge is a directed relationship between schemas, flows, and proof tags.
type DAGEdge struct {
	From  string `json:"from"`
	To    string `json:"to"`
	Kind  string `json:"kind"` // "reads", "writes", "requires", "consumes", "produces", "invalidates"
	Label string `json:"label,omitempty"`
}

// DAG is the deterministic dependency graph built from a Manifest.
// Cycles records directed cycles within the proof-tag prerequisite/production
// subgraph (requires, consumes, produces).
type DAG struct {
	Version   int        `json:"version"`
	Nodes     []DAGNode  `json:"nodes"`
	Edges     []DAGEdge  `json:"edges"`
	HasCycles bool       `json:"has_cycles"`
	Cycles    [][]string `json:"cycles"`
}

// BuildDAG constructs a deterministic directed graph of schemas, flows, and tags,
// including write-induced tag invalidation edges and tag-dependency cycle detection.
func BuildDAG(m *Manifest) DAG {
	nodeMap := make(map[string]DAGNode)
	addNode := func(kind, name string) string {
		id := kind + ":" + name
		if _, ok := nodeMap[id]; !ok {
			nodeMap[id] = DAGNode{ID: id, Kind: kind, Label: name}
		}
		return id
	}

	for _, sc := range m.Schemas {
		addNode("schema", sc.Name)
	}
	for _, t := range m.Tags {
		addNode("tag", tagBaseName(t))
	}

	producerReads := make(map[string][]string)
	for _, fn := range m.Funcs {
		if fn.Kind != "flow" {
			continue
		}
		for _, p := range fn.Produces {
			b := tagBaseName(p)
			producerReads[b] = append(producerReads[b], fn.Reads...)
		}
	}

	edgeSet := make(map[DAGEdge]bool)
	addEdge := func(from, to, kind, label string) {
		edgeSet[DAGEdge{From: from, To: to, Kind: kind, Label: label}] = true
	}

	for _, fn := range m.Funcs {
		if fn.Kind != "flow" {
			continue
		}
		fid := addNode("flow", fn.Name)
		producesBase := make(map[string]bool, len(fn.Produces))
		for _, p := range fn.Produces {
			b := tagBaseName(p)
			producesBase[b] = true
			tid := addNode("tag", b)
			addEdge(fid, tid, "produces", p)
		}
		for _, r := range fn.Requires {
			tid := addNode("tag", tagBaseName(r))
			addEdge(tid, fid, "requires", r)
		}
		for _, c := range fn.Consumes {
			tid := addNode("tag", tagBaseName(c))
			addEdge(tid, fid, "consumes", c)
		}
		for _, r := range fn.Reads {
			sid := addNode("schema", capSchema(r))
			addEdge(sid, fid, "reads", r)
		}
		for _, w := range fn.Writes {
			sid := addNode("schema", capSchema(w))
			addEdge(fid, sid, "writes", w)
			for tb, rds := range producerReads {
				if producesBase[tb] {
					continue
				}
				if capOverlapsAny(w, rds) {
					tid := addNode("tag", tb)
					addEdge(fid, tid, "invalidates", w)
				}
			}
		}
	}

	nodes := make([]DAGNode, 0, len(nodeMap))
	for _, n := range nodeMap {
		nodes = append(nodes, n)
	}
	sort.Slice(nodes, func(i, j int) bool {
		if nodes[i].Kind != nodes[j].Kind {
			return dagKindOrder(nodes[i].Kind) < dagKindOrder(nodes[j].Kind)
		}
		return nodes[i].ID < nodes[j].ID
	})

	edges := make([]DAGEdge, 0, len(edgeSet))
	for e := range edgeSet {
		edges = append(edges, e)
	}
	sort.Slice(edges, func(i, j int) bool {
		if edges[i].From != edges[j].From {
			return edges[i].From < edges[j].From
		}
		if edges[i].To != edges[j].To {
			return edges[i].To < edges[j].To
		}
		if edges[i].Kind != edges[j].Kind {
			return edges[i].Kind < edges[j].Kind
		}
		return edges[i].Label < edges[j].Label
	})

	cycles := detectTagCycles(nodes, edges)
	if cycles == nil {
		cycles = [][]string{}
	}
	return DAG{
		Version:   1,
		Nodes:     nodes,
		Edges:     edges,
		HasCycles: len(cycles) > 0,
		Cycles:    cycles,
	}
}

func dagKindOrder(k string) int {
	switch k {
	case "schema":
		return 0
	case "flow":
		return 1
	case "tag":
		return 2
	default:
		return 3
	}
}

func capOverlapsAny(writeCap string, readCaps []string) bool {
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

// detectTagCycles performs deterministic 3-color DFS over the tag prerequisite/production
// edges (requires, consumes, produces) to identify circular proof dependencies.
func detectTagCycles(nodes []DAGNode, edges []DAGEdge) [][]string {
	adj := make(map[string][]string)
	seenAdj := make(map[string]map[string]bool)
	for _, e := range edges {
		if e.Kind != "requires" && e.Kind != "consumes" && e.Kind != "produces" {
			continue
		}
		if seenAdj[e.From] == nil {
			seenAdj[e.From] = make(map[string]bool)
		}
		if !seenAdj[e.From][e.To] {
			seenAdj[e.From][e.To] = true
			adj[e.From] = append(adj[e.From], e.To)
		}
	}
	for k := range adj {
		sort.Strings(adj[k])
	}

	var ids []string
	for _, n := range nodes {
		if n.Kind == "flow" || n.Kind == "tag" {
			ids = append(ids, n.ID)
		}
	}
	sort.Strings(ids)

	color := make(map[string]int, len(ids)) // 0=white, 1=gray, 2=black
	var stack []string
	stackIdx := make(map[string]int)
	cycleMap := make(map[string][]string)

	var dfs func(u string)
	dfs = func(u string) {
		color[u] = 1
		stackIdx[u] = len(stack)
		stack = append(stack, u)
		for _, v := range adj[u] {
			switch color[v] {
			case 0:
				dfs(v)
			case 1:
				raw := append([]string(nil), stack[stackIdx[v]:]...)
				norm := canonicalizeCycle(raw)
				key := strings.Join(norm, "->")
				cycleMap[key] = norm
			}
		}
		stack = stack[:len(stack)-1]
		delete(stackIdx, u)
		color[u] = 2
	}

	for _, id := range ids {
		if color[id] == 0 {
			dfs(id)
		}
	}
	keys := make([]string, 0, len(cycleMap))
	for k := range cycleMap {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([][]string, 0, len(keys))
	for _, k := range keys {
		out = append(out, cycleMap[k])
	}
	return out
}

func canonicalizeCycle(ring []string) []string {
	if len(ring) == 0 {
		return nil
	}
	minIdx := 0
	for i := 1; i < len(ring); i++ {
		if ring[i] < ring[minIdx] {
			minIdx = i
		}
	}
	out := make([]string, 0, len(ring)+1)
	for i := 0; i < len(ring); i++ {
		out = append(out, ring[(minIdx+i)%len(ring)])
	}
	out = append(out, ring[minIdx])
	return out
}

// FormatDAGMermaid renders a DAG as a Mermaid flowchart LR diagram.
func FormatDAGMermaid(d DAG) string {
	var b strings.Builder
	b.WriteString("flowchart LR\n")
	for _, c := range d.Cycles {
		fmt.Fprintf(&b, "  %%%% cycle: %s\n", strings.Join(c, " -> "))
	}
	idMap := make(map[string]string, len(d.Nodes))
	for _, n := range d.Nodes {
		mid := sanitizeID(n.Kind + "_" + n.Label)
		idMap[n.ID] = mid
		lbl := escMermaid(n.Label)
		switch n.Kind {
		case "schema":
			fmt.Fprintf(&b, "  %s[(\"%s\")]\n", mid, lbl)
		case "tag":
			fmt.Fprintf(&b, "  %s([\"%s\"])\n", mid, lbl)
		default:
			fmt.Fprintf(&b, "  %s[\"%s\"]\n", mid, lbl)
		}
	}
	for _, e := range d.Edges {
		from := idMap[e.From]
		to := idMap[e.To]
		lbl := e.Kind
		if e.Label != "" {
			lbl = e.Kind + ": " + e.Label
		}
		lbl = escMermaid(lbl)
		switch e.Kind {
		case "invalidates":
			fmt.Fprintf(&b, "  %s -. \"%s\" .-> %s\n", from, lbl, to)
		case "consumes":
			fmt.Fprintf(&b, "  %s ==> \"%s\" ==> %s\n", from, lbl, to)
		default:
			fmt.Fprintf(&b, "  %s -- \"%s\" --> %s\n", from, lbl, to)
		}
	}
	return b.String()
}

// FormatDAGJSON renders a DAG as indented deterministic JSON.
func FormatDAGJSON(d DAG) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(d); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}
