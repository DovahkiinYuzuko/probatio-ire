package prove

import (
	"fmt"
	"math/rand"
	"reflect"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func TestComputeEntryReachabilitySCCMatchesNaiveBFS(t *testing.T) {
	rng := rand.New(rand.NewSource(12345))
	cases := []struct {
		name      string
		n         int
		wordWidth int
		edgeProb  float64
		truncProb float64
		needProb  float64
	}{
		{"small_dense_1word", 12, 1, 0.25, 0.10, 0.20},
		{"medium_sparse_2words", 45, 2, 0.08, 0.05, 0.15},
		{"cycles_and_disconnected_3words", 60, 3, 0.05, 0.04, 0.12},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for trial := 0; trial < 20; trial++ {
				adj := make([][]int, tc.n)
				localTrunc := make([]bool, tc.n)
				localNeed := make([]uint64, tc.n*tc.wordWidth)
				hasLocalGated := make([]bool, tc.n)
				for u := 0; u < tc.n; u++ {
					if rng.Float64() < tc.truncProb {
						localTrunc[u] = true
					}
					if rng.Float64() < tc.needProb {
						hasLocalGated[u] = true
						for w := 0; w < tc.wordWidth; w++ {
							localNeed[u*tc.wordWidth+w] = rng.Uint64() & 0x0f0f0f0f
						}
					}
					for v := 0; v < tc.n; v++ {
						if u == v {
							continue // entryNext never adds self-loops (nk != cur.state)
						}
						if rng.Float64() < tc.edgeProb {
							adj[u] = append(adj[u], v)
						}
					}
				}

				compID, compTrunc, compNeed := computeEntryReachabilitySCC(tc.n, tc.wordWidth, adj, localTrunc, localNeed)

				// Compare against naive BFS for every candidate state where localTrunc==false and !hasLocalGated.
				for u := 0; u < tc.n; u++ {
					if localTrunc[u] || hasLocalGated[u] {
						continue
					}
					// Naive BFS from u (checking all nxt reachable in >=1 steps)
					vis := make([]bool, tc.n)
					vis[u] = true
					q := []int{u}
					wantTrunc := false
					wantNeed := make([]uint64, tc.wordWidth)
					for head := 0; head < len(q); head++ {
						cur := q[head]
						for _, nxt := range adj[cur] {
							if localTrunc[nxt] {
								wantTrunc = true
							}
							for w := 0; w < tc.wordWidth; w++ {
								wantNeed[w] |= localNeed[nxt*tc.wordWidth+w]
							}
							if !vis[nxt] {
								vis[nxt] = true
								q = append(q, nxt)
							}
						}
					}
					c := compID[u]
					if compTrunc[c] != wantTrunc {
						t.Fatalf("trial %d node %d: trunc got %v, want %v", trial, u, compTrunc[c], wantTrunc)
					}
					gotNeed := compNeed[c*tc.wordWidth : (c+1)*tc.wordWidth]
					if !reflect.DeepEqual(gotNeed, wantNeed) {
						t.Fatalf("trial %d node %d: need mask mismatch\ngot:  %x\nwant: %x", trial, u, gotNeed, wantNeed)
					}
				}
			}
		})
	}
}

func TestSynthesizeMultiWordTagsAndInvalidatesOrder(t *testing.T) {
	// Generate 70 tags (> 64 bits => 2 uint64 words in tagCodec) plus a schema
	// invalidation step to verify bitset synthesis and Invalidates ordering.
	var sb strings.Builder
	sb.WriteString("schema S @ \"s.json\" {\n  a: int\n  b: int\n}\n")
	for i := 0; i < 70; i++ {
		fmt.Fprintf(&sb, "tag T%02d\n", i)
	}
	sb.WriteString(`
flow step0() -> Result<Unit, Error>
  read S.a
  produces T00
{
  let _ = S.a.get()?
  return Ok(unit())
}

flow step1() -> Result<Unit, Error>
  read S.b
  requires T00
  produces T68
{
  let _ = S.b.get()?
  return Ok(unit())
}

flow step2() -> Result<Unit, Error>
  consumes T68
  write S.a
  produces T69
{
  emit S.a.set(1)
  return Ok(unit())
}
`)

	f, pdiags := parser.ParseSource("synth_70.ire", sb.String())
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %+v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %+v", cdiags)
	}

	res := Synthesize(cp, "T69", nil, Options{MaxSteps: 16, MaxStates: 1000})
	if !res.Reachable || len(res.Steps) != 3 {
		t.Fatalf("expected 3-step reachable plan for T69, got %+v", res)
	}
	if res.Steps[0].Flow != "step0" || res.Steps[1].Flow != "step1" || res.Steps[2].Flow != "step2" {
		t.Fatalf("unexpected step order: %+v", res.Steps)
	}
	// step2 consumes T68 and writes S.a, which invalidates T00 (reads S.a) but must NOT list consumed T68.
	if !reflect.DeepEqual(res.Steps[2].Invalidates, []string{"T00"}) {
		t.Fatalf("expected Invalidates=[T00], got %v", res.Steps[2].Invalidates)
	}
	if !reflect.DeepEqual(res.Steps[2].AfterTags, []string{"T69"}) {
		t.Fatalf("expected AfterTags=[T69], got %v", res.Steps[2].AfterTags)
	}
}
