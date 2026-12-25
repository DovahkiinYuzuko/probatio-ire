package checker

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"testing"

	"probatio-ire/internal/interval"
)

type leanIVJSON struct {
	Bottom bool   `json:"bottom"`
	Lo     string `json:"lo,omitempty"`
	Hi     string `json:"hi,omitempty"`
}

type leanValJSON struct {
	Var int        `json:"var"`
	IV  leanIVJSON `json:"iv"`
}

type leanDiffJSON struct {
	X int    `json:"x"`
	Y int    `json:"y"`
	C string `json:"c"`
}

type leanEnvJSON struct {
	Unreachable bool           `json:"unreachable"`
	Vals        []leanValJSON  `json:"vals"`
	Diffs       []leanDiffJSON `json:"diffs"`
}

type leanDBMReq struct {
	Cmd        string        `json:"cmd"`
	Op         string        `json:"op"`
	Env        leanEnvJSON   `json:"env"`
	Other      *leanEnvJSON  `json:"other,omitempty"`
	X          int           `json:"x,omitempty"`
	Y          int           `json:"y,omitempty"`
	C          string        `json:"c,omitempty"`
	MaxEntries int           `json:"max_entries,omitempty"`
	Cmp        string        `json:"cmp,omitempty"`
	Thresholds []string      `json:"thresholds,omitempty"`
	DeclBounds []leanValJSON `json:"decl_bounds,omitempty"`
}

type leanDBMResp struct {
	OK     bool        `json:"ok"`
	Error  string      `json:"error,omitempty"`
	Env    leanEnvJSON `json:"env"`
	Subset bool        `json:"subset"`
}

func envToLeanJSON(e *ivEnv) leanEnvJSON {
	if e == nil || e.unreachable {
		return leanEnvJSON{Unreachable: true, Vals: []leanValJSON{}, Diffs: []leanDiffJSON{}}
	}
	vKeys := make([]int, 0, len(e.vals))
	for k := range e.vals {
		vKeys = append(vKeys, k)
	}
	sort.Ints(vKeys)
	vals := make([]leanValJSON, 0, len(vKeys))
	for _, k := range vKeys {
		iv := e.vals[k]
		if iv.Bottom {
			vals = append(vals, leanValJSON{Var: k, IV: leanIVJSON{Bottom: true}})
		} else {
			vals = append(vals, leanValJSON{Var: k, IV: leanIVJSON{Bottom: false, Lo: iv.Lo.String(), Hi: iv.Hi.String()}})
		}
	}
	dKeys := make([]diffKey, 0, len(e.diffs))
	for k := range e.diffs {
		dKeys = append(dKeys, k)
	}
	sort.Slice(dKeys, func(i, j int) bool {
		if dKeys[i].x != dKeys[j].x {
			return dKeys[i].x < dKeys[j].x
		}
		return dKeys[i].y < dKeys[j].y
	})
	diffs := make([]leanDiffJSON, 0, len(dKeys))
	for _, k := range dKeys {
		diffs = append(diffs, leanDiffJSON{X: k.x, Y: k.y, C: e.diffs[k].String()})
	}
	return leanEnvJSON{Unreachable: false, Vals: vals, Diffs: diffs}
}

func leanJSONToEnv(t *testing.T, j leanEnvJSON) *ivEnv {
	t.Helper()
	if j.Unreachable {
		return botIVEnv()
	}
	e := newIVEnv()
	for _, v := range j.Vals {
		if v.IV.Bottom {
			e.vals[v.Var] = interval.Bot()
			continue
		}
		lo, ok1 := new(big.Int).SetString(v.IV.Lo, 10)
		hi, ok2 := new(big.Int).SetString(v.IV.Hi, 10)
		if !ok1 || !ok2 {
			t.Fatalf("invalid interval bounds from lean: %+v", v.IV)
		}
		e.vals[v.Var] = interval.BigRange(lo, hi)
	}
	for _, d := range j.Diffs {
		c, ok := new(big.Int).SetString(d.C, 10)
		if !ok {
			t.Fatalf("invalid diff bound from lean: %+v", d)
		}
		e.diffs[diffKey{x: d.X, y: d.Y}] = c
	}
	return e
}

func locateCheckerLeanKernel(t *testing.T) string {
	t.Helper()
	if env := strings.TrimSpace(os.Getenv("PROBATIO_LEAN_KERNEL")); env != "" {
		if _, err := os.Stat(env); err == nil {
			return env
		}
		if os.Getenv("PROBATIO_REQUIRE_LEAN") == "1" {
			t.Fatalf("PROBATIO_LEAN_KERNEL=%q does not exist", env)
		}
	}
	exe := "probatio-lean-kernel"
	if runtime.GOOS == "windows" {
		exe += ".exe"
	}
	cand := filepath.Join("..", "..", "formal", "lean", ".lake", "build", "bin", exe)
	if _, err := os.Stat(cand); err == nil {
		abs, err := filepath.Abs(cand)
		if err != nil {
			t.Fatalf("abs path %s: %v", cand, err)
		}
		return abs
	}
	if os.Getenv("PROBATIO_REQUIRE_LEAN") == "1" {
		t.Fatalf("probatio-lean-kernel not found at %s (PROBATIO_REQUIRE_LEAN=1)", cand)
	}
	t.Skipf("probatio-lean-kernel not built at %s", cand)
	return ""
}

func runDBMLeanBatch(t *testing.T, kernelPath string, reqs []leanDBMReq) []leanDBMResp {
	t.Helper()
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	for _, r := range reqs {
		if err := enc.Encode(r); err != nil {
			t.Fatalf("encode dbm req: %v", err)
		}
	}
	cmd := exec.Command(kernelPath, "--jsonl")
	cmd.Stdin = &buf
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		t.Fatalf("probatio-lean-kernel failed: %v\nstderr: %s", err, stderr.String())
	}
	var out []leanDBMResp
	sc := bufio.NewScanner(&stdout)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var r leanDBMResp
		if err := json.Unmarshal([]byte(line), &r); err != nil {
			t.Fatalf("decode dbm resp %q: %v", line, err)
		}
		if !r.OK {
			t.Fatalf("lean kernel dbm error: %s", r.Error)
		}
		out = append(out, r)
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("scan dbm stdout: %v", err)
	}
	if len(out) != len(reqs) {
		t.Fatalf("dbm resp count mismatch: got %d want %d", len(out), len(reqs))
	}
	return out
}

func randomIVEnv(rng *rand.Rand) *ivEnv {
	if rng.Intn(15) == 0 {
		return botIVEnv()
	}
	e := newIVEnv()
	nVars := rng.Intn(5) + 1
	for v := 1; v <= nVars; v++ {
		if rng.Intn(4) == 0 {
			continue
		}
		a := int64(rng.Intn(41) - 20)
		b := int64(rng.Intn(41) - 20)
		if a > b {
			a, b = b, a
		}
		e.vals[v] = interval.Range(a, b)
	}
	nDiffs := rng.Intn(6)
	for i := 0; i < nDiffs; i++ {
		x := rng.Intn(nVars) + 1
		y := rng.Intn(nVars) + 1
		if x == y {
			continue
		}
		c := big.NewInt(int64(rng.Intn(41) - 10))
		e.addDiffWithClosure(x, y, c)
		if e.unreachable {
			return botIVEnv()
		}
	}
	return e
}

func satisfiesIVEnv(e *ivEnv, sigma map[int]int64) bool {
	if e.unreachable {
		return false
	}
	for v, iv := range e.vals {
		if !iv.ContainsInt64(sigma[v]) {
			return false
		}
	}
	for dk, c := range e.diffs {
		diff := new(big.Int).Sub(big.NewInt(sigma[dk.x]), big.NewInt(sigma[dk.y]))
		if diff.Cmp(c) > 0 {
			return false
		}
	}
	return true
}

func TestDBMLeanDRT(t *testing.T) {
	kernelPath := locateCheckerLeanKernel(t)
	rng := rand.New(rand.NewSource(0x14D814D8))

	var reqs []leanDBMReq
	type meta struct {
		kind    string
		goEnv   *ivEnv
		goSub   bool
		baseEnv *ivEnv
		x, y    int
		c       *big.Int
		desc    string
	}
	var metas []meta

	for i := 0; i < 300; i++ {
		a := randomIVEnv(rng)
		b := randomIVEnv(rng)
		bJSON := envToLeanJSON(b)

		// subset
		reqs = append(reqs, leanDBMReq{Cmd: "dbm", Op: "subset", Env: envToLeanJSON(a), Other: &bJSON})
		metas = append(metas, meta{kind: "subset", goSub: a.subsetOf(b), desc: fmt.Sprintf("subset#%d", i)})

		// join
		reqs = append(reqs, leanDBMReq{Cmd: "dbm", Op: "join", Env: envToLeanJSON(a), Other: &bJSON})
		metas = append(metas, meta{kind: "eq", goEnv: joinIVEnv(a, b), desc: fmt.Sprintf("join#%d", i)})

		// widen (with sorted int64 thresholds)
		ts := []*big.Int{big.NewInt(-10), big.NewInt(0), big.NewInt(10)}
		tsStr := []string{"-10", "0", "10"}
		declBounds := map[int]interval.Interval{1: interval.Range(math.MinInt64, math.MaxInt64)}
		declJSON := []leanValJSON{{Var: 1, IV: leanIVJSON{Lo: fmt.Sprintf("%d", int64(math.MinInt64)), Hi: fmt.Sprintf("%d", int64(math.MaxInt64))}}}
		reqs = append(reqs, leanDBMReq{
			Cmd: "dbm", Op: "widen",
			Env: envToLeanJSON(a), Other: &bJSON,
			Thresholds: tsStr, DeclBounds: declJSON,
		})
		metas = append(metas, meta{kind: "eq", goEnv: widenIVEnv(a, b, ts, declBounds), desc: fmt.Sprintf("widen#%d", i)})

		// add_diff_closure (full 64-entry cap matching production)
		base := a.clone()
		x := rng.Intn(5) + 1
		y := rng.Intn(5) + 1
		c := big.NewInt(int64(rng.Intn(31) - 10))
		goCl := a.clone()
		goCl.addDiffWithClosure(x, y, c)
		reqs = append(reqs, leanDBMReq{
			Cmd: "dbm", Op: "add_diff_closure",
			Env: envToLeanJSON(a), X: x, Y: y, C: c.String(), MaxEntries: maxDiffClosureEntries,
		})
		metas = append(metas, meta{kind: "closure", goEnv: goCl, baseEnv: base, x: x, y: y, c: c, desc: fmt.Sprintf("closure#%d", i)})
	}

	// Add dense graph cases (nVars=12, edges > maxDiffClosureEntries=64) to exercise truncation path.
	for i := 0; i < 40; i++ {
		e := newIVEnv()
		nVars := 12
		for x := 1; x <= nVars; x++ {
			for y := 1; y <= nVars; y++ {
				if x != y && rng.Intn(2) == 0 {
					e.addDiff(x, y, big.NewInt(int64(rng.Intn(30)+5)))
				}
			}
		}
		if e.unreachable {
			continue
		}
		base := e.clone()
		x := rng.Intn(nVars) + 1
		y := rng.Intn(nVars) + 1
		if x == y {
			continue
		}
		c := big.NewInt(int64(rng.Intn(10) + 1))
		goCl := e.clone()
		goCl.addDiffWithClosure(x, y, c)
		reqs = append(reqs, leanDBMReq{
			Cmd: "dbm", Op: "add_diff_closure",
			Env: envToLeanJSON(e), X: x, Y: y, C: c.String(), MaxEntries: maxDiffClosureEntries,
		})
		metas = append(metas, meta{kind: "closure_truncated", goEnv: goCl, baseEnv: base, x: x, y: y, c: c, desc: fmt.Sprintf("dense_closure#%d", i)})
	}

	resps := runDBMLeanBatch(t, kernelPath, reqs)
	for i, m := range metas {
		r := resps[i]
		switch m.kind {
		case "subset":
			if r.Subset != m.goSub {
				t.Errorf("%s mismatch: go=%v lean=%v", m.desc, m.goSub, r.Subset)
			}
		case "eq":
			leanE := leanJSONToEnv(t, r.Env)
			if !leanE.equal(m.goEnv) {
				t.Errorf("%s mismatch: go=%+v lean=%+v", m.desc, m.goEnv, leanE)
			}
		case "closure", "closure_truncated":
			leanE := leanJSONToEnv(t, r.Env)
			if leanE.unreachable != m.goEnv.unreachable {
				t.Errorf("%s reachability mismatch: go=%v lean=%v", m.desc, m.goEnv.unreachable, leanE.unreachable)
				continue
			}
			if m.kind == "closure" && !leanE.equal(m.goEnv) {
				t.Errorf("%s mismatch: go=%+v lean=%+v", m.desc, m.goEnv, leanE)
			}
			if m.kind == "closure_truncated" && len(m.baseEnv.diffs) >= maxDiffClosureEntries {
				// Direct edge (x, y) may add at most 1 edge; derived edges must stay capped.
				if len(leanE.diffs) > len(m.baseEnv.diffs)+1 {
					t.Errorf("%s exceeded derived edge cap: base=%d lean=%d", m.desc, len(m.baseEnv.diffs), len(leanE.diffs))
				}
				if len(m.goEnv.diffs) > len(m.baseEnv.diffs)+1 {
					t.Errorf("%s go exceeded derived edge cap: base=%d go=%d", m.desc, len(m.baseEnv.diffs), len(m.goEnv.diffs))
				}
			}
			// Sample concrete states verifying soundness of both outputs.
			for s := 0; s < 10; s++ {
				sigma := make(map[int]int64, 12)
				for v := 1; v <= 12; v++ {
					sigma[v] = int64(rng.Intn(41) - 20)
				}
				if satisfiesIVEnv(m.baseEnv, sigma) && new(big.Int).Sub(big.NewInt(sigma[m.x]), big.NewInt(sigma[m.y])).Cmp(m.c) <= 0 {
					if !satisfiesIVEnv(m.goEnv, sigma) || !satisfiesIVEnv(leanE, sigma) {
						t.Errorf("%s unsound on sigma=%v", m.desc, sigma)
					}
				}
			}
		}
	}
	t.Logf("Verified %d DBM DRT cases against Lean 4 probatio-lean-kernel", len(metas))
}
