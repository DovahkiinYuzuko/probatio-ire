package interval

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
	"strings"
	"testing"
)

type leanIntervalJSON struct {
	Bottom bool   `json:"bottom"`
	Lo     string `json:"lo,omitempty"`
	Hi     string `json:"hi,omitempty"`
}

func toLeanInterval(iv Interval) leanIntervalJSON {
	if iv.Bottom {
		return leanIntervalJSON{Bottom: true}
	}
	return leanIntervalJSON{Bottom: false, Lo: iv.Lo.String(), Hi: iv.Hi.String()}
}

func fromLeanInterval(t *testing.T, j leanIntervalJSON) Interval {
	t.Helper()
	if j.Bottom {
		return Bot()
	}
	lo, ok := new(big.Int).SetString(j.Lo, 10)
	if !ok {
		t.Fatalf("invalid lo integer from lean: %q", j.Lo)
	}
	hi, ok := new(big.Int).SetString(j.Hi, 10)
	if !ok {
		t.Fatalf("invalid hi integer from lean: %q", j.Hi)
	}
	return BigRange(lo, hi)
}

type leanIntervalReq struct {
	Cmd        string           `json:"cmd"`
	Op         string           `json:"op"`
	A          leanIntervalJSON `json:"a"`
	B          leanIntervalJSON `json:"b,omitempty"`
	Cmp        string           `json:"cmp,omitempty"`
	Thresholds []string         `json:"thresholds,omitempty"`
}

type leanIntervalResp struct {
	OK     bool             `json:"ok"`
	Error  string           `json:"error,omitempty"`
	Res    leanIntervalJSON `json:"res"`
	Status string           `json:"status"`
	TrueL  leanIntervalJSON `json:"true_l"`
	TrueR  leanIntervalJSON `json:"true_r"`
	FalseL leanIntervalJSON `json:"false_l"`
	FalseR leanIntervalJSON `json:"false_r"`
}

func locateLeanKernel(t *testing.T) string {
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
	t.Skipf("probatio-lean-kernel not built at %s; run `lake build probatio-lean-kernel` in formal/lean", cand)
	return ""
}

func runLeanKernelBatch(t *testing.T, kernelPath string, reqs []leanIntervalReq) []leanIntervalResp {
	t.Helper()
	var inBuf bytes.Buffer
	enc := json.NewEncoder(&inBuf)
	for _, r := range reqs {
		if err := enc.Encode(r); err != nil {
			t.Fatalf("encode request: %v", err)
		}
	}
	cmd := exec.Command(kernelPath, "--jsonl")
	cmd.Stdin = &inBuf
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		t.Fatalf("probatio-lean-kernel failed: %v\nstderr: %s", err, stderr.String())
	}
	resps := make([]leanIntervalResp, 0, len(reqs))
	sc := bufio.NewScanner(&stdout)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var resp leanIntervalResp
		if err := json.Unmarshal([]byte(line), &resp); err != nil {
			t.Fatalf("decode lean response %q: %v", line, err)
		}
		if !resp.OK {
			t.Fatalf("lean kernel error: %s", resp.Error)
		}
		resps = append(resps, resp)
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("scan lean stdout: %v", err)
	}
	if len(resps) != len(reqs) {
		t.Fatalf("lean response count mismatch: got %d, want %d\nstderr: %s", len(resps), len(reqs), stderr.String())
	}
	return resps
}

func randEndpoint(rng *rand.Rand) *big.Int {
	specials := []*big.Int{
		big.NewInt(math.MinInt64),
		big.NewInt(math.MinInt64 + 1),
		big.NewInt(math.MinInt64 + 2),
		big.NewInt(-100),
		big.NewInt(-10),
		big.NewInt(-3),
		big.NewInt(-2),
		big.NewInt(-1),
		big.NewInt(0),
		big.NewInt(1),
		big.NewInt(2),
		big.NewInt(3),
		big.NewInt(10),
		big.NewInt(100),
		big.NewInt(math.MaxInt64 - 2),
		big.NewInt(math.MaxInt64 - 1),
		big.NewInt(math.MaxInt64),
		new(big.Int).Sub(big.NewInt(math.MinInt64), big.NewInt(1)),
		new(big.Int).Add(big.NewInt(math.MaxInt64), big.NewInt(1)),
	}
	switch rng.Intn(10) {
	case 0, 1, 2, 3:
		return new(big.Int).Set(specials[rng.Intn(len(specials))])
	case 4, 5:
		return big.NewInt(int64(rng.Intn(201) - 100))
	case 6, 7:
		return big.NewInt(int64(rng.Uint64()))
	default:
		// Wide arbitrary-precision integer outside int64.
		x := new(big.Int).Lsh(big.NewInt(1), uint(60+rng.Intn(12)))
		if rng.Intn(2) == 0 {
			x.Neg(x)
		}
		x.Add(x, big.NewInt(int64(rng.Intn(1000)-500)))
		return x
	}
}

func randInterval(rng *rand.Rand) Interval {
	if rng.Intn(20) == 0 {
		return Bot()
	}
	a := randEndpoint(rng)
	b := randEndpoint(rng)
	if a.Cmp(b) > 0 {
		a, b = b, a
	}
	return BigRange(a, b)
}

func randInt64Interval(rng *rand.Rand) Interval {
	if rng.Intn(20) == 0 {
		return Bot()
	}
	for {
		a := randEndpoint(rng)
		b := randEndpoint(rng)
		if !a.IsInt64() || !b.IsInt64() {
			continue
		}
		if a.Cmp(b) > 0 {
			a, b = b, a
		}
		return BigRange(a, b)
	}
}

func TestIntervalLeanDRT(t *testing.T) {
	kernelPath := locateLeanKernel(t)
	rng := rand.New(rand.NewSource(0x20261226))

	type drtCase struct {
		req      leanIntervalReq
		desc     string
		wantRes  Interval
		wantStat OpStatus
		hasStat  bool
		isCmp    bool
		wantTL   Interval
		wantTR   Interval
		wantFL   Interval
		wantFR   Interval
	}

	var cases []drtCase
	addArith := func(op string, a, b Interval, got Interval, st OpStatus) {
		cases = append(cases, drtCase{
			req: leanIntervalReq{
				Cmd: "interval",
				Op:  op,
				A:   toLeanInterval(a),
				B:   toLeanInterval(b),
			},
			desc:     fmt.Sprintf("%s(%s, %s)", op, a, b),
			wantRes:  got,
			wantStat: st,
			hasStat:  true,
		})
	}

	// Deterministic corner matrix covering int64 fast path and big.Int slow path.
	corners := []Interval{
		Bot(),
		Const(math.MinInt64),
		Range(math.MinInt64, math.MinInt64+1),
		Range(math.MinInt64, -1),
		Range(math.MinInt64, 0),
		Range(math.MinInt64, math.MaxInt64),
		Const(-2),
		Const(-1),
		Range(-2, 0),
		Range(-2, 2),
		Const(0),
		Range(0, 1),
		Const(1),
		Const(2),
		Range(1, math.MaxInt64),
		Const(math.MaxInt64),
		BigRange(new(big.Int).Sub(big.NewInt(math.MinInt64), big.NewInt(1)), big.NewInt(math.MinInt64)),
		BigRange(big.NewInt(math.MaxInt64), new(big.Int).Add(big.NewInt(math.MaxInt64), big.NewInt(1))),
	}
	for _, a := range corners {
		iv, st := Neg(a)
		cases = append(cases, drtCase{
			req:      leanIntervalReq{Cmd: "interval", Op: "neg", A: toLeanInterval(a)},
			desc:     fmt.Sprintf("neg(%s)", a),
			wantRes:  iv,
			wantStat: st,
			hasStat:  true,
		})
		for _, b := range corners {
			iv, st = Add(a, b)
			addArith("add", a, b, iv, st)
			iv, st = Sub(a, b)
			addArith("sub", a, b, iv, st)
			iv, st = Mul(a, b)
			addArith("mul", a, b, iv, st)
			iv, st = Div(a, b)
			addArith("div", a, b, iv, st)
			iv, st = Mod(a, b)
			addArith("mod", a, b, iv, st)
		}
	}

	// Randomized DRT (AWS Cedar style).
	cmpOps := []string{"==", "!=", "<", "<=", ">", ">="}
	for i := 0; i < 600; i++ {
		a := randInterval(rng)
		b := randInterval(rng)
		iv, st := Neg(a)
		cases = append(cases, drtCase{
			req:      leanIntervalReq{Cmd: "interval", Op: "neg", A: toLeanInterval(a)},
			desc:     fmt.Sprintf("rand#%d neg(%s)", i, a),
			wantRes:  iv,
			wantStat: st,
			hasStat:  true,
		})
		iv, st = Add(a, b)
		addArith("add", a, b, iv, st)
		iv, st = Sub(a, b)
		addArith("sub", a, b, iv, st)
		iv, st = Mul(a, b)
		addArith("mul", a, b, iv, st)
		iv, st = Div(a, b)
		addArith("div", a, b, iv, st)
		iv, st = Mod(a, b)
		addArith("mod", a, b, iv, st)

		cases = append(cases, drtCase{
			req:     leanIntervalReq{Cmd: "interval", Op: "join", A: toLeanInterval(a), B: toLeanInterval(b)},
			desc:    fmt.Sprintf("rand#%d join(%s, %s)", i, a, b),
			wantRes: Join(a, b),
		})
		cases = append(cases, drtCase{
			req:     leanIntervalReq{Cmd: "interval", Op: "meet", A: toLeanInterval(a), B: toLeanInterval(b)},
			desc:    fmt.Sprintf("rand#%d meet(%s, %s)", i, a, b),
			wantRes: Meet(a, b),
		})

		cop := cmpOps[rng.Intn(len(cmpOps))]
		tl, tr, fl, fr := NarrowCompare(cop, a, b)
		cases = append(cases, drtCase{
			req:    leanIntervalReq{Cmd: "interval", Op: "narrow_compare", Cmp: cop, A: toLeanInterval(a), B: toLeanInterval(b)},
			desc:   fmt.Sprintf("rand#%d narrow(%s, %s, %s)", i, cop, a, b),
			isCmp:  true,
			wantTL: tl, wantTR: tr, wantFL: fl, wantFR: fr,
		})

		wa := randInt64Interval(rng)
		wb := randInt64Interval(rng)
		nTs := rng.Intn(6)
		rawTs := make([]*big.Int, 0, nTs)
		for j := 0; j < nTs; j++ {
			rawTs = append(rawTs, randEndpoint(rng))
		}
		ts := SortUniqueThresholds(rawTs)
		tsStrs := make([]string, len(ts))
		for j, v := range ts {
			tsStrs[j] = v.String()
		}
		cases = append(cases, drtCase{
			req:     leanIntervalReq{Cmd: "interval", Op: "widen", A: toLeanInterval(wa), B: toLeanInterval(wb), Thresholds: tsStrs},
			desc:    fmt.Sprintf("rand#%d widen(%s, %s, %v)", i, wa, wb, tsStrs),
			wantRes: Widen(wa, wb, ts),
		})
	}

	reqs := make([]leanIntervalReq, len(cases))
	for i, c := range cases {
		reqs[i] = c.req
	}
	resps := runLeanKernelBatch(t, kernelPath, reqs)

	mismatches := 0
	for i, c := range cases {
		resp := resps[i]
		if c.isCmp {
			tl := fromLeanInterval(t, resp.TrueL)
			tr := fromLeanInterval(t, resp.TrueR)
			fl := fromLeanInterval(t, resp.FalseL)
			fr := fromLeanInterval(t, resp.FalseR)
			if !tl.Equal(c.wantTL) || !tr.Equal(c.wantTR) || !fl.Equal(c.wantFL) || !fr.Equal(c.wantFR) {
				t.Errorf("DRT mismatch %s: go=(%s,%s,%s,%s) lean=(%s,%s,%s,%s)",
					c.desc, c.wantTL, c.wantTR, c.wantFL, c.wantFR, tl, tr, fl, fr)
				mismatches++
			}
			continue
		}
		got := fromLeanInterval(t, resp.Res)
		if !got.Equal(c.wantRes) {
			t.Errorf("DRT interval mismatch %s: go=%s lean=%s", c.desc, c.wantRes, got)
			mismatches++
		}
		if c.hasStat && OpStatus(resp.Status) != c.wantStat {
			t.Errorf("DRT status mismatch %s: go=%s lean=%s", c.desc, c.wantStat, resp.Status)
			mismatches++
		}
		if mismatches >= 20 {
			t.Fatalf("stopping after %d mismatches", mismatches)
		}
	}
	t.Logf("Verified %d interval DRT cases against Lean 4 probatio-lean-kernel with 0 mismatches", len(cases))
}
