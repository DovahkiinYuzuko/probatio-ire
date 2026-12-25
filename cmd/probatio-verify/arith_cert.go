package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"go/ast"
	"io"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	supportedArithCertVersion = 1
	// Matches internal/checker/interval_pass.go maxDiffClosureEntries.
	arithCertMaxClosureEdges = 64
	leanKernelExecTimeout    = 30 * time.Second
)

type arithCertIVJSON struct {
	Bottom bool   `json:"bottom"`
	Lo     string `json:"lo,omitempty"`
	Hi     string `json:"hi,omitempty"`
}

type arithCertValJSON struct {
	Var int             `json:"var"`
	IV  arithCertIVJSON `json:"iv"`
}

type arithCertDiffJSON struct {
	X int    `json:"x"`
	Y int    `json:"y"`
	C string `json:"c"`
}

type arithCertEnvJSON struct {
	Unreachable bool                `json:"unreachable"`
	Vals        []arithCertValJSON  `json:"vals"`
	Diffs       []arithCertDiffJSON `json:"diffs"`
}

type arithCertStmtJSON struct {
	Kind    string             `json:"kind"`
	Dst     int                `json:"dst,omitempty"`
	Src     int                `json:"src,omitempty"`
	Val     string             `json:"val,omitempty"`
	Op      string             `json:"op,omitempty"`
	LHS     int                `json:"lhs,omitempty"`
	RHS     int                `json:"rhs,omitempty"`
	Claimed string             `json:"claimed,omitempty"`
	S1      *arithCertStmtJSON `json:"s1,omitempty"`
	S2      *arithCertStmtJSON `json:"s2,omitempty"`
	Then    *arithCertStmtJSON `json:"then,omitempty"`
	Else    *arithCertStmtJSON `json:"else,omitempty"`
	HeadInv *arithCertEnvJSON  `json:"head_inv,omitempty"`
	Body    *arithCertStmtJSON `json:"body,omitempty"`
}

type arithCertFuncJSON struct {
	Name              string             `json:"name"`
	Supported         bool               `json:"supported"`
	UnsupportedReason string             `json:"unsupported_reason,omitempty"`
	Entry             arithCertEnvJSON   `json:"entry"`
	Body              *arithCertStmtJSON `json:"body,omitempty"`
}

type arithCertDocJSON struct {
	Version        int                 `json:"version"`
	ManifestSHA256 string              `json:"manifest_sha256"`
	GoSources      map[string]string   `json:"go_sources"`
	Funcs          []arithCertFuncJSON `json:"funcs"`
}

// Independent arbitrary-precision interval matching Formal Lean IntervalSoundness.
type certIV struct {
	bot bool
	lo  *big.Int
	hi  *big.Int
}

func certBot() certIV { return certIV{bot: true} }

func certTop() certIV {
	return certIV{lo: new(big.Int).Set(bigMinInt64), hi: new(big.Int).Set(bigMaxInt64)}
}

func certMkRange(lo, hi *big.Int) certIV {
	if lo == nil || hi == nil || lo.Cmp(hi) > 0 {
		return certBot()
	}
	return certIV{lo: new(big.Int).Set(lo), hi: new(big.Int).Set(hi)}
}

func certSingleton(v *big.Int) certIV {
	return certIV{lo: new(big.Int).Set(v), hi: new(big.Int).Set(v)}
}

func certJoin(a, b certIV) certIV {
	if a.bot {
		return b
	}
	if b.bot {
		return a
	}
	lo := new(big.Int).Set(a.lo)
	if b.lo.Cmp(lo) < 0 {
		lo.Set(b.lo)
	}
	hi := new(big.Int).Set(a.hi)
	if b.hi.Cmp(hi) > 0 {
		hi.Set(b.hi)
	}
	return certIV{lo: lo, hi: hi}
}

func certMeet(a, b certIV) certIV {
	if a.bot || b.bot {
		return certBot()
	}
	lo := new(big.Int).Set(a.lo)
	if b.lo.Cmp(lo) > 0 {
		lo.Set(b.lo)
	}
	hi := new(big.Int).Set(a.hi)
	if b.hi.Cmp(hi) < 0 {
		hi.Set(b.hi)
	}
	return certMkRange(lo, hi)
}

func certMin(xs ...*big.Int) *big.Int {
	m := new(big.Int).Set(xs[0])
	for _, x := range xs[1:] {
		if x.Cmp(m) < 0 {
			m.Set(x)
		}
	}
	return m
}

func certMax(xs ...*big.Int) *big.Int {
	m := new(big.Int).Set(xs[0])
	for _, x := range xs[1:] {
		if x.Cmp(m) > 0 {
			m.Set(x)
		}
	}
	return m
}

func certClassify(raw certIV) (certIV, string) {
	if raw.bot {
		return certBot(), "PROVED"
	}
	if raw.hi.Cmp(bigMinInt64) < 0 || raw.lo.Cmp(bigMaxInt64) > 0 {
		return certBot(), "ALWAYS_OVERFLOW"
	}
	if raw.lo.Cmp(bigMinInt64) >= 0 && raw.hi.Cmp(bigMaxInt64) <= 0 {
		return raw, "PROVED"
	}
	return certMeet(raw, certTop()), "RUNTIME_CHECKED"
}

func certNeg(a certIV) (certIV, string) {
	if a.bot {
		return certBot(), "PROVED"
	}
	return certClassify(certMkRange(new(big.Int).Neg(a.hi), new(big.Int).Neg(a.lo)))
}

func certAdd(a, b certIV) (certIV, string) {
	if a.bot || b.bot {
		return certBot(), "PROVED"
	}
	return certClassify(certMkRange(new(big.Int).Add(a.lo, b.lo), new(big.Int).Add(a.hi, b.hi)))
}

func certSub(a, b certIV) (certIV, string) {
	if a.bot || b.bot {
		return certBot(), "PROVED"
	}
	return certClassify(certMkRange(new(big.Int).Sub(a.lo, b.hi), new(big.Int).Sub(a.hi, b.lo)))
}

func certMul(a, b certIV) (certIV, string) {
	if a.bot || b.bot {
		return certBot(), "PROVED"
	}
	p1 := new(big.Int).Mul(a.lo, b.lo)
	p2 := new(big.Int).Mul(a.lo, b.hi)
	p3 := new(big.Int).Mul(a.hi, b.lo)
	p4 := new(big.Int).Mul(a.hi, b.hi)
	return certClassify(certMkRange(certMin(p1, p2, p3, p4), certMax(p1, p2, p3, p4)))
}

func certDivNonZero(a, b certIV) certIV {
	q1 := new(big.Int).Quo(a.lo, b.lo)
	q2 := new(big.Int).Quo(a.lo, b.hi)
	q3 := new(big.Int).Quo(a.hi, b.lo)
	q4 := new(big.Int).Quo(a.hi, b.hi)
	return certMkRange(certMin(q1, q2, q3, q4), certMax(q1, q2, q3, q4))
}

func certDiv(a, b certIV) (certIV, string) {
	if a.bot || b.bot {
		return certBot(), "PROVED"
	}
	if b.lo.Sign() == 0 && b.hi.Sign() == 0 {
		return certBot(), "ALWAYS_DIV_ZERO"
	}
	hasZero := b.lo.Sign() <= 0 && b.hi.Sign() >= 0
	if !hasZero {
		return certClassify(certDivNonZero(a, b))
	}
	acc := certBot()
	if b.lo.Cmp(bigNegOne) <= 0 {
		acc = certJoin(acc, certDivNonZero(a, certMkRange(b.lo, bigNegOne)))
	}
	if b.hi.Cmp(bigOne) >= 0 {
		acc = certJoin(acc, certDivNonZero(a, certMkRange(bigOne, b.hi)))
	}
	return certMeet(acc, certTop()), "RUNTIME_CHECKED"
}

func certMod(a, b certIV) (certIV, string) {
	if a.bot || b.bot {
		return certBot(), "PROVED"
	}
	if b.lo.Sign() == 0 && b.hi.Sign() == 0 {
		return certBot(), "ALWAYS_DIV_ZERO"
	}
	if a.lo.Cmp(bigMinInt64) == 0 && a.hi.Cmp(bigMinInt64) == 0 && b.lo.Cmp(bigNegOne) == 0 && b.hi.Cmp(bigNegOne) == 0 {
		return certBot(), "ALWAYS_OVERFLOW"
	}
	if a.lo.Cmp(a.hi) == 0 && b.lo.Cmp(b.hi) == 0 {
		return certSingleton(new(big.Int).Rem(a.lo, b.lo)), "PROVED"
	}
	hasZero := b.lo.Sign() <= 0 && b.hi.Sign() >= 0
	hasMinNegOne := a.lo.Cmp(bigMinInt64) <= 0 && bigMinInt64.Cmp(a.hi) <= 0 && b.lo.Cmp(bigNegOne) <= 0 && bigNegOne.Cmp(b.hi) <= 0
	maxAbs := certMax(new(big.Int).Abs(b.lo), new(big.Int).Abs(b.hi))
	bound := new(big.Int).Sub(maxAbs, bigOne)
	negBound := new(big.Int).Neg(bound)
	var raw certIV
	switch {
	case a.lo.Sign() >= 0:
		raw = certMkRange(bigZero, certMin(a.hi, bound))
	case a.hi.Sign() <= 0:
		raw = certMkRange(certMax(a.lo, negBound), bigZero)
	default:
		raw = certMkRange(certMax(a.lo, negBound), certMin(a.hi, bound))
	}
	clamped := certMeet(raw, certTop())
	if hasZero || hasMinNegOne {
		return clamped, "RUNTIME_CHECKED"
	}
	return clamped, "PROVED"
}

func certNarrowPair(nl, nr certIV) (certIV, certIV) {
	if nl.bot || nr.bot {
		return certBot(), certBot()
	}
	return nl, nr
}

func certNarrowTrue(op string, l, r certIV) (certIV, certIV) {
	if l.bot || r.bot {
		return certBot(), certBot()
	}
	switch op {
	case "==":
		m := certMeet(l, r)
		return m, m
	case "!=":
		nl, nr := l, r
		if r.lo.Cmp(r.hi) == 0 {
			if l.lo.Cmp(r.lo) == 0 {
				nl = certMkRange(new(big.Int).Add(l.lo, bigOne), l.hi)
			} else if l.hi.Cmp(r.hi) == 0 {
				nl = certMkRange(l.lo, new(big.Int).Sub(l.hi, bigOne))
			}
		}
		if l.lo.Cmp(l.hi) == 0 {
			if r.lo.Cmp(l.lo) == 0 {
				nr = certMkRange(new(big.Int).Add(r.lo, bigOne), r.hi)
			} else if r.hi.Cmp(l.hi) == 0 {
				nr = certMkRange(r.lo, new(big.Int).Sub(r.hi, bigOne))
			}
		}
		return certNarrowPair(nl, nr)
	case "<":
		return certNarrowPair(
			certMkRange(l.lo, certMin(l.hi, new(big.Int).Sub(r.hi, bigOne))),
			certMkRange(certMax(r.lo, new(big.Int).Add(l.lo, bigOne)), r.hi),
		)
	case "<=":
		return certNarrowPair(
			certMkRange(l.lo, certMin(l.hi, r.hi)),
			certMkRange(certMax(r.lo, l.lo), r.hi),
		)
	case ">":
		nr, nl := certNarrowTrue("<", r, l)
		return nl, nr
	case ">=":
		nr, nl := certNarrowTrue("<=", r, l)
		return nl, nr
	default:
		return l, r
	}
}

func certNegateCmp(op string) string {
	switch op {
	case "==":
		return "!="
	case "!=":
		return "=="
	case "<":
		return ">="
	case "<=":
		return ">"
	case ">":
		return "<="
	case ">=":
		return "<"
	default:
		return ""
	}
}

type certDiffKey struct{ x, y int }

type certEnv struct {
	unr   bool
	vals  map[int]certIV
	diffs map[certDiffKey]*big.Int
}

func certBotEnv() *certEnv { return &certEnv{unr: true} }

func certNewEnv() *certEnv {
	return &certEnv{vals: make(map[int]certIV), diffs: make(map[certDiffKey]*big.Int)}
}

func (e *certEnv) clone() *certEnv {
	if e.unr {
		return certBotEnv()
	}
	c := certNewEnv()
	for k, v := range e.vals {
		c.vals[k] = v
	}
	for k, v := range e.diffs {
		c.diffs[k] = new(big.Int).Set(v)
	}
	return c
}

func (e *certEnv) get(v int) certIV {
	if iv, ok := e.vals[v]; ok {
		return iv
	}
	return certTop()
}

func (e *certEnv) killDiffs(v int) {
	for k := range e.diffs {
		if k.x == v || k.y == v {
			delete(e.diffs, k)
		}
	}
}

func (e *certEnv) assign(v int, iv certIV) *certEnv {
	if e.unr {
		return certBotEnv()
	}
	if iv.bot {
		return certBotEnv()
	}
	c := e.clone()
	c.vals[v] = iv
	c.killDiffs(v)
	return c
}

func (e *certEnv) tighten(v int, iv certIV) *certEnv {
	if e.unr {
		return certBotEnv()
	}
	merged := iv
	if old, ok := e.vals[v]; ok {
		merged = certMeet(old, iv)
	}
	if merged.bot {
		return certBotEnv()
	}
	c := e.clone()
	c.vals[v] = merged
	return c
}

func (e *certEnv) addDiff(x, y int, c *big.Int) {
	if e.unr {
		return
	}
	if x == y {
		if c.Sign() < 0 {
			e.unr = true
		}
		return
	}
	dk := certDiffKey{x: x, y: y}
	if prev, ok := e.diffs[dk]; ok && c.Cmp(prev) >= 0 {
		return
	}
	if rev, ok := e.diffs[certDiffKey{x: y, y: x}]; ok && new(big.Int).Add(c, rev).Sign() < 0 {
		e.unr = true
		return
	}
	e.diffs[dk] = new(big.Int).Set(c)
}

func (e *certEnv) addDiffClosure(x, y int, c *big.Int) {
	if e.unr || c == nil {
		return
	}
	if x == y {
		if c.Sign() < 0 {
			e.unr = true
		}
		return
	}
	if prev, ok := e.diffs[certDiffKey{x: x, y: y}]; ok && c.Cmp(prev) >= 0 {
		return
	}
	type edge struct {
		sym int
		c   *big.Int
	}
	var inE, outE []edge
	for k, kc := range e.diffs {
		if k.y == x && k.x != x {
			inE = append(inE, edge{sym: k.x, c: kc})
		}
		if k.x == y && k.y != y {
			outE = append(outE, edge{sym: k.y, c: kc})
		}
	}
	sort.Slice(inE, func(i, j int) bool { return inE[i].sym < inE[j].sym })
	sort.Slice(outE, func(i, j int) bool { return outE[i].sym < outE[j].sym })

	e.addDiff(x, y, c)
	if e.unr {
		return
	}
	best := make(map[certDiffKey]*big.Int)
	propose := func(from, to int, val *big.Int) bool {
		if from == to {
			if val.Sign() < 0 {
				e.unr = true
				return false
			}
			return true
		}
		dk := certDiffKey{x: from, y: to}
		if prev, ok := e.diffs[dk]; ok && val.Cmp(prev) >= 0 {
			return true
		}
		if rev, ok := e.diffs[certDiffKey{x: to, y: from}]; ok && new(big.Int).Add(val, rev).Sign() < 0 {
			e.unr = true
			return false
		}
		if cur, ok := best[dk]; !ok || val.Cmp(cur) < 0 {
			best[dk] = val
		}
		return true
	}
	for _, in := range inE {
		ky := new(big.Int).Add(in.c, c)
		if !propose(in.sym, y, ky) {
			return
		}
		for _, out := range outE {
			if !propose(in.sym, out.sym, new(big.Int).Add(ky, out.c)) {
				return
			}
		}
	}
	for _, out := range outE {
		if !propose(x, out.sym, new(big.Int).Add(c, out.c)) {
			return
		}
	}
	keys := make([]certDiffKey, 0, len(best))
	for dk := range best {
		keys = append(keys, dk)
	}
	sort.Slice(keys, func(i, j int) bool {
		if keys[i].x != keys[j].x {
			return keys[i].x < keys[j].x
		}
		return keys[i].y < keys[j].y
	})
	for _, dk := range keys {
		if _, exists := e.diffs[dk]; !exists && len(e.diffs) >= arithCertMaxClosureEdges {
			continue
		}
		e.addDiff(dk.x, dk.y, best[dk])
		if e.unr {
			return
		}
	}
}

func certRefineCmpTrue(op string, x, y int, e *certEnv) *certEnv {
	if e.unr {
		return certBotEnv()
	}
	nl, nr := certNarrowTrue(op, e.get(x), e.get(y))
	out := e.tighten(x, nl).tighten(y, nr)
	if out.unr {
		return out
	}
	switch op {
	case "==":
		out.addDiffClosure(x, y, bigZero)
		out.addDiffClosure(y, x, bigZero)
	case "<":
		out.addDiffClosure(x, y, bigNegOne)
	case "<=":
		out.addDiffClosure(x, y, bigZero)
	case ">":
		out.addDiffClosure(y, x, bigNegOne)
	case ">=":
		out.addDiffClosure(y, x, bigZero)
	}
	return out
}

func certJoinEnv(a, b *certEnv) *certEnv {
	if a.unr {
		return b.clone()
	}
	if b.unr {
		return a.clone()
	}
	out := certNewEnv()
	for k, va := range a.vals {
		if vb, ok := b.vals[k]; ok {
			out.vals[k] = certJoin(va, vb)
		}
	}
	for k, ca := range a.diffs {
		if cb, ok := b.diffs[k]; ok {
			out.diffs[k] = certMax(ca, cb)
		}
	}
	return out
}

func certSubsetEnv(e1, e2 *certEnv) bool {
	if e1.unr {
		return true
	}
	if e2.unr {
		return false
	}
	for k, ov := range e2.vals {
		ev, ok := e1.vals[k]
		if !ok {
			return false
		}
		if ev.bot {
			continue
		}
		if ov.bot || ev.lo.Cmp(ov.lo) < 0 || ev.hi.Cmp(ov.hi) > 0 {
			return false
		}
	}
	for dk, oc := range e2.diffs {
		ec, ok := e1.diffs[dk]
		if !ok || ec.Cmp(oc) > 0 {
			return false
		}
	}
	return true
}

func certStatusAllows(actual, claimed string) bool {
	switch claimed {
	case "RUNTIME_CHECKED":
		return true
	case "PROVED":
		return actual == "PROVED"
	case "ALWAYS_OVERFLOW":
		return actual == "ALWAYS_OVERFLOW"
	case "ALWAYS_DIV_ZERO":
		return actual == "ALWAYS_DIV_ZERO"
	default:
		return false
	}
}

func parseCertBigInt(s string) (*big.Int, error) {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		return nil, fmt.Errorf("invalid integer %q", s)
	}
	return v, nil
}

func decodeCertEnv(j *arithCertEnvJSON) (*certEnv, error) {
	if j == nil {
		return nil, fmt.Errorf("missing environment")
	}
	if j.Unreachable {
		return certBotEnv(), nil
	}
	e := certNewEnv()
	seenVars := make(map[int]bool, len(j.Vals))
	for _, v := range j.Vals {
		if v.Var < 0 {
			return nil, fmt.Errorf("negative var id %d", v.Var)
		}
		if seenVars[v.Var] {
			return nil, fmt.Errorf("duplicate var id %d in vals", v.Var)
		}
		seenVars[v.Var] = true
		if v.IV.Bottom {
			e.vals[v.Var] = certBot()
			continue
		}
		lo, err := parseCertBigInt(v.IV.Lo)
		if err != nil {
			return nil, fmt.Errorf("var %d lo: %w", v.Var, err)
		}
		hi, err := parseCertBigInt(v.IV.Hi)
		if err != nil {
			return nil, fmt.Errorf("var %d hi: %w", v.Var, err)
		}
		if lo.Cmp(hi) > 0 {
			return nil, fmt.Errorf("var %d invalid interval [%s, %s]", v.Var, lo, hi)
		}
		if !lo.IsInt64() || !hi.IsInt64() {
			return nil, fmt.Errorf("var %d interval [%s, %s] outside int64 bounds", v.Var, lo, hi)
		}
		e.vals[v.Var] = certIV{lo: lo, hi: hi}
	}
	seenDiffs := make(map[certDiffKey]bool, len(j.Diffs))
	for _, d := range j.Diffs {
		if d.X < 0 || d.Y < 0 {
			return nil, fmt.Errorf("negative diff var id (%d,%d)", d.X, d.Y)
		}
		dk := certDiffKey{x: d.X, y: d.Y}
		if seenDiffs[dk] {
			return nil, fmt.Errorf("duplicate diff key (%d,%d) in diffs", d.X, d.Y)
		}
		seenDiffs[dk] = true
		c, err := parseCertBigInt(d.C)
		if err != nil {
			return nil, fmt.Errorf("diff (%d,%d): %w", d.X, d.Y, err)
		}
		e.diffs[dk] = c
	}
	return e, nil
}

func certVerifyStmt(e *certEnv, st *arithCertStmtJSON) (*certEnv, error) {
	if st == nil {
		return nil, fmt.Errorf("nil CertStmt")
	}
	switch st.Kind {
	case "skip":
		return e, nil
	case "assign_const":
		if st.Dst < 0 {
			return nil, fmt.Errorf("negative var id %d in assign_const", st.Dst)
		}
		if e.unr {
			return e, nil
		}
		v, err := parseCertBigInt(st.Val)
		if err != nil {
			return nil, err
		}
		if !v.IsInt64() {
			return nil, fmt.Errorf("constant %s outside int64", v)
		}
		return e.assign(st.Dst, certSingleton(v)), nil
	case "assign_var":
		if st.Dst < 0 || st.Src < 0 {
			return nil, fmt.Errorf("negative var id in assign_var")
		}
		if e.unr {
			return e, nil
		}
		e1 := e.assign(st.Dst, e.get(st.Src))
		if st.Dst != st.Src {
			e1.addDiffClosure(st.Dst, st.Src, bigZero)
			e1.addDiffClosure(st.Src, st.Dst, bigZero)
		}
		return e1, nil
	case "assign_binop":
		if st.Dst < 0 || st.LHS < 0 || st.RHS < 0 {
			return nil, fmt.Errorf("negative var id in assign_binop")
		}
		if e.unr {
			return e, nil
		}
		a := e.get(st.LHS)
		b := e.get(st.RHS)
		var res certIV
		var actual string
		switch st.Op {
		case "+", "add":
			res, actual = certAdd(a, b)
		case "-", "sub":
			res, actual = certSub(a, b)
		case "*", "mul":
			res, actual = certMul(a, b)
		case "/", "div":
			res, actual = certDiv(a, b)
		case "%", "mod":
			res, actual = certMod(a, b)
		default:
			return nil, fmt.Errorf("unknown binop %q", st.Op)
		}
		if !certStatusAllows(actual, st.Claimed) {
			return nil, fmt.Errorf("op %q claimed %s but checker derived %s (lhs=[%v,%v] rhs=[%v,%v])", st.Op, st.Claimed, actual, a.lo, a.hi, b.lo, b.hi)
		}
		return e.assign(st.Dst, res), nil
	case "assign_neg":
		if st.Dst < 0 || st.Src < 0 {
			return nil, fmt.Errorf("negative var id in assign_neg")
		}
		if e.unr {
			return e, nil
		}
		res, actual := certNeg(e.get(st.Src))
		if !certStatusAllows(actual, st.Claimed) {
			return nil, fmt.Errorf("neg claimed %s but checker derived %s", st.Claimed, actual)
		}
		return e.assign(st.Dst, res), nil
	case "seq":
		mid, err := certVerifyStmt(e, st.S1)
		if err != nil {
			return nil, err
		}
		return certVerifyStmt(mid, st.S2)
	case "ite_cmp":
		if st.LHS < 0 || st.RHS < 0 {
			return nil, fmt.Errorf("negative var id in ite_cmp")
		}
		neg := certNegateCmp(st.Op)
		if neg == "" {
			return nil, fmt.Errorf("unknown cmp op %q", st.Op)
		}
		tOut, err := certVerifyStmt(certRefineCmpTrue(st.Op, st.LHS, st.RHS, e), st.Then)
		if err != nil {
			return nil, err
		}
		fOut, err := certVerifyStmt(certRefineCmpTrue(neg, st.LHS, st.RHS, e), st.Else)
		if err != nil {
			return nil, err
		}
		return certJoinEnv(tOut, fOut), nil
	case "while_cmp":
		if st.LHS < 0 || st.RHS < 0 {
			return nil, fmt.Errorf("negative var id in while_cmp")
		}
		neg := certNegateCmp(st.Op)
		if neg == "" {
			return nil, fmt.Errorf("unknown while cmp op %q", st.Op)
		}
		head, err := decodeCertEnv(st.HeadInv)
		if err != nil {
			return nil, fmt.Errorf("while head_inv: %w", err)
		}
		if !certSubsetEnv(e, head) {
			return nil, fmt.Errorf("while entry environment is not included in certified head_inv")
		}
		bodyIn := certRefineCmpTrue(st.Op, st.LHS, st.RHS, head)
		bodyOut, err := certVerifyStmt(bodyIn, st.Body)
		if err != nil {
			return nil, err
		}
		if !certSubsetEnv(bodyOut, head) {
			return nil, fmt.Errorf("while body post-state is not included in certified head_inv (not a post-fixpoint)")
		}
		return certRefineCmpTrue(neg, st.LHS, st.RHS, head), nil
	default:
		return nil, fmt.Errorf("unknown CertStmt kind %q", st.Kind)
	}
}

func loadArithCertStrict(path string) (*arithCertDocJSON, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	if err := checkNoDuplicateJSONKeys(raw); err != nil {
		return nil, err
	}
	var doc arithCertDocJSON
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&doc); err != nil {
		return nil, err
	}
	var trailing any
	if err := dec.Decode(&trailing); err != io.EOF {
		return nil, fmt.Errorf("unexpected trailing data in arith-cert JSON")
	}
	if doc.Version != supportedArithCertVersion {
		return nil, fmt.Errorf("unsupported arith-cert version %d (expected %d)", doc.Version, supportedArithCertVersion)
	}
	return &doc, nil
}

func checkNoDuplicateJSONKeys(raw []byte) error {
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	var walk func() error
	walk = func() error {
		tok, err := dec.Token()
		if err != nil {
			return err
		}
		d, ok := tok.(json.Delim)
		if !ok {
			return nil
		}
		switch d {
		case '{':
			seen := make(map[string]bool)
			for dec.More() {
				kTok, err := dec.Token()
				if err != nil {
					return err
				}
				key, ok := kTok.(string)
				if !ok {
					return fmt.Errorf("expected JSON object key string")
				}
				if seen[key] {
					return fmt.Errorf("duplicate JSON key %q", key)
				}
				seen[key] = true
				if err := walk(); err != nil {
					return err
				}
			}
			_, err := dec.Token()
			return err
		case '[':
			for dec.More() {
				if err := walk(); err != nil {
					return err
				}
			}
			_, err := dec.Token()
			return err
		}
		return nil
	}
	return walk()
}

type leanCertReq struct {
	Cmd   string             `json:"cmd"`
	Entry arithCertEnvJSON   `json:"entry"`
	Body  *arithCertStmtJSON `json:"body"`
}

type leanCertResp struct {
	OK    bool   `json:"ok"`
	Valid bool   `json:"valid"`
	Error string `json:"error,omitempty"`
}

func (v *verifier) auditUnsupportedSyntax(cp *checkedPkg, root ast.Node) {
	if root == nil {
		return
	}
	ast.Inspect(root, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.BranchStmt:
			if x.Tok.String() == "fallthrough" || (x.Tok.String() == "continue" && x.Label != nil) {
				v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(x.Pos()), "unsupported control flow %s in verified package", x.Tok.String())
			}
		case *ast.TypeSwitchStmt:
			v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(x.Pos()), "unsupported type switch in verified package")
		case *ast.SelectStmt:
			v.addInconclusive("UNSUPPORTED_SYNTAX", v.locOf(x.Pos()), "unsupported select statement in verified package")
		}
		return true
	})
}

func (v *verifier) verifyArithCert(cp *checkedPkg, manifestPath, certPath, leanKernelPath string) map[string]bool {
	certified := make(map[string]bool)
	mRaw, err := os.ReadFile(manifestPath)
	if err != nil {
		v.addFail("ARITH_CERT_INVALID", manifestPath, "failed to read manifest for SHA-256 check: %v", err)
		return certified
	}
	mSum := sha256.Sum256(mRaw)
	mHex := hex.EncodeToString(mSum[:])

	doc, err := loadArithCertStrict(certPath)
	if err != nil {
		v.addFail("ARITH_CERT_INVALID", certPath, "invalid arith-cert: %v", err)
		return certified
	}
	if !strings.EqualFold(doc.ManifestSHA256, mHex) {
		v.addFail("ARITH_CERT_HASH_MISMATCH", certPath, "manifest_sha256 mismatch: cert=%s manifest=%s", doc.ManifestSHA256, mHex)
		return certified
	}

	// Bind certificate strictly to every root-package Go file on disk.
	if len(doc.GoSources) == 0 {
		v.addFail("ARITH_CERT_SOURCE_MISMATCH", certPath, "arith-cert is missing go_sources bindings")
		return certified
	}
	actualGo := make(map[string]string, len(cp.filePaths))
	for _, fp := range cp.filePaths {
		base := filepath.Base(fp)
		raw, rerr := os.ReadFile(fp)
		if rerr != nil {
			v.addFail("ARITH_CERT_SOURCE_MISMATCH", fp, "failed to read root Go source for hash check: %v", rerr)
			return certified
		}
		sum := sha256.Sum256(raw)
		actualGo[base] = hex.EncodeToString(sum[:])
	}
	if len(actualGo) != len(doc.GoSources) {
		v.addFail("ARITH_CERT_SOURCE_MISMATCH", certPath, "go_sources file count mismatch: cert=%d actual=%d", len(doc.GoSources), len(actualGo))
		return certified
	}
	for name, wantSHA := range doc.GoSources {
		gotSHA, ok := actualGo[name]
		if !ok || !strings.EqualFold(gotSHA, wantSHA) {
			v.addFail("ARITH_CERT_SOURCE_MISMATCH", certPath+":"+name, "go_sources SHA-256 mismatch for %s", name)
			return certified
		}
	}

	expected := make(map[string]bool, len(v.manifest.Funcs))
	for _, fn := range v.manifest.Funcs {
		expected[fn.Name] = true
	}
	seen := make(map[string]bool, len(doc.Funcs))
	var leanReqs []leanCertReq
	var leanNames []string
	pendingCertified := make(map[string]bool)

	for _, fn := range doc.Funcs {
		if seen[fn.Name] {
			v.addFail("ARITH_CERT_INVALID", certPath, "duplicate function %q in arith-cert", fn.Name)
			continue
		}
		seen[fn.Name] = true
		if !expected[fn.Name] {
			v.addFail("ARITH_CERT_INVALID", certPath, "unexpected function %q in arith-cert (not in manifest)", fn.Name)
			continue
		}
		if !fn.Supported {
			v.addInconclusive("ARITH_CERT_UNSUPPORTED", certPath+":"+fn.Name, "function %q is not certified: %s", fn.Name, fn.UnsupportedReason)
			continue
		}
		entry, err := decodeCertEnv(&fn.Entry)
		if err != nil {
			v.addFail("ARITH_CERT_INVALID", certPath+":"+fn.Name, "invalid entry environment: %v", err)
			continue
		}
		if _, err := certVerifyStmt(entry, fn.Body); err != nil {
			v.addFail("ARITH_CERT_INVALID", certPath+":"+fn.Name, "certificate check failed: %v", err)
			continue
		}
		pendingCertified[fn.Name] = true
		if leanKernelPath != "" {
			leanReqs = append(leanReqs, leanCertReq{
				Cmd:   "verify_cert",
				Entry: fn.Entry,
				Body:  fn.Body,
			})
			leanNames = append(leanNames, fn.Name)
		}
	}

	for name := range expected {
		if !seen[name] {
			v.addFail("ARITH_CERT_MISSING_FUNC", certPath, "manifest function %q is missing from arith-cert", name)
		}
	}

	if leanKernelPath != "" {
		leanOK := v.verifyArithCertWithLeanKernel(leanKernelPath, certPath, leanNames, leanReqs)
		for name := range pendingCertified {
			if leanOK[name] {
				certified[name] = true
			}
		}
		return certified
	}
	return pendingCertified
}

func (v *verifier) verifyArithCertWithLeanKernel(kernelPath, certPath string, names []string, reqs []leanCertReq) map[string]bool {
	okSet := make(map[string]bool)
	if _, err := os.Stat(kernelPath); err != nil {
		v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", kernelPath, "lean kernel unavailable: %v", err)
		return okSet
	}
	if len(reqs) == 0 {
		return okSet
	}
	var inBuf bytes.Buffer
	enc := json.NewEncoder(&inBuf)
	for _, r := range reqs {
		if err := enc.Encode(r); err != nil {
			v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", certPath, "encode lean request: %v", err)
			return okSet
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), leanKernelExecTimeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, kernelPath, "--jsonl")
	cmd.Stdin = &inBuf
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		if ctx.Err() == context.DeadlineExceeded {
			v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", kernelPath, "lean kernel execution timed out after %s", leanKernelExecTimeout)
		} else {
			v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", kernelPath, "lean kernel execution failed: %v (stderr: %s)", err, strings.TrimSpace(stderr.String()))
		}
		return okSet
	}
	var resps []leanCertResp
	sc := bufio.NewScanner(&stdout)
	sc.Buffer(make([]byte, 0, 64*1024), 16*1024*1024)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var r leanCertResp
		if err := json.Unmarshal([]byte(line), &r); err != nil {
			v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", kernelPath, "invalid JSON from lean kernel: %v", err)
			return okSet
		}
		resps = append(resps, r)
	}
	if err := sc.Err(); err != nil {
		v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", kernelPath, "failed reading lean kernel stdout: %v", err)
		return okSet
	}
	if len(resps) != len(reqs) {
		v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", kernelPath, "lean kernel response count mismatch: got %d want %d", len(resps), len(reqs))
		return okSet
	}
	for i, r := range resps {
		if !r.OK {
			v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", certPath+":"+names[i], "lean kernel error: %s", r.Error)
			continue
		}
		if !r.Valid {
			v.addFail("ARITH_CERT_LEAN_KERNEL_FAILED", certPath+":"+names[i], "lean kernel rejected certificate as invalid")
			continue
		}
		okSet[names[i]] = true
	}
	return okSet
}
