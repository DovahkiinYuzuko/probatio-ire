package checker

import (
	"fmt"
	"math"
	"math/big"
	"path/filepath"
	"sort"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/interval"
	"probatio-ire/internal/types"
)

var (
	ivBigZero     = big.NewInt(0)
	ivBigOne      = big.NewInt(1)
	ivMinI64Big   = interval.MinInt64Big()
	ivMaxI64Big   = interval.MaxInt64Big()
	nonNegInt64IV = interval.Range(0, math.MaxInt64)
)

// ArithCheckRecord summarizes the static interval safety verdict of an int64 operation.
type ArithCheckRecord struct {
	Func   string `json:"func"`
	File   string `json:"file"`
	Line   int    `json:"line"`
	Col    int    `json:"col"`
	Op     string `json:"op"`
	Status string `json:"status"` // "PROVED", "RUNTIME_CHECKED", "FAIL"
	Range  string `json:"range"`
}

// diffKey represents the exact mathematical difference constraint x - y <= c (over Z).
type diffKey struct {
	x int
	y int
}

const maxDiffClosureEntries = 64

type symOffset struct {
	sym    int
	offset *big.Int
}

type coreIVCondKind int

const (
	ivCondAtom coreIVCondKind = iota
	ivCondNot
	ivCondRel
	ivCondAnd
	ivCondOr
)

type coreIVCond struct {
	kind  coreIVCondKind
	op    string
	atom  CoreAtom
	inner *coreIVCond
	lhs   *coreIVCond
	rhs   *coreIVCond
	left  CoreAtom
	right CoreAtom
}

type ivEnv struct {
	vals        map[int]interval.Interval
	diffs       map[diffKey]*big.Int
	tempVals    map[string]interval.Interval
	tempOffsets map[string]symOffset
	tempConds   map[string]coreIVCond
	unreachable bool
}

func newIVEnv() *ivEnv {
	return &ivEnv{
		vals:        make(map[int]interval.Interval),
		diffs:       make(map[diffKey]*big.Int),
		tempVals:    make(map[string]interval.Interval),
		tempOffsets: make(map[string]symOffset),
		tempConds:   make(map[string]coreIVCond),
	}
}

func botIVEnv() *ivEnv {
	return &ivEnv{unreachable: true}
}

func (e *ivEnv) killSym(sid int) {
	for k := range e.diffs {
		if k.x == sid || k.y == sid {
			delete(e.diffs, k)
		}
	}
}

func (e *ivEnv) shiftSym(sid int, offset *big.Int) {
	if e.unreachable || offset == nil || offset.Sign() == 0 {
		return
	}
	updated := make(map[diffKey]*big.Int, len(e.diffs))
	for k, c := range e.diffs {
		switch {
		case k.x == sid && k.y == sid:
			continue
		case k.x == sid:
			// x_new = x_old + offset => x_new - z <= c + offset
			updated[k] = new(big.Int).Add(c, offset)
		case k.y == sid:
			// x_new = x_old + offset => z - x_new <= c - offset
			updated[k] = new(big.Int).Sub(c, offset)
		default:
			updated[k] = c
		}
	}
	e.diffs = updated
}

func (e *ivEnv) addDiff(x, y int, c *big.Int) {
	if e.unreachable || c == nil {
		return
	}
	if x == y {
		if c.Sign() < 0 {
			e.unreachable = true
		}
		return
	}
	k := diffKey{x: x, y: y}
	if prev, ok := e.diffs[k]; ok && c.Cmp(prev) >= 0 {
		return
	}
	if rev, ok := e.diffs[diffKey{x: y, y: x}]; ok {
		if new(big.Int).Add(c, rev).Sign() < 0 {
			e.unreachable = true
			return
		}
	}
	e.diffs[k] = c
}

func (e *ivEnv) addDiffWithClosure(x, y int, c *big.Int) {
	if e.unreachable || c == nil {
		return
	}
	if x == y {
		if c.Sign() < 0 {
			e.unreachable = true
		}
		return
	}
	baseKey := diffKey{x: x, y: y}
	if prev, ok := e.diffs[baseKey]; ok && c.Cmp(prev) >= 0 {
		return
	}

	type edge struct {
		sym int
		c   *big.Int
	}
	var inEdges []edge
	var outEdges []edge
	for k, kc := range e.diffs {
		if k.y == x && k.x != x {
			inEdges = append(inEdges, edge{sym: k.x, c: kc})
		}
		if k.x == y && k.y != y {
			outEdges = append(outEdges, edge{sym: k.y, c: kc})
		}
	}
	sort.Slice(inEdges, func(i, j int) bool { return inEdges[i].sym < inEdges[j].sym })
	sort.Slice(outEdges, func(i, j int) bool { return outEdges[i].sym < outEdges[j].sym })

	e.addDiff(x, y, c)
	if e.unreachable {
		return
	}

	best := make(map[diffKey]*big.Int)
	propose := func(from, to int, val *big.Int) bool {
		if from == to {
			if val.Sign() < 0 {
				e.unreachable = true
				return false
			}
			return true
		}
		dk := diffKey{x: from, y: to}
		if prev, ok := e.diffs[dk]; ok && val.Cmp(prev) >= 0 {
			return true
		}
		if rev, ok := e.diffs[diffKey{x: to, y: from}]; ok && new(big.Int).Add(val, rev).Sign() < 0 {
			e.unreachable = true
			return false
		}
		if cur, ok := best[dk]; !ok || val.Cmp(cur) < 0 {
			best[dk] = val
		}
		return true
	}

	// Left-extended (k, y) and 2-sided bridge (k, l) through (x, y).
	for _, in := range inEdges {
		ky := new(big.Int).Add(in.c, c)
		if !propose(in.sym, y, ky) {
			return
		}
		for _, out := range outEdges {
			total := new(big.Int).Add(ky, out.c)
			if !propose(in.sym, out.sym, total) {
				return
			}
		}
	}
	// Right-extended (x, l) through (x, y).
	for _, out := range outEdges {
		xl := new(big.Int).Add(c, out.c)
		if !propose(x, out.sym, xl) {
			return
		}
	}

	keys := make([]diffKey, 0, len(best))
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
		if _, exists := e.diffs[dk]; !exists && len(e.diffs) >= maxDiffClosureEntries {
			continue
		}
		e.addDiff(dk.x, dk.y, best[dk])
		if e.unreachable {
			return
		}
	}
}

func (e *ivEnv) clone() *ivEnv {
	if e.unreachable {
		return botIVEnv()
	}
	c := &ivEnv{
		vals:        make(map[int]interval.Interval, len(e.vals)),
		diffs:       make(map[diffKey]*big.Int, len(e.diffs)),
		tempVals:    make(map[string]interval.Interval, len(e.tempVals)),
		tempOffsets: make(map[string]symOffset, len(e.tempOffsets)),
		tempConds:   make(map[string]coreIVCond, len(e.tempConds)),
	}
	for k, v := range e.vals {
		c.vals[k] = v
	}
	for k, v := range e.diffs {
		c.diffs[k] = v
	}
	for k, v := range e.tempVals {
		c.tempVals[k] = v
	}
	for k, v := range e.tempOffsets {
		c.tempOffsets[k] = v
	}
	for k, v := range e.tempConds {
		c.tempConds[k] = v
	}
	return c
}

func (e *ivEnv) equal(other *ivEnv) bool {
	if e.unreachable && other.unreachable {
		return true
	}
	if e.unreachable != other.unreachable {
		return false
	}
	if len(e.vals) != len(other.vals) || len(e.diffs) != len(other.diffs) {
		return false
	}
	for k, v := range e.vals {
		ov, ok := other.vals[k]
		if !ok || !v.Equal(ov) {
			return false
		}
	}
	for k, v := range e.diffs {
		ov, ok := other.diffs[k]
		if !ok || v.Cmp(ov) != 0 {
			return false
		}
	}
	return true
}

// subsetOf reports whether abstract state e is contained in other (every variable
// interval in e lies inside other's interval, and every DBM difference bound in other
// is satisfied by an equally tight or tighter bound in e).
func (e *ivEnv) subsetOf(other *ivEnv) bool {
	if e.unreachable {
		return true
	}
	if other.unreachable {
		return false
	}
	for k, ov := range other.vals {
		ev, ok := e.vals[k]
		if !ok {
			return false
		}
		if ev.Bottom {
			continue
		}
		if ov.Bottom || ev.Lo.Cmp(ov.Lo) < 0 || ev.Hi.Cmp(ov.Hi) > 0 {
			return false
		}
	}
	for dk, oc := range other.diffs {
		ec, ok := e.diffs[dk]
		if !ok || ec.Cmp(oc) > 0 {
			return false
		}
	}
	return true
}

// joinIVEnv joins two abstract environments; pointwise max over shared diff keys
// preserves closed form whenever both inputs were closed via incremental 2-sided closure.
func joinIVEnv(a, b *ivEnv) *ivEnv {
	if a.unreachable {
		return b.clone()
	}
	if b.unreachable {
		return a.clone()
	}
	out := newIVEnv()
	for k, va := range a.vals {
		if vb, ok := b.vals[k]; ok {
			out.vals[k] = interval.Join(va, vb)
		}
	}
	for k, va := range a.diffs {
		if vb, ok := b.diffs[k]; ok {
			if va.Cmp(vb) >= 0 {
				out.diffs[k] = va
			} else {
				out.diffs[k] = vb
			}
		}
	}
	return out
}

func widenIVEnv(prev, next *ivEnv, thresholds []*big.Int, declBounds map[int]interval.Interval) *ivEnv {
	if prev.unreachable {
		return next.clone()
	}
	if next.unreachable {
		return prev.clone()
	}
	out := newIVEnv()
	for k, vp := range prev.vals {
		vn, ok := next.vals[k]
		if !ok {
			continue
		}
		w := interval.Widen(vp, vn, thresholds)
		if b, hasB := declBounds[k]; hasB {
			w = interval.Meet(w, b)
		}
		out.vals[k] = w
	}
	for k, vp := range prev.diffs {
		if vn, ok := next.diffs[k]; ok && vn.Cmp(vp) <= 0 {
			out.diffs[k] = vp
		}
	}
	return out
}

func (a *ivAnalyzer) extractAtomOffset(atom CoreAtom, env *ivEnv) (int, *big.Int, bool) {
	switch atom.Kind {
	case CoreAtomSym:
		if atom.SymID > 0 && a.isIntType(atom.Type) {
			return atom.SymID, ivBigZero, true
		}
	case CoreAtomTemp:
		if env != nil {
			if so, ok := env.tempOffsets[atom.Name]; ok && so.sym > 0 && so.offset != nil {
				return so.sym, so.offset, true
			}
		}
	}
	return 0, nil, false
}

func (a *ivAnalyzer) atomIntConstValue(atom CoreAtom) (*big.Int, bool) {
	switch atom.Kind {
	case CoreAtomLit:
		if atom.Lit.Kind == ast.LitInt {
			return big.NewInt(atom.Lit.Int), true
		}
	case CoreAtomConst:
		if atom.Const != nil && atom.Const.Kind == ast.LitInt {
			return big.NewInt(atom.Const.Int), true
		}
	}
	return nil, false
}

func (a *ivAnalyzer) updateDiffOnAssignAtom(env *ivEnv, sid int, rhs CoreAtom) {
	srcSID, offset, hasRel := a.extractAtomOffset(rhs, env)
	if !hasRel {
		env.killSym(sid)
		return
	}
	if srcSID == sid {
		env.shiftSym(sid, offset)
		return
	}
	env.killSym(sid)
	// In trapping int64 semantics, surviving execution guarantees sid == srcSID + offset over Z.
	env.addDiffWithClosure(sid, srcSID, offset)
	env.addDiffWithClosure(srcSID, sid, new(big.Int).Neg(offset))
}

type loopCtx struct {
	breaks    []*ivEnv
	continues []*ivEnv
}

type ivAnalyzer struct {
	cp              *CheckedProgram
	diags           *[]diag.Diagnostic
	existingAt      map[diagLocKey]bool
	curFn           *FuncInfo
	curCF           *CoreFunc
	baseThresholds  []int64
	thresholds      []*big.Int
	thresholdsReady bool
	declBounds      map[int]interval.Interval
	recording       bool
	opStatus        map[ast.Expr]interval.OpStatus
	opMeta          map[ast.Expr]ArithCheckRecord
	coreOpStmts     map[ast.Expr][]*CoreStmt
	loopHeads       map[*CoreStmt]*ivEnv
	loops           []*loopCtx
}

type diagLocKey struct {
	file string
	line int
	col  int
	code string
}

func runIntervalAnalysis(cp *CheckedProgram, diags *[]diag.Diagnostic) {
	if cp == nil || cp.Core == nil {
		return
	}
	existing := make(map[diagLocKey]bool)
	for _, d := range *diags {
		existing[diagLocKey{file: d.File, line: d.Line, col: d.Col, code: d.Code}] = true
	}
	a := &ivAnalyzer{
		cp:          cp,
		diags:       diags,
		existingAt:  existing,
		declBounds:  make(map[int]interval.Interval),
		opStatus:    make(map[ast.Expr]interval.OpStatus),
		opMeta:      make(map[ast.Expr]ArithCheckRecord),
		coreOpStmts: make(map[ast.Expr][]*CoreStmt),
		loopHeads:   make(map[*CoreStmt]*ivEnv),
	}
	cp.arithCertFuncs = make(map[string]*ArithCertFunc)
	a.baseThresholds = a.collectBaseThresholds()
	for _, name := range cp.Core.FuncOrder {
		cf := cp.Core.Funcs[name]
		fi := cp.Funcs[name]
		if cf == nil || fi == nil || fi.Decl == nil {
			continue
		}
		a.curFn = fi
		a.curCF = cf
		a.thresholds = nil
		a.thresholdsReady = false
		env := newIVEnv()
		for _, p := range cf.Params {
			if p.SymID <= 0 {
				continue
			}
			if iv, isInt := interval.FromType(p.Type); isInt {
				env.vals[p.SymID] = iv
				a.declBounds[p.SymID] = iv
			}
		}
		entrySnapshot := env.clone()
		a.recording = true
		a.loops = nil
		_ = a.execCoreBlock(cf.Body, env)
		cp.arithCertFuncs[name] = a.buildFuncArithCert(cf, entrySnapshot, a.loopHeads)
	}
	records := make([]ArithCheckRecord, 0, len(a.opStatus))
	for expr, st := range a.opStatus {
		rec := a.opMeta[expr]
		if iv, ok := cp.ExprIntervals[expr]; ok {
			rec.Range = iv.String()
		}
		switch st {
		case interval.StatusProved:
			cp.ProvedSafeOps[expr] = true
			for _, cst := range a.coreOpStmts[expr] {
				cst.ProvedSafe = true
			}
			rec.Status = "PROVED"
		case interval.StatusAlwaysOverflow, interval.StatusAlwaysDivZero:
			rec.Status = "FAIL"
		default:
			rec.Status = "RUNTIME_CHECKED"
		}
		records = append(records, rec)
	}
	sort.Slice(records, func(i, j int) bool {
		if records[i].File != records[j].File {
			return records[i].File < records[j].File
		}
		if records[i].Line != records[j].Line {
			return records[i].Line < records[j].Line
		}
		if records[i].Col != records[j].Col {
			return records[i].Col < records[j].Col
		}
		return records[i].Op < records[j].Op
	})
	cp.CheckedOps = records
}

func addThresholdNeighborsI64(dst *[]int64, v int64) {
	*dst = append(*dst, v)
	if v > math.MinInt64 {
		*dst = append(*dst, v-1)
	}
	if v < math.MaxInt64 {
		*dst = append(*dst, v+1)
	}
}

func sortUniqueInt64(xs []int64) []int64 {
	if len(xs) == 0 {
		return nil
	}
	sort.Slice(xs, func(i, j int) bool { return xs[i] < xs[j] })
	out := xs[:0]
	for _, v := range xs {
		if len(out) == 0 || out[len(out)-1] != v {
			out = append(out, v)
		}
	}
	return out
}

func (a *ivAnalyzer) collectBaseThresholds() []int64 {
	raw := make([]int64, 0, 9+len(a.cp.Types)*6+len(a.cp.Consts)*3)
	addThresholdNeighborsI64(&raw, 0)
	addThresholdNeighborsI64(&raw, 1)
	addThresholdNeighborsI64(&raw, -1)
	for _, t := range a.cp.Types {
		if iv, ok := interval.FromType(t); ok && !iv.Bottom {
			if iv.Lo.IsInt64() {
				addThresholdNeighborsI64(&raw, iv.Lo.Int64())
			}
			if iv.Hi.IsInt64() {
				addThresholdNeighborsI64(&raw, iv.Hi.Int64())
			}
		}
	}
	for _, ci := range a.cp.Consts {
		if ci.Value != nil && ci.Value.Kind == ast.LitInt {
			addThresholdNeighborsI64(&raw, ci.Value.Int)
		}
	}
	return sortUniqueInt64(raw)
}

func (a *ivAnalyzer) getThresholds() []*big.Int {
	if a.thresholdsReady {
		return a.thresholds
	}
	a.thresholdsReady = true
	a.thresholds = a.collectThresholds(a.curCF)
	return a.thresholds
}

func (a *ivAnalyzer) collectThresholds(cf *CoreFunc) []*big.Int {
	raw := make([]int64, len(a.baseThresholds), len(a.baseThresholds)+16)
	copy(raw, a.baseThresholds)
	addAtom := func(atom CoreAtom) {
		if atom.Kind == CoreAtomLit && atom.Lit.Kind == ast.LitInt {
			addThresholdNeighborsI64(&raw, atom.Lit.Int)
		}
	}
	var walkStmts func([]CoreStmt)
	walkStmts = func(stmts []CoreStmt) {
		for i := range stmts {
			st := &stmts[i]
			for _, arg := range st.Args {
				addAtom(arg)
			}
			walkStmts(st.RHSPrep)
			for j := range st.Branches {
				walkStmts(st.Branches[j].Prep)
				addAtom(st.Branches[j].Cond)
				walkStmts(st.Branches[j].Body)
			}
			walkStmts(st.Else)
			walkStmts(st.LoopPrep)
			walkStmts(st.Body)
			for j := range st.Arms {
				for _, l := range st.Arms[j].Pattern.Literals {
					if l.Kind == ast.LitInt {
						addThresholdNeighborsI64(&raw, l.Int)
					}
				}
				walkStmts(st.Arms[j].Body)
				if st.Arms[j].Result != nil {
					addAtom(*st.Arms[j].Result)
				}
			}
		}
	}
	if cf != nil {
		walkStmts(cf.Body)
	}
	uniq := sortUniqueInt64(raw)
	out := make([]*big.Int, len(uniq))
	for i, v := range uniq {
		out[i] = big.NewInt(v)
	}
	return out
}

func (a *ivAnalyzer) recordCoreOp(cst *CoreStmt, op string, st interval.OpStatus, res interval.Interval) {
	if !a.recording || cst == nil || cst.SourceExpr == nil {
		return
	}
	expr := cst.SourceExpr
	pos := cst.Pos
	a.coreOpStmts[expr] = append(a.coreOpStmts[expr], cst)
	if prev, exists := a.opStatus[expr]; exists {
		a.opStatus[expr] = mergeOpStatus(prev, st)
	} else {
		a.opStatus[expr] = st
	}
	if ivPrev, exists := a.cp.ExprIntervals[expr]; exists {
		a.cp.ExprIntervals[expr] = interval.Join(ivPrev, res)
	} else {
		a.cp.ExprIntervals[expr] = res.Clone()
	}
	a.opMeta[expr] = ArithCheckRecord{
		Func: a.curFn.Decl.Name,
		File: filepath.Base(pos.File),
		Line: pos.Line,
		Col:  pos.Col,
		Op:   op,
	}
	if st == interval.StatusAlwaysOverflow {
		a.emitOnce(pos, "E_OVERFLOW", "arithmetic",
			"Narrow operand types with `where` range bounds or guard the computation with a range check",
			"integer operation %q always overflows signed 64-bit range", op)
	} else if st == interval.StatusAlwaysDivZero {
		a.emitOnce(pos, "E_DIV_ZERO", "arithmetic",
			fmt.Sprintf("Ensure the divisor cannot be zero before applying %q", op),
			"integer operation %q always divides by zero", op)
	}
}

func mergeOpStatus(a, b interval.OpStatus) interval.OpStatus {
	if a == b {
		return a
	}
	if a == interval.StatusAlwaysOverflow || b == interval.StatusAlwaysOverflow ||
		a == interval.StatusAlwaysDivZero || b == interval.StatusAlwaysDivZero {
		if a == interval.StatusProved || b == interval.StatusProved {
			return interval.StatusRuntimeChecked
		}
		return interval.StatusRuntimeChecked
	}
	return interval.StatusRuntimeChecked
}

func (a *ivAnalyzer) emitOnce(pos ast.Pos, code, stage, hint, format string, args ...any) {
	k := diagLocKey{file: pos.File, line: pos.Line, col: pos.Col, code: code}
	if a.existingAt[k] {
		return
	}
	a.existingAt[k] = true
	*a.diags = append(*a.diags, diag.Diagnostic{
		File:     pos.File,
		Line:     pos.Line,
		Col:      pos.Col,
		Code:     code,
		Rule:     stage,
		Category: diag.CatCodeFix,
		Symbol:   a.curFn.Decl.Name,
		Message:  fmt.Sprintf(format, args...),
		Hint:     hint,
	})
}

func (a *ivAnalyzer) execCoreBlock(stmts []CoreStmt, env *ivEnv) *ivEnv {
	if len(stmts) == 0 || env.unreachable {
		return env
	}
	cur := env.clone()
	for i := range stmts {
		if cur.unreachable {
			break
		}
		cur = a.execCoreStmt(&stmts[i], cur)
	}
	return cur
}

func (a *ivAnalyzer) atomToCond(at CoreAtom, env *ivEnv) coreIVCond {
	if at.Kind == CoreAtomTemp && env != nil {
		if c, ok := env.tempConds[at.Name]; ok {
			return c
		}
	}
	return coreIVCond{kind: ivCondAtom, atom: at}
}

func (a *ivAnalyzer) execCoreStmt(st *CoreStmt, env *ivEnv) *ivEnv {
	if env.unreachable {
		return botIVEnv()
	}
	switch st.Op {
	case CoreOpBind:
		if len(st.RHSPrep) > 0 {
			env = a.execCoreBlock(st.RHSPrep, env)
			if env.unreachable {
				return botIVEnv()
			}
		}
		var rhs CoreAtom
		if len(st.Args) > 0 {
			rhs = st.Args[0]
		}
		val, ok := a.evalCoreAtom(rhs, env)
		sid := st.DestSym
		if sid > 0 {
			dt := st.TargetType
			if dt == nil {
				dt = st.Type
			}
			if dt != nil {
				if bound, isInt := interval.FromType(dt); isInt {
					a.declBounds[sid] = bound
					if ok {
						val = interval.Meet(val, bound)
					} else {
						val = bound
						ok = true
					}
				}
			}
			if ok {
				if val.Bottom {
					return botIVEnv()
				}
				env.vals[sid] = val
			}
			a.updateDiffOnAssignAtom(env, sid, rhs)
			if env.unreachable {
				return botIVEnv()
			}
		}
		return env

	case CoreOpAssign:
		if len(st.RHSPrep) > 0 {
			env = a.execCoreBlock(st.RHSPrep, env)
			if env.unreachable {
				return botIVEnv()
			}
		}
		var rhs CoreAtom
		if len(st.Args) > 0 {
			rhs = st.Args[0]
		}
		val, ok := a.evalCoreAtom(rhs, env)
		sid := st.DestSym
		if sid > 0 {
			if bound, hasB := a.declBounds[sid]; hasB {
				if ok {
					val = interval.Meet(val, bound)
				} else {
					val = bound
					ok = true
				}
			}
			if ok {
				if val.Bottom {
					return botIVEnv()
				}
				env.vals[sid] = val
			}
			a.updateDiffOnAssignAtom(env, sid, rhs)
			if env.unreachable {
				return botIVEnv()
			}
		}
		return env

	case CoreOpUnary:
		if len(st.Args) == 0 {
			return env
		}
		x := st.Args[0]
		inner, ok := a.evalCoreAtom(x, env)
		if st.Text == "-" && a.isIntAtom(x) {
			if !ok {
				inner = interval.TopInt64()
			}
			res, opSt := interval.Neg(inner)
			a.recordCoreOp(st, "-", opSt, res)
			if st.Dest != "" {
				env.tempVals[st.Dest] = res
			}
		} else if st.Text == "!" && st.Dest != "" {
			innerCond := a.atomToCond(x, env)
			env.tempConds[st.Dest] = coreIVCond{kind: ivCondNot, inner: &innerCond}
		}
		return env

	case CoreOpBinary:
		if len(st.Args) < 2 {
			return env
		}
		x, y := st.Args[0], st.Args[1]
		lv, lok := a.evalCoreAtom(x, env)
		rv, rok := a.evalCoreAtom(y, env)
		switch st.Text {
		case "+", "-", "*", "/", "%":
			if a.isIntAtom(x) && a.isIntAtom(y) {
				if !lok {
					lv = interval.TopInt64()
				}
				if !rok {
					rv = interval.TopInt64()
				}
				var res interval.Interval
				var opSt interval.OpStatus
				switch st.Text {
				case "+":
					res, opSt = interval.Add(lv, rv)
				case "-":
					res, opSt = a.evalCoreSubWithDiffs(x, y, lv, rv, env)
				case "*":
					res, opSt = interval.Mul(lv, rv)
				case "/":
					res, opSt = interval.Div(lv, rv)
				case "%":
					res, opSt = interval.Mod(lv, rv)
				}
				a.recordCoreOp(st, st.Text, opSt, res)
				if st.Dest != "" {
					env.tempVals[st.Dest] = res
					if st.Text == "+" {
						if sid, off, okOff := a.extractAtomOffset(x, env); okOff {
							if c, okC := a.atomIntConstValue(y); okC {
								env.tempOffsets[st.Dest] = symOffset{sym: sid, offset: new(big.Int).Add(off, c)}
							}
						} else if sid, off, okOff := a.extractAtomOffset(y, env); okOff {
							if c, okC := a.atomIntConstValue(x); okC {
								env.tempOffsets[st.Dest] = symOffset{sym: sid, offset: new(big.Int).Add(off, c)}
							}
						}
					} else if st.Text == "-" {
						if sid, off, okOff := a.extractAtomOffset(x, env); okOff {
							if c, okC := a.atomIntConstValue(y); okC {
								env.tempOffsets[st.Dest] = symOffset{sym: sid, offset: new(big.Int).Sub(off, c)}
							}
						}
					}
				}
				return env
			}
		case "<", "<=", ">", ">=", "==", "!=":
			if st.Dest != "" {
				env.tempConds[st.Dest] = coreIVCond{
					kind:  ivCondRel,
					op:    st.Text,
					left:  x,
					right: y,
				}
			}
			return env
		}
		if st.Dest != "" {
			if iv, ok := interval.FromType(st.Type); ok {
				env.tempVals[st.Dest] = iv
			}
		}
		return env

	case CoreOpShortCircuit:
		if len(st.Args) < 2 {
			return env
		}
		x, y := st.Args[0], st.Args[1]
		a.evalCoreAtom(x, env)
		var branchEnv *ivEnv
		if st.Text == "&&" {
			tEnv, _ := a.refineCoreAtomCond(x, env)
			branchEnv = a.execCoreBlock(st.RHSPrep, tEnv)
			if !branchEnv.unreachable {
				a.evalCoreAtom(y, branchEnv)
			}
		} else if st.Text == "||" {
			_, fEnv := a.refineCoreAtomCond(x, env)
			branchEnv = a.execCoreBlock(st.RHSPrep, fEnv)
			if !branchEnv.unreachable {
				a.evalCoreAtom(y, branchEnv)
			}
		}
		for sid := range CoreCollectMutatedSyms(st.RHSPrep) {
			a.invalidateSym(env, sid)
		}
		if st.Dest != "" {
			kind := ivCondAnd
			if st.Text == "||" {
				kind = ivCondOr
			}
			lCond := a.atomToCond(x, env)
			rCond := a.atomToCond(y, branchEnv)
			env.tempConds[st.Dest] = coreIVCond{
				kind: kind,
				lhs:  &lCond,
				rhs:  &rCond,
			}
		}
		return env

	case CoreOpCall:
		if st.CallKind == CoreCallTypeWiden && len(st.Args) == 1 {
			argIV, argOK := a.evalCoreAtom(st.Args[0], env)
			if st.Dest != "" {
				if bound, isInt := interval.FromType(st.Type); isInt {
					if argOK {
						env.tempVals[st.Dest] = interval.Meet(argIV, bound)
					} else {
						env.tempVals[st.Dest] = bound
					}
				} else if argOK {
					env.tempVals[st.Dest] = argIV
				}
			}
			return env
		}
		for _, arg := range st.Args {
			a.evalCoreAtom(arg, env)
		}
		if st.Dest != "" {
			if st.CallKind == CoreCallBuiltin && st.Text == "len" {
				env.tempVals[st.Dest] = nonNegInt64IV
			} else if iv, ok := interval.FromType(st.Type); ok {
				env.tempVals[st.Dest] = iv
			}
		}
		return env

	case CoreOpStructLit, CoreOpWith, CoreOpListLit, CoreOpMapLit, CoreOpInterp, CoreOpExpr:
		for _, arg := range st.Args {
			a.evalCoreAtom(arg, env)
		}
		return env

	case CoreOpSchemaRead, CoreOpField, CoreOpTry:
		for _, arg := range st.Args {
			a.evalCoreAtom(arg, env)
		}
		if st.Dest != "" {
			if iv, ok := interval.FromType(st.Type); ok {
				env.tempVals[st.Dest] = iv
			}
		}
		return env

	case CoreOpReturn:
		if len(st.Args) > 0 {
			a.evalCoreAtom(st.Args[0], env)
		}
		return botIVEnv()

	case CoreOpEmit:
		for _, arg := range st.Args {
			a.evalCoreAtom(arg, env)
		}
		return env

	case CoreOpBlock:
		out := a.execCoreBlock(st.Body, env)
		if out.unreachable {
			return botIVEnv()
		}
		for k := range env.vals {
			if v, ok := out.vals[k]; ok {
				env.vals[k] = v
			}
		}
		nextDiffs := make(map[diffKey]*big.Int, len(out.diffs))
		for dk, dv := range out.diffs {
			_, okX := env.vals[dk.x]
			_, okY := env.vals[dk.y]
			if okX && okY {
				nextDiffs[dk] = dv
			}
		}
		env.diffs = nextDiffs
		return env

	case CoreOpIf:
		rem := env.clone()
		joined := botIVEnv()
		for i := range st.Branches {
			if rem.unreachable {
				break
			}
			br := &st.Branches[i]
			if len(br.Prep) > 0 {
				rem = a.execCoreBlock(br.Prep, rem)
				if rem.unreachable {
					break
				}
			}
			a.evalCoreAtom(br.Cond, rem)
			tEnv, fEnv := a.refineCoreAtomCond(br.Cond, rem)
			bOut := a.execCoreBlock(br.Body, tEnv)
			joined = joinIVEnv(joined, bOut)
			rem = fEnv
		}
		if len(st.Else) > 0 {
			eOut := a.execCoreBlock(st.Else, rem)
			joined = joinIVEnv(joined, eOut)
		} else {
			joined = joinIVEnv(joined, rem)
		}
		return joined

	case CoreOpWhile:
		return a.execCoreWhile(st, env)

	case CoreOpForIn:
		return a.execCoreForIn(st, env)

	case CoreOpBranch:
		if len(a.loops) > 0 {
			lc := a.loops[len(a.loops)-1]
			if st.Text == "break" {
				lc.breaks = append(lc.breaks, env.clone())
			} else {
				lc.continues = append(lc.continues, env.clone())
			}
		}
		return botIVEnv()

	case CoreOpMatch:
		val, out := a.evalCoreMatch(st, env)
		if st.ValueMode && st.Dest != "" && !val.Bottom && a.isIntType(st.Type) {
			if out.unreachable {
				return botIVEnv()
			}
			out.tempVals[st.Dest] = val
		}
		return out
	}
	return env
}

func (a *ivAnalyzer) execCoreWhile(w *CoreStmt, entry *ivEnv) *ivEnv {
	const maxIter = 32
	const widenAfter = 4
	savedRec := a.recording
	a.recording = false

	var cond CoreAtom
	if len(w.Args) > 0 {
		cond = w.Args[0]
	}

	head := entry.clone()
	converged := false
	for iter := 0; iter < maxIter; iter++ {
		lc := &loopCtx{}
		a.loops = append(a.loops, lc)
		condEnv := head.clone()
		if len(w.LoopPrep) > 0 {
			condEnv = a.execCoreBlock(w.LoopPrep, condEnv)
		}
		a.evalCoreAtom(cond, condEnv)
		tEnv, _ := a.refineCoreAtomCond(cond, condEnv)
		bOut := a.execCoreBlock(w.Body, tEnv)
		a.loops = a.loops[:len(a.loops)-1]
		back := bOut
		for _, ce := range lc.continues {
			back = joinIVEnv(back, ce)
		}
		next := joinIVEnv(entry, back)
		if next.equal(head) || (iter >= widenAfter && next.subsetOf(head)) {
			converged = true
			break
		}
		if iter >= widenAfter {
			head = widenIVEnv(head, next, a.getThresholds(), a.declBounds)
		} else {
			head = next
		}
	}
	if !converged {
		head = a.topAllAssignedCore(w.Body, head)
		for sid := range CoreCollectMutatedSyms(w.LoopPrep) {
			a.invalidateSym(head, sid)
		}
	}
	if savedRec && a.loopHeads != nil {
		a.loopHeads[w] = head.clone()
	}

	// Recording pass using sound post-fixpoint head invariant.
	a.recording = savedRec
	lc := &loopCtx{}
	a.loops = append(a.loops, lc)
	condEnv := head.clone()
	if len(w.LoopPrep) > 0 {
		condEnv = a.execCoreBlock(w.LoopPrep, condEnv)
	}
	a.evalCoreAtom(cond, condEnv)
	tEnv, fEnv := a.refineCoreAtomCond(cond, condEnv)
	_ = a.execCoreBlock(w.Body, tEnv)
	a.loops = a.loops[:len(a.loops)-1]
	exit := fEnv
	for _, be := range lc.breaks {
		exit = joinIVEnv(exit, be)
	}
	return exit
}

func (a *ivAnalyzer) execCoreForIn(f *CoreStmt, entry *ivEnv) *ivEnv {
	if len(f.Args) > 0 {
		a.evalCoreAtom(f.Args[0], entry)
	}
	const maxIter = 32
	const widenAfter = 4
	savedRec := a.recording
	a.recording = false

	elemSID := f.IterSym
	var elemIV interval.Interval
	hasElemInt := false
	if elemSID > 0 && f.TargetType != nil {
		if iv, isInt := interval.FromType(f.TargetType); isInt {
			elemIV = iv
			hasElemInt = true
			a.declBounds[elemSID] = iv
		}
	}

	head := entry.clone()
	converged := false
	for iter := 0; iter < maxIter; iter++ {
		bodyIn := head.clone()
		if hasElemInt {
			bodyIn.vals[elemSID] = elemIV
			bodyIn.killSym(elemSID)
		}
		lc := &loopCtx{}
		a.loops = append(a.loops, lc)
		bOut := a.execCoreBlock(f.Body, bodyIn)
		a.loops = a.loops[:len(a.loops)-1]
		back := bOut
		for _, ce := range lc.continues {
			back = joinIVEnv(back, ce)
		}
		next := joinIVEnv(entry, back)
		if next.equal(head) || (iter >= widenAfter && next.subsetOf(head)) {
			converged = true
			break
		}
		if iter >= widenAfter {
			head = widenIVEnv(head, next, a.getThresholds(), a.declBounds)
		} else {
			head = next
		}
	}
	if !converged {
		head = a.topAllAssignedCore(f.Body, head)
	}
	if savedRec && a.loopHeads != nil {
		a.loopHeads[f] = head.clone()
	}

	a.recording = savedRec
	bodyIn := head.clone()
	if hasElemInt {
		bodyIn.vals[elemSID] = elemIV
		bodyIn.killSym(elemSID)
	}
	lc := &loopCtx{}
	a.loops = append(a.loops, lc)
	_ = a.execCoreBlock(f.Body, bodyIn)
	a.loops = a.loops[:len(a.loops)-1]
	exit := head.clone()
	for _, be := range lc.breaks {
		exit = joinIVEnv(exit, be)
	}
	return exit
}

func (a *ivAnalyzer) invalidateSym(env *ivEnv, sid int) {
	if env == nil || env.unreachable || sid <= 0 {
		return
	}
	if bound, hasB := a.declBounds[sid]; hasB {
		env.vals[sid] = bound
	} else {
		env.vals[sid] = interval.TopInt64()
	}
	env.killSym(sid)
}

func (a *ivAnalyzer) topAllAssignedCore(stmts []CoreStmt, env *ivEnv) *ivEnv {
	out := env.clone()
	for sid := range CoreCollectMutatedSyms(stmts) {
		a.invalidateSym(out, sid)
	}
	return out
}

func (a *ivAnalyzer) isIntType(t *types.Type) bool {
	return t != nil && t.PrimitiveKind() == types.KInt
}

func (a *ivAnalyzer) isIntAtom(at CoreAtom) bool {
	if at.Kind == CoreAtomLit {
		return at.Lit.Kind == ast.LitInt
	}
	return a.isIntType(at.Type)
}

func (a *ivAnalyzer) evalCoreAtom(at CoreAtom, env *ivEnv) (interval.Interval, bool) {
	if env.unreachable {
		return interval.Bot(), false
	}
	switch at.Kind {
	case CoreAtomLit:
		if at.Lit.Kind == ast.LitInt {
			return interval.Const(at.Lit.Int), true
		}
		return interval.Bot(), false
	case CoreAtomConst:
		if at.Const != nil && at.Const.Kind == ast.LitInt {
			return interval.Const(at.Const.Int), true
		}
		return interval.FromType(at.Type)
	case CoreAtomSym:
		if at.SymID > 0 {
			if iv, has := env.vals[at.SymID]; has {
				return iv, true
			}
		}
		return interval.FromType(at.Type)
	case CoreAtomTemp:
		if iv, has := env.tempVals[at.Name]; has {
			return iv, true
		}
		return interval.FromType(at.Type)
	}
	return interval.FromType(at.Type)
}

func (a *ivAnalyzer) evalCoreMatch(st *CoreStmt, env *ivEnv) (interval.Interval, *ivEnv) {
	var subj CoreAtom
	if len(st.Args) > 0 {
		subj = st.Args[0]
	}
	subjIV, subjIsInt := a.evalCoreAtom(subj, env)
	subjSID := -1
	if subj.Kind == CoreAtomSym && subj.SymID > 0 {
		subjSID = subj.SymID
	}
	valAcc := interval.Bot()
	envAcc := botIVEnv()
	for i := range st.Arms {
		arm := &st.Arms[i]
		aEnv := env.clone()
		if subjIsInt && subjSID >= 0 && arm.Pattern.Kind == ast.PatLiterals && len(arm.Pattern.Literals) > 0 {
			patIV := interval.Bot()
			allInt := true
			for _, l := range arm.Pattern.Literals {
				if l.Kind != ast.LitInt {
					allInt = false
					break
				}
				patIV = interval.Join(patIV, interval.Const(l.Int))
			}
			if allInt {
				narrowed := interval.Meet(subjIV, patIV)
				if narrowed.Bottom {
					continue
				}
				aEnv.vals[subjSID] = narrowed
			}
		}
		if arm.BindSym > 0 {
			aEnv.killSym(arm.BindSym)
			if arm.BindType != nil {
				if iv, isInt := interval.FromType(arm.BindType); isInt {
					aEnv.vals[arm.BindSym] = iv
					a.declBounds[arm.BindSym] = iv
				}
			}
		}
		cur := aEnv
		if len(arm.Body) > 0 {
			cur = a.execCoreBlock(arm.Body, cur)
		}
		if arm.Result != nil && !cur.unreachable {
			if ev, ok := a.evalCoreAtom(*arm.Result, cur); ok {
				valAcc = interval.Join(valAcc, ev)
			}
		}
		envAcc = joinIVEnv(envAcc, cur)
	}
	return valAcc, envAcc
}

func (a *ivAnalyzer) refineCoreAtomCond(cond CoreAtom, env *ivEnv) (*ivEnv, *ivEnv) {
	if env.unreachable {
		return botIVEnv(), botIVEnv()
	}
	saved := a.recording
	a.recording = false
	defer func() { a.recording = saved }()
	c := a.atomToCond(cond, env)
	return a.refineCoreCond(&c, env)
}

func (a *ivAnalyzer) refineCoreCond(c *coreIVCond, env *ivEnv) (*ivEnv, *ivEnv) {
	if c == nil || env.unreachable {
		return botIVEnv(), botIVEnv()
	}
	switch c.kind {
	case ivCondAtom:
		if c.atom.Kind == CoreAtomLit && c.atom.Lit.Kind == ast.LitBool {
			if c.atom.Lit.Bool {
				return env.clone(), botIVEnv()
			}
			return botIVEnv(), env.clone()
		}
		if c.atom.Kind == CoreAtomConst && c.atom.Const != nil && c.atom.Const.Kind == ast.LitBool {
			if c.atom.Const.Bool {
				return env.clone(), botIVEnv()
			}
			return botIVEnv(), env.clone()
		}
		if c.atom.Kind == CoreAtomTemp {
			if inner, ok := env.tempConds[c.atom.Name]; ok && inner.kind != ivCondAtom {
				return a.refineCoreCond(&inner, env)
			}
		}
	case ivCondNot:
		t, f := a.refineCoreCond(c.inner, env)
		return f, t
	case ivCondAnd:
		lt, lf := a.refineCoreCond(c.lhs, env)
		rt, rf := a.refineCoreCond(c.rhs, lt)
		return rt, joinIVEnv(lf, rf)
	case ivCondOr:
		lt, lf := a.refineCoreCond(c.lhs, env)
		rt, rf := a.refineCoreCond(c.rhs, lf)
		return joinIVEnv(lt, rt), rf
	case ivCondRel:
		if !a.isIntAtom(c.left) || !a.isIntAtom(c.right) {
			return env.clone(), env.clone()
		}
		lv, lok := a.evalCoreAtom(c.left, env)
		rv, rok := a.evalCoreAtom(c.right, env)
		if !lok || !rok {
			return env.clone(), env.clone()
		}
		tl, tr, fl, fr := interval.NarrowCompare(c.op, lv, rv)
		tEnv := env.clone()
		fEnv := env.clone()
		if tl.Bottom || tr.Bottom {
			tEnv = botIVEnv()
		} else {
			a.bindIfSymAtom(tEnv, c.left, tl)
			a.bindIfSymAtom(tEnv, c.right, tr)
		}
		if fl.Bottom || fr.Bottom {
			fEnv = botIVEnv()
		} else {
			a.bindIfSymAtom(fEnv, c.left, fl)
			a.bindIfSymAtom(fEnv, c.right, fr)
		}
		a.refineDiffCompareAtoms(c.op, c.left, c.right, tEnv, fEnv)
		if tEnv.unreachable {
			tEnv = botIVEnv()
		}
		if fEnv.unreachable {
			fEnv = botIVEnv()
		}
		return tEnv, fEnv
	}
	return env.clone(), env.clone()
}

func (a *ivAnalyzer) bindIfSymAtom(env *ivEnv, at CoreAtom, iv interval.Interval) {
	if at.Kind != CoreAtomSym || at.SymID <= 0 {
		return
	}
	sid := at.SymID
	if bound, hasB := a.declBounds[sid]; hasB {
		iv = interval.Meet(iv, bound)
	}
	if iv.Bottom {
		env.unreachable = true
		return
	}
	env.vals[sid] = iv
}

func (a *ivAnalyzer) refineDiffCompareAtoms(op string, lhs, rhs CoreAtom, tEnv, fEnv *ivEnv) {
	lx, c1, okL := a.extractAtomOffset(lhs, tEnv)
	ry, c2, okR := a.extractAtomOffset(rhs, tEnv)
	if !okL || !okR {
		return
	}
	// lhs = lx + c1, rhs = ry + c2.
	// lhs - rhs = (lx - ry) + (c1 - c2), so lhs <= rhs  <=>  lx - ry <= c2 - c1.
	diffXY := new(big.Int).Sub(c2, c1)
	diffYX := new(big.Int).Sub(c1, c2)
	one := ivBigOne
	switch op {
	case "==":
		tEnv.addDiffWithClosure(lx, ry, diffXY)
		tEnv.addDiffWithClosure(ry, lx, diffYX)
	case "!=":
		fEnv.addDiffWithClosure(lx, ry, diffXY)
		fEnv.addDiffWithClosure(ry, lx, diffYX)
	case "<=":
		tEnv.addDiffWithClosure(lx, ry, diffXY)
		fEnv.addDiffWithClosure(ry, lx, new(big.Int).Sub(diffYX, one))
	case "<":
		tEnv.addDiffWithClosure(lx, ry, new(big.Int).Sub(diffXY, one))
		fEnv.addDiffWithClosure(ry, lx, diffYX)
	case ">=":
		tEnv.addDiffWithClosure(ry, lx, diffYX)
		fEnv.addDiffWithClosure(lx, ry, new(big.Int).Sub(diffXY, one))
	case ">":
		tEnv.addDiffWithClosure(ry, lx, new(big.Int).Sub(diffYX, one))
		fEnv.addDiffWithClosure(lx, ry, diffXY)
	}
}

func (a *ivAnalyzer) evalCoreSubWithDiffs(lhs, rhs CoreAtom, lv, rv interval.Interval, env *ivEnv) (interval.Interval, interval.OpStatus) {
	res, st := interval.Sub(lv, rv)
	if lv.Bottom || rv.Bottom {
		return res, st
	}
	if lhs.Kind != CoreAtomSym || rhs.Kind != CoreAtomSym || lhs.SymID <= 0 || rhs.SymID <= 0 {
		return res, st
	}
	sx := lhs.SymID
	sy := rhs.SymID
	if sx == sy {
		return interval.Const(0), interval.StatusProved
	}
	ub, hasUB := env.diffs[diffKey{x: sx, y: sy}]
	rev, hasRev := env.diffs[diffKey{x: sy, y: sx}]
	if !hasUB && !hasRev {
		return res, st
	}
	mathLo := new(big.Int).Sub(lv.Lo, rv.Hi)
	mathHi := new(big.Int).Sub(lv.Hi, rv.Lo)
	tightened := false
	if hasUB && ub.Cmp(mathHi) < 0 {
		mathHi = ub
		tightened = true
	}
	if hasRev {
		lb := new(big.Int).Neg(rev)
		if lb.Cmp(mathLo) > 0 {
			mathLo = lb
			tightened = true
		}
	}
	if !tightened || mathLo.Cmp(mathHi) > 0 {
		return res, st
	}
	if mathLo.Cmp(ivMinI64Big) >= 0 && mathHi.Cmp(ivMaxI64Big) <= 0 {
		return interval.BigRange(mathLo, mathHi), interval.StatusProved
	}
	if mathHi.Cmp(ivMinI64Big) < 0 || mathLo.Cmp(ivMaxI64Big) > 0 {
		return interval.Bot(), interval.StatusAlwaysOverflow
	}
	clampedLo := mathLo
	if clampedLo.Cmp(ivMinI64Big) < 0 {
		clampedLo = ivMinI64Big
	}
	clampedHi := mathHi
	if clampedHi.Cmp(ivMaxI64Big) > 0 {
		clampedHi = ivMaxI64Big
	}
	return interval.BigRange(clampedLo, clampedHi), interval.StatusRuntimeChecked
}
