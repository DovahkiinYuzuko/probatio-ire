package checker

import (
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"sort"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/interval"
)

// ArithCertVersion identifies the Proof-Carrying Arithmetic JSON schema version.
const ArithCertVersion = 1

// ArithCertIV encodes an arbitrary-precision closed integer interval (or bottom).
type ArithCertIV struct {
	Bottom bool   `json:"bottom"`
	Lo     string `json:"lo,omitempty"`
	Hi     string `json:"hi,omitempty"`
}

// ArithCertVal binds a variable id to an interval.
type ArithCertVal struct {
	Var int         `json:"var"`
	IV  ArithCertIV `json:"iv"`
}

// ArithCertDiff encodes a DBM difference constraint x - y <= c.
type ArithCertDiff struct {
	X int    `json:"x"`
	Y int    `json:"y"`
	C string `json:"c"`
}

// ArithCertEnv encodes a combined interval + DBM abstract environment.
type ArithCertEnv struct {
	Unreachable bool            `json:"unreachable"`
	Vals        []ArithCertVal  `json:"vals"`
	Diffs       []ArithCertDiff `json:"diffs"`
}

// ArithCertStmt encodes a single node of the Lean 4 CertStmt proof tree.
type ArithCertStmt struct {
	Kind    string         `json:"kind"`
	Dst     int            `json:"dst,omitempty"`
	Src     int            `json:"src,omitempty"`
	Val     string         `json:"val,omitempty"`
	Op      string         `json:"op,omitempty"`
	LHS     int            `json:"lhs,omitempty"`
	RHS     int            `json:"rhs,omitempty"`
	Claimed string         `json:"claimed,omitempty"`
	S1      *ArithCertStmt `json:"s1,omitempty"`
	S2      *ArithCertStmt `json:"s2,omitempty"`
	Then    *ArithCertStmt `json:"then,omitempty"`
	Else    *ArithCertStmt `json:"else,omitempty"`
	HeadInv *ArithCertEnv  `json:"head_inv,omitempty"`
	Body    *ArithCertStmt `json:"body,omitempty"`
}

// ArithCertFunc holds the certificate for a single Probatio Ire function/flow.
type ArithCertFunc struct {
	Name              string         `json:"name"`
	Supported         bool           `json:"supported"`
	UnsupportedReason string         `json:"unsupported_reason,omitempty"`
	Entry             ArithCertEnv   `json:"entry"`
	Body              *ArithCertStmt `json:"body,omitempty"`
}

// ArithCert is the top-level Proof-Carrying Arithmetic certificate document.
type ArithCert struct {
	Version        int               `json:"version"`
	ManifestSHA256 string            `json:"manifest_sha256"`
	GoSources      map[string]string `json:"go_sources,omitempty"`
	Funcs          []ArithCertFunc   `json:"funcs"`
}

// BuildArithCert constructs a Proof-Carrying Arithmetic certificate for cp bound to manifestSHA256.
func BuildArithCert(cp *CheckedProgram, manifestSHA256 string) *ArithCert {
	cert := &ArithCert{
		Version:        ArithCertVersion,
		ManifestSHA256: manifestSHA256,
		Funcs:          []ArithCertFunc{},
	}
	if cp == nil {
		return cert
	}
	names := make([]string, len(cp.FuncOrder))
	copy(names, cp.FuncOrder)
	sort.Strings(names)
	for _, name := range names {
		if fn, ok := cp.arithCertFuncs[name]; ok && fn != nil {
			cert.Funcs = append(cert.Funcs, *fn)
		} else {
			cert.Funcs = append(cert.Funcs, ArithCertFunc{
				Name:              name,
				Supported:         false,
				UnsupportedReason: "interval certificate not recorded for function",
				Entry:             ArithCertEnv{Unreachable: false, Vals: []ArithCertVal{}, Diffs: []ArithCertDiff{}},
			})
		}
	}
	return cert
}

// FormatArithCertJSON encodes cert as deterministic formatted JSON.
func FormatArithCertJSON(cert *ArithCert) ([]byte, error) {
	b, err := json.MarshalIndent(cert, "", "  ")
	if err != nil {
		return nil, err
	}
	return append(b, '\n'), nil
}

func ivToCertIV(iv interval.Interval) ArithCertIV {
	if iv.Bottom {
		return ArithCertIV{Bottom: true}
	}
	return ArithCertIV{Bottom: false, Lo: iv.Lo.String(), Hi: iv.Hi.String()}
}

func envToCertEnv(e *ivEnv) ArithCertEnv {
	if e == nil || e.unreachable {
		return ArithCertEnv{Unreachable: true, Vals: []ArithCertVal{}, Diffs: []ArithCertDiff{}}
	}
	vKeys := make([]int, 0, len(e.vals))
	for k := range e.vals {
		vKeys = append(vKeys, k)
	}
	sort.Ints(vKeys)
	vals := make([]ArithCertVal, 0, len(vKeys))
	for _, k := range vKeys {
		vals = append(vals, ArithCertVal{Var: k, IV: ivToCertIV(e.vals[k])})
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
	diffs := make([]ArithCertDiff, 0, len(dKeys))
	for _, k := range dKeys {
		diffs = append(diffs, ArithCertDiff{X: k.x, Y: k.y, C: e.diffs[k].String()})
	}
	return ArithCertEnv{Unreachable: false, Vals: vals, Diffs: diffs}
}

type pendingTemp struct {
	kind string // "binop", "neg", "cmp"
	op   string
	lhs  CoreAtom
	rhs  CoreAtom
	src  ast.Expr
}

type certLowerer struct {
	a          *ivAnalyzer
	loopHeads  map[*CoreStmt]*ivEnv
	nextSynth  int
	entryConst map[int]string
	temps      map[string]pendingTemp
}

func findMaxSymIDInStmts(stmts []CoreStmt, maxID int) int {
	for i := range stmts {
		st := &stmts[i]
		if st.DestSym > maxID {
			maxID = st.DestSym
		}
		if st.IterSym > maxID {
			maxID = st.IterSym
		}
		for _, arg := range st.Args {
			if arg.SymID > maxID {
				maxID = arg.SymID
			}
		}
		maxID = findMaxSymIDInStmts(st.RHSPrep, maxID)
		maxID = findMaxSymIDInStmts(st.LoopPrep, maxID)
		maxID = findMaxSymIDInStmts(st.Body, maxID)
		maxID = findMaxSymIDInStmts(st.Else, maxID)
		for j := range st.Branches {
			if st.Branches[j].Cond.SymID > maxID {
				maxID = st.Branches[j].Cond.SymID
			}
			maxID = findMaxSymIDInStmts(st.Branches[j].Prep, maxID)
			maxID = findMaxSymIDInStmts(st.Branches[j].Body, maxID)
		}
		for j := range st.Arms {
			if st.Arms[j].BindSym > maxID {
				maxID = st.Arms[j].BindSym
			}
			maxID = findMaxSymIDInStmts(st.Arms[j].Body, maxID)
		}
	}
	return maxID
}

func seqStmt(a, b *ArithCertStmt) *ArithCertStmt {
	if a == nil || a.Kind == "skip" {
		if b == nil {
			return &ArithCertStmt{Kind: "skip"}
		}
		return b
	}
	if b == nil || b.Kind == "skip" {
		return a
	}
	return &ArithCertStmt{Kind: "seq", S1: a, S2: b}
}

func (l *certLowerer) synthConst(val *big.Int) (int, *ArithCertStmt, error) {
	if !val.IsInt64() {
		return 0, nil, fmt.Errorf("constant %s outside int64", val.String())
	}
	id := l.nextSynth
	l.nextSynth++
	s := val.String()
	return id, &ArithCertStmt{Kind: "assign_const", Dst: id, Val: s}, nil
}

func (l *certLowerer) atomToVar(at CoreAtom, emitPrefix bool) (int, *ArithCertStmt, error) {
	var v *big.Int
	switch at.Kind {
	case CoreAtomSym:
		if at.SymID <= 0 || !l.a.isIntType(at.Type) {
			return 0, nil, fmt.Errorf("non-integer or unresolved symbol %s", at.String())
		}
		return at.SymID, nil, nil
	case CoreAtomLit:
		if at.Lit.Kind != ast.LitInt {
			return 0, nil, fmt.Errorf("non-integer literal %s", at.String())
		}
		v = big.NewInt(at.Lit.Int)
	case CoreAtomConst:
		if at.Const == nil || at.Const.Kind != ast.LitInt {
			return 0, nil, fmt.Errorf("non-integer constant %s", at.String())
		}
		v = big.NewInt(at.Const.Int)
	default:
		return 0, nil, fmt.Errorf("unsupported operand atom %s", at.String())
	}
	if !v.IsInt64() {
		return 0, nil, fmt.Errorf("constant %s outside int64", v.String())
	}
	if emitPrefix {
		return l.synthConst(v)
	}
	// Loop guard constant: pinned in entry and every enclosing/inner loop head_inv.
	id := l.nextSynth
	l.nextSynth++
	l.entryConst[id] = v.String()
	return id, nil, nil
}

func (l *certLowerer) claimedStatus(src ast.Expr) string {
	if src == nil {
		return string(interval.StatusRuntimeChecked)
	}
	if st, ok := l.a.opStatus[src]; ok {
		return string(st)
	}
	return string(interval.StatusRuntimeChecked)
}

func (l *certLowerer) lowerBlock(stmts []CoreStmt) (*ArithCertStmt, error) {
	cur := &ArithCertStmt{Kind: "skip"}
	for i := range stmts {
		s, err := l.lowerStmt(&stmts[i])
		if err != nil {
			return nil, err
		}
		cur = seqStmt(cur, s)
	}
	return cur, nil
}

func (l *certLowerer) lowerStmt(st *CoreStmt) (*ArithCertStmt, error) {
	switch st.Op {
	case CoreOpReturn:
		if len(st.Args) == 0 || st.Args[0].Kind == CoreAtomUnit {
			return &ArithCertStmt{Kind: "skip"}, nil
		}
		if st.Args[0].Kind == CoreAtomSym && l.a.isIntType(st.Args[0].Type) {
			return &ArithCertStmt{Kind: "skip"}, nil
		}
		if st.Args[0].Kind == CoreAtomLit && st.Args[0].Lit.Kind == ast.LitInt {
			return &ArithCertStmt{Kind: "skip"}, nil
		}
		return nil, fmt.Errorf("unsupported return operand %s", st.Args[0].String())

	case CoreOpBinary:
		if st.Dest == "" || len(st.Args) < 2 {
			return nil, fmt.Errorf("malformed binary op")
		}
		switch st.Text {
		case "+", "-", "*", "/", "%":
			l.temps[st.Dest] = pendingTemp{
				kind: "binop",
				op:   st.Text,
				lhs:  st.Args[0],
				rhs:  st.Args[1],
				src:  st.SourceExpr,
			}
			return &ArithCertStmt{Kind: "skip"}, nil
		case "==", "!=", "<", "<=", ">", ">=":
			l.temps[st.Dest] = pendingTemp{
				kind: "cmp",
				op:   st.Text,
				lhs:  st.Args[0],
				rhs:  st.Args[1],
				src:  st.SourceExpr,
			}
			return &ArithCertStmt{Kind: "skip"}, nil
		default:
			return nil, fmt.Errorf("unsupported binary operator %q", st.Text)
		}

	case CoreOpUnary:
		if st.Dest == "" || len(st.Args) < 1 {
			return nil, fmt.Errorf("malformed unary op")
		}
		if st.Text == "-" {
			l.temps[st.Dest] = pendingTemp{
				kind: "neg",
				op:   "-",
				lhs:  st.Args[0],
				src:  st.SourceExpr,
			}
			return &ArithCertStmt{Kind: "skip"}, nil
		}
		return nil, fmt.Errorf("unsupported unary operator %q", st.Text)

	case CoreOpBind, CoreOpAssign:
		if st.DestSym <= 0 || !l.a.isIntType(st.Type) {
			return nil, fmt.Errorf("unsupported non-integer binding/assignment to %q", st.Dest)
		}
		prefix, err := l.lowerBlock(st.RHSPrep)
		if err != nil {
			return nil, err
		}
		if len(st.Args) != 1 {
			return nil, fmt.Errorf("unsupported assignment arity for %q", st.Dest)
		}
		rhs := st.Args[0]
		if rhs.Kind == CoreAtomTemp {
			pt, ok := l.temps[rhs.Name]
			if !ok {
				return nil, fmt.Errorf("unresolved temporary %q in assignment", rhs.Name)
			}
			delete(l.temps, rhs.Name)
			switch pt.kind {
			case "binop":
				lID, lPre, err := l.atomToVar(pt.lhs, true)
				if err != nil {
					return nil, err
				}
				rID, rPre, err := l.atomToVar(pt.rhs, true)
				if err != nil {
					return nil, err
				}
				opStmt := &ArithCertStmt{
					Kind:    "assign_binop",
					Dst:     st.DestSym,
					Op:      pt.op,
					LHS:     lID,
					RHS:     rID,
					Claimed: l.claimedStatus(pt.src),
				}
				return seqStmt(seqStmt(seqStmt(prefix, lPre), rPre), opStmt), nil
			case "neg":
				sID, sPre, err := l.atomToVar(pt.lhs, true)
				if err != nil {
					return nil, err
				}
				opStmt := &ArithCertStmt{
					Kind:    "assign_neg",
					Dst:     st.DestSym,
					Src:     sID,
					Claimed: l.claimedStatus(pt.src),
				}
				return seqStmt(seqStmt(prefix, sPre), opStmt), nil
			default:
				return nil, fmt.Errorf("unsupported temporary kind %q in assignment", pt.kind)
			}
		}
		switch rhs.Kind {
		case CoreAtomLit:
			if rhs.Lit.Kind != ast.LitInt {
				return nil, fmt.Errorf("non-integer literal in assignment to %q", st.Dest)
			}
			return seqStmt(prefix, &ArithCertStmt{
				Kind: "assign_const",
				Dst:  st.DestSym,
				Val:  big.NewInt(rhs.Lit.Int).String(),
			}), nil
		case CoreAtomConst:
			if rhs.Const == nil || rhs.Const.Kind != ast.LitInt {
				return nil, fmt.Errorf("non-integer const in assignment to %q", st.Dest)
			}
			return seqStmt(prefix, &ArithCertStmt{
				Kind: "assign_const",
				Dst:  st.DestSym,
				Val:  big.NewInt(rhs.Const.Int).String(),
			}), nil
		case CoreAtomSym:
			if rhs.SymID <= 0 || !l.a.isIntType(rhs.Type) {
				return nil, fmt.Errorf("non-integer source symbol %s", rhs.String())
			}
			return seqStmt(prefix, &ArithCertStmt{
				Kind: "assign_var",
				Dst:  st.DestSym,
				Src:  rhs.SymID,
			}), nil
		default:
			return nil, fmt.Errorf("unsupported rhs atom %s in assignment", rhs.String())
		}

	case CoreOpBlock:
		return l.lowerBlock(st.Body)

	case CoreOpIf:
		if len(st.Branches) != 1 {
			return nil, fmt.Errorf("multi-branch else-if chain not supported in arith-cert v1")
		}
		br := &st.Branches[0]
		prepStmt, err := l.lowerBlock(br.Prep)
		if err != nil {
			return nil, err
		}
		if br.Cond.Kind != CoreAtomTemp {
			return nil, fmt.Errorf("non-comparison if condition %s", br.Cond.String())
		}
		pt, ok := l.temps[br.Cond.Name]
		if !ok || pt.kind != "cmp" {
			return nil, fmt.Errorf("if condition %q is not a simple integer comparison", br.Cond.Name)
		}
		delete(l.temps, br.Cond.Name)
		lID, lPre, err := l.atomToVar(pt.lhs, true)
		if err != nil {
			return nil, err
		}
		rID, rPre, err := l.atomToVar(pt.rhs, true)
		if err != nil {
			return nil, err
		}
		thenStmt, err := l.lowerBlock(br.Body)
		if err != nil {
			return nil, err
		}
		elseStmt, err := l.lowerBlock(st.Else)
		if err != nil {
			return nil, err
		}
		ite := &ArithCertStmt{
			Kind: "ite_cmp",
			Op:   pt.op,
			LHS:  lID,
			RHS:  rID,
			Then: thenStmt,
			Else: elseStmt,
		}
		return seqStmt(seqStmt(seqStmt(prepStmt, lPre), rPre), ite), nil

	case CoreOpWhile:
		headEnv, ok := l.loopHeads[st]
		if !ok {
			return nil, fmt.Errorf("missing recorded loop head invariant")
		}
		if len(st.Args) != 1 || st.Args[0].Kind != CoreAtomTemp {
			return nil, fmt.Errorf("while condition is not a simple integer comparison")
		}
		// Only accept simple comparison in LoopPrep (no side-effecting statements before guard).
		if len(st.LoopPrep) != 1 || st.LoopPrep[0].Op != CoreOpBinary {
			return nil, fmt.Errorf("complex while LoopPrep is not supported in arith-cert v1")
		}
		cmpStmt := &st.LoopPrep[0]
		if len(cmpStmt.Args) != 2 || cmpStmt.Dest == "" || cmpStmt.Dest != st.Args[0].Name {
			return nil, fmt.Errorf("while LoopPrep comparison does not match loop condition temp")
		}
		switch cmpStmt.Text {
		case "==", "!=", "<", "<=", ">", ">=":
		default:
			return nil, fmt.Errorf("unsupported while comparison %q", cmpStmt.Text)
		}
		lID, _, err := l.atomToVar(cmpStmt.Args[0], false)
		if err != nil {
			return nil, err
		}
		rID, _, err := l.atomToVar(cmpStmt.Args[1], false)
		if err != nil {
			return nil, err
		}
		bodyStmt, err := l.lowerBlock(st.Body)
		if err != nil {
			return nil, err
		}
		headJSON := envToCertEnv(headEnv)
		return &ArithCertStmt{
			Kind:    "while_cmp",
			Op:      cmpStmt.Text,
			LHS:     lID,
			RHS:     rID,
			HeadInv: &headJSON,
			Body:    bodyStmt,
		}, nil

	default:
		return nil, fmt.Errorf("unsupported Core IR statement op=%d (%q)", st.Op, st.Text)
	}
}

func (a *ivAnalyzer) buildFuncArithCert(cf *CoreFunc, entry *ivEnv, loopHeads map[*CoreStmt]*ivEnv) *ArithCertFunc {
	entryJSON := envToCertEnv(entry)
	// Reject functions with non-integer parameters conservatively when not modelled.
	for _, p := range cf.Params {
		if !a.isIntType(p.Type) {
			return &ArithCertFunc{
				Name:              cf.Name,
				Supported:         false,
				UnsupportedReason: fmt.Sprintf("parameter %q has non-integer type %s", p.Name, p.Type.String()),
				Entry:             entryJSON,
			}
		}
	}
	maxID := 0
	for _, p := range cf.Params {
		if p.SymID > maxID {
			maxID = p.SymID
		}
	}
	maxID = findMaxSymIDInStmts(cf.Body, maxID)
	l := &certLowerer{
		a:          a,
		loopHeads:  loopHeads,
		nextSynth:  maxID + 1,
		entryConst: make(map[int]string),
		temps:      make(map[string]pendingTemp),
	}
	bodyStmt, err := l.lowerBlock(cf.Body)
	if err != nil {
		return &ArithCertFunc{
			Name:              cf.Name,
			Supported:         false,
			UnsupportedReason: err.Error(),
			Entry:             entryJSON,
		}
	}
	if len(l.temps) != 0 {
		names := make([]string, 0, len(l.temps))
		for k := range l.temps {
			names = append(names, k)
		}
		sort.Strings(names)
		return &ArithCertFunc{
			Name:              cf.Name,
			Supported:         false,
			UnsupportedReason: fmt.Sprintf("unconsumed temporary arithmetic/comparison op(s): %v", names),
			Entry:             entryJSON,
		}
	}
	// Pin loop-guard synthetic constants in entry and every nested while head_inv.
	var constIDs []int
	for id := range l.entryConst {
		constIDs = append(constIDs, id)
	}
	sort.Ints(constIDs)
	if !entryJSON.Unreachable {
		for _, id := range constIDs {
			s := l.entryConst[id]
			entryJSON.Vals = append(entryJSON.Vals, ArithCertVal{
				Var: id,
				IV:  ArithCertIV{Bottom: false, Lo: s, Hi: s},
			})
		}
	}
	var ensureConstsInLoop func(s *ArithCertStmt)
	ensureConstsInLoop = func(s *ArithCertStmt) {
		if s == nil {
			return
		}
		if s.Kind == "while_cmp" && s.HeadInv != nil && !s.HeadInv.Unreachable {
			have := make(map[int]bool, len(s.HeadInv.Vals))
			for _, v := range s.HeadInv.Vals {
				have[v.Var] = true
			}
			for _, id := range constIDs {
				if !have[id] {
					s.HeadInv.Vals = append(s.HeadInv.Vals, ArithCertVal{
						Var: id,
						IV:  ArithCertIV{Bottom: false, Lo: l.entryConst[id], Hi: l.entryConst[id]},
					})
				}
			}
		}
		ensureConstsInLoop(s.S1)
		ensureConstsInLoop(s.S2)
		ensureConstsInLoop(s.Then)
		ensureConstsInLoop(s.Else)
		ensureConstsInLoop(s.Body)
	}
	ensureConstsInLoop(bodyStmt)

	for _, v := range entryJSON.Vals {
		if !v.IV.Bottom {
			lo, ok1 := new(big.Int).SetString(v.IV.Lo, 10)
			hi, ok2 := new(big.Int).SetString(v.IV.Hi, 10)
			if !ok1 || !ok2 || lo.Cmp(big.NewInt(math.MinInt64)) < 0 || hi.Cmp(big.NewInt(math.MaxInt64)) > 0 {
				return &ArithCertFunc{
					Name:              cf.Name,
					Supported:         false,
					UnsupportedReason: "entry interval exceeds int64 bounds",
					Entry:             entryJSON,
				}
			}
		}
	}
	return &ArithCertFunc{
		Name:      cf.Name,
		Supported: true,
		Entry:     entryJSON,
		Body:      bodyStmt,
	}
}
