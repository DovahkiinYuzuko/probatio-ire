// Package smt translates eligible straight-line pure Probatio Ire functions into
// portable SMT-LIB2 ((_ BitVec 64) with 128-bit sign-extended overflow bounds)
// verification conditions and optionally checks them via an external solver (e.g. Z3).
package smt

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

const prelude = `(set-logic QF_BV)
(define-fun min_i64_128 () (_ BitVec 128) #xffffffffffffffff8000000000000000)
(define-fun max_i64_128 () (_ BitVec 128) #x00000000000000007fffffffffffffff)
(define-fun in_i64 ((x (_ BitVec 128))) Bool
  (and (bvsge x min_i64_128) (bvsle x max_i64_128)))
(define-fun sext64 ((x (_ BitVec 64))) (_ BitVec 128)
  ((_ sign_extend 64) x))
(define-fun add_ok ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (in_i64 (bvadd (sext64 a) (sext64 b))))
(define-fun sub_ok ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (in_i64 (bvsub (sext64 a) (sext64 b))))
(define-fun mul_ok ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (in_i64 (bvmul (sext64 a) (sext64 b))))
(define-fun neg_ok ((a (_ BitVec 64))) Bool
  (not (= a #x8000000000000000)))
(define-fun div_ok ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (and (not (= b #x0000000000000000))
       (not (and (= a #x8000000000000000) (= b #xffffffffffffffff)))))
(define-fun mod_ok ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (div_ok a b))
`

// VC represents a single safety verification condition inside a pure function.
type VC struct {
	ID      string `json:"id"`
	Kind    string `json:"kind"` // "overflow", "div_zero", "return_range"
	Op      string `json:"op,omitempty"`
	File    string `json:"file"`
	Line    int    `json:"line"`
	Col     int    `json:"col"`
	Formula string `json:"formula"`
}

// FuncUnit holds the generated SMT-LIB2 encoding for one pure function.
type FuncUnit struct {
	Name        string   `json:"name"`
	Supported   bool     `json:"supported"`
	Reasons     []string `json:"reasons,omitempty"`
	ParamNames  []string `json:"param_names,omitempty"`
	ParamSMT    []string `json:"-"`
	ParamTypes  []string `json:"-"`
	Decls       []string `json:"-"`
	Assumptions []string `json:"-"`
	VCs         []VC     `json:"vcs,omitempty"`
	Script      string   `json:"-"`
	Logic       string   `json:"-"` // empty defaults to "QF_BV"
}

// VCResult holds the outcome of discharging a single VC with an external solver.
type VCResult struct {
	ID             string            `json:"id"`
	Kind           string            `json:"kind"`
	Op             string            `json:"op,omitempty"`
	File           string            `json:"file"`
	Line           int               `json:"line"`
	Status         string            `json:"status"` // "PROVED", "COUNTEREXAMPLE", "UNVERIFIED"
	Counterexample map[string]string `json:"counterexample,omitempty"`
	Detail         string            `json:"detail,omitempty"`
}

// FuncResult summarizes solver checking for one pure function.
type FuncResult struct {
	Name          string     `json:"name"`
	Status        string     `json:"status"` // "PROVED", "COUNTEREXAMPLE", "UNVERIFIED"
	Supported     bool       `json:"supported"`
	Reasons       []string   `json:"reasons,omitempty"`
	VCCount       int        `json:"vc_count"`
	Results       []VCResult `json:"results,omitempty"`
	SolverVersion string     `json:"solver_version,omitempty"`
	SolverFlags   []string   `json:"solver_flags,omitempty"`
	SolverSeed    *int       `json:"solver_seed,omitempty"`
}

func bv64(v int64) string {
	return fmt.Sprintf("#x%016x", uint64(v))
}

func smtSym(prefix string, id int) string {
	return fmt.Sprintf("%s_%d", prefix, id)
}

func typeConstraintExpr(sym string, t *types.Type) (string, bool) {
	if t == nil {
		return "", false
	}
	if t.Kind == types.KInt {
		return "true", true
	}
	if t.Kind == types.TBool.Kind {
		return "true", true
	}
	if t.Kind == types.KNamed && t.Base == types.KInt {
		if t.IsUnion {
			if len(t.Literals) == 0 {
				return "false", true
			}
			var parts []string
			for _, l := range t.Literals {
				parts = append(parts, fmt.Sprintf("(= %s %s)", sym, bv64(l.Int)))
			}
			if len(parts) == 1 {
				return parts[0], true
			}
			return "(or " + strings.Join(parts, " ") + ")", true
		}
		var parts []string
		for _, c := range t.Constraints {
			if c.Kind == "range" && !c.IsFloat {
				parts = append(parts, fmt.Sprintf("(and (bvsge %s %s) (bvsle %s %s))", sym, bv64(c.MinInt), sym, bv64(c.MaxInt)))
			} else {
				return "", false
			}
		}
		if len(parts) == 0 {
			return "true", true
		}
		if len(parts) == 1 {
			return parts[0], true
		}
		return "(and " + strings.Join(parts, " ") + ")", true
	}
	return "", false
}

func smtSort(t *types.Type) (string, bool) {
	if t == nil {
		return "", false
	}
	pk := t.PrimitiveKind()
	switch pk {
	case types.KInt:
		return "(_ BitVec 64)", true
	case types.KBool:
		return "Bool", true
	default:
		return "", false
	}
}

type encoder struct {
	cp          *checker.CheckedProgram
	fi          *checker.FuncInfo
	seq         int
	vcSeq       int
	decls       []string
	assumptions []string
	vcs         []VC
	reasons     []string
	reasonSet   map[string]bool
	symSort     map[int]string
	symType     map[int]*types.Type
	retSort     string
	hasRetVal   bool
}

func (e *encoder) unsup(msg string) {
	if !e.reasonSet[msg] {
		e.reasonSet[msg] = true
		e.reasons = append(e.reasons, msg)
	}
}

func (e *encoder) fresh(prefix, sortName, expr string) string {
	e.seq++
	name := smtSym(prefix, e.seq)
	e.decls = append(e.decls, fmt.Sprintf("(declare-const %s %s)", name, sortName))
	if expr != "" {
		e.assumptions = append(e.assumptions, fmt.Sprintf("(assert (= %s %s))", name, expr))
	}
	return name
}

func (e *encoder) addVC(pos ast.Pos, kind, op, pathCond, pred string) {
	e.vcSeq++
	formula := pred
	if pathCond != "true" {
		formula = fmt.Sprintf("(=> %s %s)", pathCond, pred)
	}
	e.vcs = append(e.vcs, VC{
		ID:      fmt.Sprintf("%s_vc_%d", e.fi.Decl.Name, e.vcSeq),
		Kind:    kind,
		Op:      op,
		File:    filepath.Base(pos.File),
		Line:    pos.Line,
		Col:     pos.Col,
		Formula: formula,
	})
}

type state struct {
	vars     map[int]string
	temps    map[string]string
	returned string // Bool SMT expr
	retVal   string // SMT expr matching retSort
}

func (s *state) clone() *state {
	c := &state{
		vars:     make(map[int]string, len(s.vars)),
		temps:    make(map[string]string, len(s.temps)),
		returned: s.returned,
		retVal:   s.retVal,
	}
	for k, v := range s.vars {
		c.vars[k] = v
	}
	for k, v := range s.temps {
		c.temps[k] = v
	}
	return c
}

func smtAnd(a, b string) string {
	if a == "true" {
		return b
	}
	if b == "true" {
		return a
	}
	if a == "false" || b == "false" {
		return "false"
	}
	return fmt.Sprintf("(and %s %s)", a, b)
}

func smtOr(a, b string) string {
	if a == "false" {
		return b
	}
	if b == "false" {
		return a
	}
	if a == "true" || b == "true" {
		return "true"
	}
	return fmt.Sprintf("(or %s %s)", a, b)
}

func smtNot(a string) string {
	if a == "true" {
		return "false"
	}
	if a == "false" {
		return "true"
	}
	return fmt.Sprintf("(not %s)", a)
}

func (s *state) activeCond(pc string) string {
	return smtAnd(pc, smtNot(s.returned))
}

// EmitFunction builds the SMT-LIB2 encoding for a named pure function.
func EmitFunction(cp *checker.CheckedProgram, fnName string) (*FuncUnit, error) {
	fi, ok := cp.Funcs[fnName]
	if !ok {
		return nil, fmt.Errorf("function %q not found", fnName)
	}
	unit := &FuncUnit{Name: fnName}
	if fi.Decl.IsFlow {
		unit.Supported = false
		unit.Reasons = []string{"effectful flow (use `probatio-ire prove` for state-transition verification)"}
		unit.Script = renderScript(unit)
		return unit, nil
	}
	enc := &encoder{
		cp:        cp,
		fi:        fi,
		reasonSet: make(map[string]bool),
		symSort:   make(map[int]string),
		symType:   make(map[int]*types.Type),
	}
	st := &state{vars: make(map[int]string), temps: make(map[string]string), returned: "false"}

	if fi.Return.Kind != types.KUnit {
		rs, ok := smtSort(fi.Return)
		if !ok {
			enc.unsup(fmt.Sprintf("unsupported return type %s", fi.Return.String()))
		} else {
			enc.retSort = rs
			enc.hasRetVal = true
			if rs == "Bool" {
				st.retVal = "false"
			} else {
				st.retVal = bv64(0)
			}
		}
	}

	for i := range fi.Decl.Params {
		p := &fi.Decl.Params[i]
		pt := fi.Params[i]
		sortName, ok := smtSort(pt)
		if !ok {
			enc.unsup(fmt.Sprintf("unsupported parameter %q of type %s", p.Name, pt.String()))
			continue
		}
		pname := fmt.Sprintf("param_%s", sanitizeIdent(p.Name))
		enc.decls = append(enc.decls, fmt.Sprintf("(declare-const %s %s)", pname, sortName))
		unit.ParamNames = append(unit.ParamNames, p.Name)
		unit.ParamSMT = append(unit.ParamSMT, pname)
		unit.ParamTypes = append(unit.ParamTypes, sortName)
		if cond, ok := typeConstraintExpr(pname, pt); ok && cond != "true" {
			enc.assumptions = append(enc.assumptions, fmt.Sprintf("(assert %s)", cond))
		} else if !ok {
			enc.unsup(fmt.Sprintf("unsupported constraint on parameter %q (%s)", p.Name, pt.String()))
		}
		if sid, has := cp.DeclSymID[p]; has {
			st.vars[sid] = pname
			enc.symSort[sid] = sortName
			enc.symType[sid] = pt
		}
	}

	if len(enc.reasons) == 0 {
		if cp.Core == nil || cp.Core.Funcs[fnName] == nil {
			enc.unsup("missing Core IR for function " + fnName)
		} else {
			enc.encodeCoreStmts(cp.Core.Funcs[fnName].Body, "true", st)
		}
	}
	if len(enc.reasons) > 0 {
		unit.Supported = false
		unit.Reasons = enc.reasons
		unit.Script = renderScript(unit)
		return unit, nil
	}
	unit.Supported = true
	unit.Decls = enc.decls
	unit.Assumptions = enc.assumptions
	unit.VCs = enc.vcs
	unit.Script = renderScript(unit)
	return unit, nil
}

// EmitProgram generates SMT-LIB2 units for all pure functions in deterministic order.
func EmitProgram(cp *checker.CheckedProgram) []*FuncUnit {
	var units []*FuncUnit
	for _, name := range cp.FuncOrder {
		fi := cp.Funcs[name]
		if fi == nil || fi.Decl.IsFlow {
			continue
		}
		u, err := EmitFunction(cp, name)
		if err == nil {
			units = append(units, u)
		}
	}
	return units
}

// CombineScripts concatenates multiple units into a single human-readable .smt2 document.
func CombineScripts(units []*FuncUnit) string {
	var b strings.Builder
	b.WriteString("; Generated by probatio-ire emit-smt (QF_BV with 128-bit sign-extended int64 overflow checks)\n")
	b.WriteString(prelude)
	for _, u := range units {
		b.WriteString("\n; ============================================================\n")
		b.WriteString(fmt.Sprintf("; fn %s\n", sanitizeSMTComment(u.Name)))
		b.WriteString("; ============================================================\n")
		b.WriteString(u.Script)
	}
	return b.String()
}

func sanitizeSMTComment(s string) string {
	s = strings.ReplaceAll(s, "\r", " ")
	s = strings.ReplaceAll(s, "\n", " ")
	return s
}

func renderScript(u *FuncUnit) string {
	var b strings.Builder
	if !u.Supported {
		for _, r := range u.Reasons {
			b.WriteString("; UNSUPPORTED: " + sanitizeSMTComment(r) + "\n")
		}
		return b.String()
	}
	b.WriteString("(push 1)\n")
	b.WriteString(fmt.Sprintf("; fn %s (%d verification condition(s))\n", sanitizeSMTComment(u.Name), len(u.VCs)))
	for _, d := range u.Decls {
		b.WriteString(d + "\n")
	}
	for _, a := range u.Assumptions {
		b.WriteString(a + "\n")
	}
	for _, vc := range u.VCs {
		b.WriteString(fmt.Sprintf("; VC %s [%s %s] at %s:%d:%d\n",
			sanitizeSMTComment(vc.ID), sanitizeSMTComment(vc.Kind), sanitizeSMTComment(vc.Op),
			sanitizeSMTComment(vc.File), vc.Line, vc.Col))
		b.WriteString("(push 1)\n")
		b.WriteString(fmt.Sprintf("(assert (not %s))\n", vc.Formula))
		b.WriteString("(check-sat)\n")
		b.WriteString("(pop 1)\n")
	}
	b.WriteString("(pop 1)\n")
	return b.String()
}

const defaultVCTimeout = 15 * time.Second

var bvPreludeHelpers = strings.TrimPrefix(prelude, "(set-logic QF_BV)\n")

func unitPrelude(u *FuncUnit) string {
	if u == nil || u.Logic == "" || u.Logic == "QF_BV" {
		return prelude
	}
	if u.Logic == "QF_SLIA" {
		return "(set-logic QF_SLIA)\n"
	}
	return "(set-logic " + u.Logic + ")\n" + bvPreludeHelpers
}

// StandaloneScript renders a full self-contained SMT-LIB2 document (including logic & prelude) for one unit.
func StandaloneScript(u *FuncUnit) string {
	if !u.Supported {
		return "; fn " + sanitizeSMTComment(u.Name) + "\n" + u.Script
	}
	return unitPrelude(u) + u.Script
}

func renderUnitHeader(u *FuncUnit, kind string) string {
	var b strings.Builder
	b.WriteString("(set-option :produce-models true)\n")
	if kind == "z3" {
		b.WriteString("(set-option :smt.random_seed 0)\n")
	}
	b.WriteString(unitPrelude(u))
	for _, d := range u.Decls {
		b.WriteString(d + "\n")
	}
	for _, a := range u.Assumptions {
		b.WriteString(a + "\n")
	}
	return b.String()
}

func renderSingleVCQuery(u *FuncUnit, vc VC, kind string, withValues bool) string {
	var b strings.Builder
	b.WriteString(renderUnitHeader(u, kind))
	b.WriteString(fmt.Sprintf("(assert (not %s))\n", vc.Formula))
	b.WriteString("(check-sat)\n")
	if withValues && len(u.ParamSMT) > 0 {
		b.WriteString("(get-value (" + strings.Join(u.ParamSMT, " ") + "))\n")
	}
	return b.String()
}

func normalizeBinaryBase(p string) string {
	p = strings.TrimSpace(p)
	if i := strings.LastIndexAny(p, `/\`); i >= 0 {
		p = p[i+1:]
	}
	return strings.TrimSuffix(strings.ToLower(p), ".exe")
}

var canonicalVersionSuffixRe = regexp.MustCompile(`^[0-9]+(\.[0-9]+)*$`)

func matchCanonicalSolver(base, canon string) bool {
	base = strings.TrimSuffix(strings.ToLower(strings.TrimSpace(base)), ".exe")
	canon = strings.ToLower(strings.TrimSpace(canon))
	if base == canon {
		return true
	}
	if strings.HasPrefix(base, canon+"-") || strings.HasPrefix(base, canon+".") {
		return canonicalVersionSuffixRe.MatchString(base[len(canon)+1:])
	}
	return false
}

func solverSpec(solverBin string) (kind string, flags []string, seed *int, incremental bool) {
	base := normalizeBinaryBase(solverBin)
	switch {
	case matchCanonicalSolver(base, "z3"):
		s := 0
		return "z3", []string{"-in", "-smt2"}, &s, true
	case matchCanonicalSolver(base, "cvc5"):
		return "cvc5", []string{"--incremental", "--lang", "smt2"}, nil, true
	case matchCanonicalSolver(base, "bitwuzla"):
		return "bitwuzla", []string{"--lang", "smt2", "--produce-models"}, nil, true
	case matchCanonicalSolver(base, "yices-smt2"):
		return "yices-smt2", []string{"--incremental"}, nil, true
	case matchCanonicalSolver(base, "boolector"):
		return "boolector", []string{"--smt2", "--incremental"}, nil, true
	default:
		return "", solverArgs(solverBin), nil, false
	}
}

func cloneIntPtr(p *int) *int {
	if p == nil {
		return nil
	}
	v := *p
	return &v
}

var (
	solverVersionMu    sync.Mutex
	solverVersionCache = make(map[string]string)
)

func resolveSolverMetadata(solverBin string) (version string, flags []string, seed *int) {
	if strings.TrimSpace(solverBin) == "" {
		return "", nil, nil
	}
	_, flags, seed, _ = solverSpec(solverBin)
	resolved, err := exec.LookPath(solverBin)
	if err != nil {
		return "", flags, seed
	}
	if abs, absErr := filepath.Abs(resolved); absErr == nil {
		resolved = abs
	}
	info, err := os.Stat(resolved)
	if err != nil || info.IsDir() {
		return "", flags, seed
	}
	key := fmt.Sprintf("%s\x00%d\x00%d", resolved, info.Size(), info.ModTime().UnixNano())
	solverVersionMu.Lock()
	if cached, ok := solverVersionCache[key]; ok {
		solverVersionMu.Unlock()
		return cached, flags, seed
	}
	solverVersionMu.Unlock()

	vctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	cmd := exec.CommandContext(vctx, resolved, "--version")
	cmd.Stdin = strings.NewReader("")
	setSolverProcAttr(cmd)
	cmd.WaitDelay = time.Second
	cmd.Cancel = func() error {
		killProcessTree(cmd)
		return nil
	}
	stdout := &lockedCapBuffer{max: 64 * 1024}
	cmd.Stdout = stdout
	runErr := cmd.Run()
	if runErr == nil {
		for _, line := range strings.Split(stdout.String(), "\n") {
			trimmed := strings.TrimSpace(line)
			if trimmed == "" {
				continue
			}
			if trimmed != "sat" && trimmed != "unsat" && trimmed != "unknown" {
				version = trimmed
			}
			break
		}
	}
	if vctx.Err() == nil {
		solverVersionMu.Lock()
		solverVersionCache[key] = version
		solverVersionMu.Unlock()
	}
	return version, flags, seed
}

type lockedCapBuffer struct {
	mu        sync.Mutex
	buf       bytes.Buffer
	max       int
	truncated bool
}

func (b *lockedCapBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	origLen := len(p)
	if b.buf.Len() < b.max {
		rem := b.max - b.buf.Len()
		if len(p) > rem {
			p = p[:rem]
			b.truncated = true
		}
		_, _ = b.buf.Write(p)
	} else if len(p) > 0 {
		b.truncated = true
	}
	return origLen, nil
}

func (b *lockedCapBuffer) Truncated() bool {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.truncated
}

func (b *lockedCapBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

func (b *lockedCapBuffer) Reset() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.buf.Reset()
	b.truncated = false
}

type incrementalSession struct {
	cmd             *exec.Cmd
	stdinPipe       io.WriteCloser
	stdin           *bufio.Writer
	stdoutPipe      io.ReadCloser
	stdout          *bufio.Reader
	stderr          *lockedCapBuffer
	header          string
	headerSent      bool
	closeStdinOnce  sync.Once
	closeStdoutOnce sync.Once
	waitOnce        sync.Once
}

func startIncrementalSession(solverBin string, flags []string, header string) (*incrementalSession, error) {
	cmd := exec.Command(solverBin, flags...)
	cmd.WaitDelay = time.Second
	setSolverProcAttr(cmd)
	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		_ = stdinPipe.Close()
		return nil, err
	}
	stderr := &lockedCapBuffer{max: 64 * 1024}
	cmd.Stderr = stderr
	if err := cmd.Start(); err != nil {
		_ = stdinPipe.Close()
		_ = stdoutPipe.Close()
		return nil, err
	}
	return &incrementalSession{
		cmd:        cmd,
		stdinPipe:  stdinPipe,
		stdin:      bufio.NewWriter(stdinPipe),
		stdoutPipe: stdoutPipe,
		stdout:     bufio.NewReader(stdoutPipe),
		stderr:     stderr,
		header:     header,
	}, nil
}

func (s *incrementalSession) closeStdin() {
	s.closeStdinOnce.Do(func() { _ = s.stdinPipe.Close() })
}

func (s *incrementalSession) closeStdout() {
	s.closeStdoutOnce.Do(func() { _ = s.stdoutPipe.Close() })
}

func (s *incrementalSession) wait() {
	s.waitOnce.Do(func() { _ = s.cmd.Wait() })
}

const solverJoinTimeout = 2 * time.Second

func (s *incrementalSession) waitBounded(timeout time.Duration) {
	done := make(chan struct{})
	go func() {
		s.wait()
		close(done)
	}()
	timer := time.NewTimer(timeout)
	defer timer.Stop()
	select {
	case <-done:
	case <-timer.C:
	}
}

func (s *incrementalSession) killAndWait() {
	killProcessTree(s.cmd)
	s.closeStdin()
	s.closeStdout()
	s.waitBounded(solverJoinTimeout)
}

func (s *incrementalSession) closeGraceful() {
	_, _ = s.stdin.WriteString("(exit)\n")
	_ = s.stdin.Flush()
	s.closeStdin()
	done := make(chan struct{})
	go func() {
		s.wait()
		close(done)
	}()
	timer := time.NewTimer(250 * time.Millisecond)
	defer timer.Stop()
	select {
	case <-done:
		s.closeStdout()
	case <-timer.C:
		killProcessTree(s.cmd)
		s.closeStdout()
		joinTimer := time.NewTimer(solverJoinTimeout)
		defer joinTimer.Stop()
		select {
		case <-done:
		case <-joinTimer.C:
		}
	}
}

type vcQueryResp struct {
	atom   string
	val    string
	err    error
	broken bool
}

func (s *incrementalSession) queryVC(qctx context.Context, vc VC, paramSMT []string) vcQueryResp {
	s.stderr.Reset()
	ch := make(chan vcQueryResp, 1)
	go func() {
		if !s.headerSent {
			if _, err := s.stdin.WriteString(s.header); err != nil {
				ch <- vcQueryResp{err: err, broken: true}
				return
			}
			s.headerSent = true
		}
		req := fmt.Sprintf("(push 1)\n(assert (not %s))\n(check-sat)\n", vc.Formula)
		if _, err := s.stdin.WriteString(req); err != nil {
			ch <- vcQueryResp{err: err, broken: true}
			return
		}
		if err := s.stdin.Flush(); err != nil {
			ch <- vcQueryResp{err: err, broken: true}
			return
		}
		atom, err := readSexp(s.stdout)
		if err != nil {
			ch <- vcQueryResp{err: err, broken: true}
			return
		}
		var val string
		if atom == "sat" && len(paramSMT) > 0 {
			gv := "(get-value (" + strings.Join(paramSMT, " ") + "))\n"
			if _, err := s.stdin.WriteString(gv); err != nil {
				ch <- vcQueryResp{atom: atom, err: err, broken: true}
				return
			}
			if err := s.stdin.Flush(); err != nil {
				ch <- vcQueryResp{atom: atom, err: err, broken: true}
				return
			}
			val, err = readSexp(s.stdout)
			if err != nil || isSMTErrorSexp(val) || containsSMTError(val) {
				if err == nil {
					err = errors.New(val)
				}
				ch <- vcQueryResp{atom: atom, err: err, broken: true}
				return
			}
		}
		if buffered := s.stdout.Buffered(); buffered > 0 {
			if peeked, perr := s.stdout.Peek(buffered); perr == nil && containsSMTError(string(peeked)) {
				ch <- vcQueryResp{atom: atom, err: errors.New(strings.TrimSpace(string(peeked))), broken: true}
				return
			}
		}
		if atom == "unsat" || atom == "sat" {
			if _, err := s.stdin.WriteString("(pop 1)\n"); err != nil {
				ch <- vcQueryResp{atom: atom, val: val, err: err, broken: true}
				return
			}
			if err := s.stdin.Flush(); err != nil {
				ch <- vcQueryResp{atom: atom, val: val, err: err, broken: true}
				return
			}
			ch <- vcQueryResp{atom: atom, val: val}
			return
		}
		// Treat unknown, (error ...), or any unexpected token as broken so the worker is restarted cleanly.
		ch <- vcQueryResp{atom: atom, broken: true}
	}()

	select {
	case r := <-ch:
		return r
	case <-qctx.Done():
		killProcessTree(s.cmd)
		s.closeStdin()
		timer := time.NewTimer(150 * time.Millisecond)
		select {
		case <-ch:
			timer.Stop()
		case <-timer.C:
			s.closeStdout()
			joinTimer := time.NewTimer(solverJoinTimeout)
			select {
			case <-ch:
			case <-joinTimer.C:
			}
			joinTimer.Stop()
		}
		s.closeStdout()
		s.waitBounded(solverJoinTimeout)
		return vcQueryResp{err: qctx.Err(), broken: true}
	}
}

// CheckUnit runs an external SMT-LIB2 solver (such as z3 or cvc5) on every VC of u.
// Known incremental solvers reuse a single persistent process across VCs in u and
// cleanly kill and restart on timeout, crash, or protocol error.
func CheckUnit(ctx context.Context, solverBin string, u *FuncUnit) FuncResult {
	ver, flags, seed := resolveSolverMetadata(solverBin)
	res := FuncResult{
		Name:          u.Name,
		Supported:     u.Supported,
		Reasons:       u.Reasons,
		VCCount:       len(u.VCs),
		SolverVersion: ver,
		SolverFlags:   flags,
		SolverSeed:    seed,
	}
	if !u.Supported {
		res.Status = "UNVERIFIED"
		return res
	}
	if len(u.VCs) == 0 {
		res.Status = "PROVED"
		return res
	}
	kind, specFlags, _, incremental := solverSpec(solverBin)
	if incremental {
		res.Results, res.Status = checkUnitIncremental(ctx, solverBin, kind, specFlags, u)
		return res
	}
	res.Results, res.Status = checkUnitOneShot(ctx, solverBin, kind, specFlags, u)
	return res
}

// CheckUnits verifies multiple FuncUnits in parallel using a worker pool bounded
// to min(len(units), runtime.GOMAXPROCS(0)), returning results in input order.
func CheckUnits(ctx context.Context, solverBin string, units []*FuncUnit) []FuncResult {
	if len(units) == 0 {
		return []FuncResult{}
	}
	_, _, _ = resolveSolverMetadata(solverBin)
	results := make([]FuncResult, len(units))
	workers := runtime.GOMAXPROCS(0)
	if workers < 1 {
		workers = 1
	}
	if len(units) < workers {
		workers = len(units)
	}
	if workers == 1 {
		for i, u := range units {
			results[i] = CheckUnit(ctx, solverBin, u)
		}
		return results
	}
	jobs := make(chan int, len(units))
	for i := range units {
		jobs <- i
	}
	close(jobs)
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for idx := range jobs {
				results[idx] = CheckUnit(ctx, solverBin, units[idx])
			}
		}()
	}
	wg.Wait()
	return results
}

func checkUnitIncremental(ctx context.Context, solverBin, kind string, flags []string, u *FuncUnit) ([]VCResult, string) {
	header := renderUnitHeader(u, kind)
	results := make([]VCResult, 0, len(u.VCs))
	overall := "PROVED"
	var sess *incrementalSession
	defer func() {
		if sess != nil {
			sess.closeGraceful()
		}
	}()

	for _, vc := range u.VCs {
		vcr := VCResult{
			ID:   vc.ID,
			Kind: vc.Kind,
			Op:   vc.Op,
			File: vc.File,
			Line: vc.Line,
		}
		if err := ctx.Err(); err != nil {
			vcr.Status = "UNVERIFIED"
			vcr.Detail = err.Error()
			if overall == "PROVED" {
				overall = "UNVERIFIED"
			}
			results = append(results, vcr)
			continue
		}
		if sess == nil {
			var err error
			sess, err = startIncrementalSession(solverBin, flags, header)
			if err != nil {
				vcr.Status = "UNVERIFIED"
				vcr.Detail = err.Error()
				if overall == "PROVED" {
					overall = "UNVERIFIED"
				}
				results = append(results, vcr)
				continue
			}
		}
		qctx, cancel := context.WithTimeout(ctx, defaultVCTimeout)
		r := sess.queryVC(qctx, vc, u.ParamSMT)
		cancel()
		stderrStr := strings.TrimSpace(sess.stderr.String())
		hadErr := r.err != nil || isSMTErrorSexp(r.atom) || isSMTErrorSexp(r.val) || containsSMTError(r.val) || containsSMTError(stderrStr)
		if r.broken || hadErr {
			sess.killAndWait()
			sess = nil
		}
		switch {
		case r.atom == "unsat" && !hadErr && !r.broken:
			vcr.Status = "PROVED"
		case r.atom == "sat" && !hadErr && !r.broken:
			vcr.Status = "COUNTEREXAMPLE"
			if r.val != "" && !isSMTErrorSexp(r.val) {
				vcr.Counterexample = parseGetValue(r.val, u.ParamSMT, u.ParamNames, u.ParamTypes)
			}
			overall = "COUNTEREXAMPLE"
		default:
			vcr.Status = "UNVERIFIED"
			var parts []string
			if r.atom != "" && r.atom != "unsat" && r.atom != "sat" {
				parts = append(parts, r.atom)
			}
			if r.err != nil {
				parts = append(parts, r.err.Error())
			}
			if stderrStr != "" {
				parts = append(parts, stderrStr)
			}
			vcr.Detail = strings.Join(parts, " ")
			if overall == "PROVED" {
				overall = "UNVERIFIED"
			}
		}
		results = append(results, vcr)
	}
	return results, overall
}

func isSMTErrorSexp(s string) bool {
	s = strings.TrimSpace(s)
	if !strings.HasPrefix(s, "(error") {
		return false
	}
	if len(s) == len("(error") {
		return true
	}
	next := s[len("(error")]
	return next == ' ' || next == '\t' || next == '\r' || next == '\n' || next == ')' || next == '"'
}

func containsSMTError(s string) bool {
	if !strings.Contains(s, "(error") {
		return false
	}
	r := bufio.NewReader(strings.NewReader(s))
	for {
		expr, err := readSexp(r)
		if err != nil {
			// Fall back safely on truncated error responses.
			return strings.Contains(s, "(error ") || strings.Contains(s, "(error\"") || strings.Contains(s, "(error)")
		}
		if isSMTErrorSexp(expr) {
			return true
		}
	}
}

func runOneShotQuery(ctx context.Context, solverBin string, args []string, query string) (string, string, error) {
	qctx, cancel := context.WithTimeout(ctx, defaultVCTimeout)
	defer cancel()
	cmd := exec.CommandContext(qctx, solverBin, args...)
	cmd.Stdin = strings.NewReader(query)
	cmd.WaitDelay = time.Second
	setSolverProcAttr(cmd)
	cmd.Cancel = func() error {
		killProcessTree(cmd)
		return nil
	}
	stdout := &lockedCapBuffer{max: 4 * 1024 * 1024}
	stderr := &lockedCapBuffer{max: 256 * 1024}
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	err := cmd.Run()
	if err == nil && stdout.Truncated() {
		err = errors.New("solver output exceeded capture limit")
	}
	return strings.TrimSpace(stdout.String()), strings.TrimSpace(stderr.String()), err
}

func parseAllSexps(out string) []string {
	r := bufio.NewReader(strings.NewReader(out))
	var sexps []string
	for {
		s, err := readSexp(r)
		if err != nil {
			break
		}
		sexps = append(sexps, s)
	}
	return sexps
}

func checkUnitOneShot(ctx context.Context, solverBin, kind string, args []string, u *FuncUnit) ([]VCResult, string) {
	results := make([]VCResult, 0, len(u.VCs))
	overall := "PROVED"
	for _, vc := range u.VCs {
		// Query check-sat without get-value first so compliant solvers exit 0 cleanly on unsat.
		query := renderSingleVCQuery(u, vc, kind, false)
		outStr, errStr, err := runOneShotQuery(ctx, solverBin, args, query)
		sexps := parseAllSexps(outStr)
		firstAtom := ""
		if len(sexps) > 0 {
			firstAtom = sexps[0]
		}
		hasSMTError := containsSMTError(outStr) || containsSMTError(errStr)
		vcr := VCResult{
			ID:   vc.ID,
			Kind: vc.Kind,
			Op:   vc.Op,
			File: vc.File,
			Line: vc.Line,
		}
		switch {
		case err == nil && !hasSMTError && len(sexps) == 1 && firstAtom == "unsat":
			vcr.Status = "PROVED"
		case err == nil && !hasSMTError && firstAtom == "sat":
			if len(u.ParamSMT) > 0 {
				valOut, valErr, runErr := runOneShotQuery(ctx, solverBin, args, renderSingleVCQuery(u, vc, kind, true))
				vSexps := parseAllSexps(valOut)
				valHasErr := runErr != nil || containsSMTError(valOut) || containsSMTError(valErr) || (len(vSexps) >= 2 && isSMTErrorSexp(vSexps[1]))
				if valHasErr {
					vcr.Status = "UNVERIFIED"
					var parts []string
					if valOut != "" {
						parts = append(parts, valOut)
					}
					if runErr != nil {
						parts = append(parts, runErr.Error())
					}
					if valErr != "" {
						parts = append(parts, valErr)
					}
					vcr.Detail = strings.Join(parts, "; ")
					if overall == "PROVED" {
						overall = "UNVERIFIED"
					}
					break
				}
				vcr.Counterexample = parseGetValue(valOut, u.ParamSMT, u.ParamNames, u.ParamTypes)
			}
			vcr.Status = "COUNTEREXAMPLE"
			overall = "COUNTEREXAMPLE"
		default:
			vcr.Status = "UNVERIFIED"
			var parts []string
			if outStr != "" {
				parts = append(parts, outStr)
			}
			if err != nil {
				parts = append(parts, err.Error())
			}
			if errStr != "" {
				parts = append(parts, errStr)
			}
			vcr.Detail = strings.Join(parts, " ")
			if overall == "PROVED" {
				overall = "UNVERIFIED"
			}
		}
		results = append(results, vcr)
	}
	return results, overall
}

func readSexp(r *bufio.Reader) (string, error) {
	for {
		b, err := r.ReadByte()
		if err != nil {
			return "", err
		}
		if b == ' ' || b == '\t' || b == '\r' || b == '\n' {
			continue
		}
		if b == ';' {
			for {
				c, cerr := r.ReadByte()
				if cerr != nil {
					return "", cerr
				}
				if c == '\n' {
					break
				}
			}
			continue
		}
		var buf strings.Builder
		buf.WriteByte(b)
		switch b {
		case '"':
			if err := readSMTStringRest(r, &buf); err != nil {
				return "", err
			}
			return buf.String(), nil
		case '|':
			for {
				c, cerr := r.ReadByte()
				if cerr != nil {
					return "", cerr
				}
				buf.WriteByte(c)
				if c == '|' {
					return buf.String(), nil
				}
			}
		case '(':
			depth := 1
			for depth > 0 {
				c, cerr := r.ReadByte()
				if cerr != nil {
					return "", cerr
				}
				buf.WriteByte(c)
				switch c {
				case '(':
					depth++
				case ')':
					depth--
				case '"':
					if err := readSMTStringRest(r, &buf); err != nil {
						return "", err
					}
				case '|':
					for {
						q, qerr := r.ReadByte()
						if qerr != nil {
							return "", qerr
						}
						buf.WriteByte(q)
						if q == '|' {
							break
						}
					}
				case ';':
					for {
						q, qerr := r.ReadByte()
						if qerr != nil {
							return "", qerr
						}
						buf.WriteByte(q)
						if q == '\n' {
							break
						}
					}
				}
			}
			return buf.String(), nil
		default:
			for {
				c, cerr := r.ReadByte()
				if cerr != nil {
					if errors.Is(cerr, io.EOF) {
						return buf.String(), nil
					}
					return "", cerr
				}
				if c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '(' || c == ')' || c == ';' {
					_ = r.UnreadByte()
					return buf.String(), nil
				}
				buf.WriteByte(c)
			}
		}
	}
}

// readSMTStringRest consumes an SMT-LIB2 2.6 quoted string after the opening '"'.
// Per SMT-LIB2 2.6, double quotes are escaped as "" (backslashes do not escape quotes).
func readSMTStringRest(r *bufio.Reader, buf *strings.Builder) error {
	for {
		c, err := r.ReadByte()
		if err != nil {
			return err
		}
		buf.WriteByte(c)
		if c == '"' {
			next, nerr := r.ReadByte()
			if nerr != nil {
				if errors.Is(nerr, io.EOF) {
					return nil
				}
				return nerr
			}
			if next == '"' {
				buf.WriteByte(next)
				continue
			}
			_ = r.UnreadByte()
			return nil
		}
	}
}

func unescapeSMTString(raw string) (string, bool) {
	if len(raw) >= 2 && raw[0] == '"' && raw[len(raw)-1] == '"' {
		raw = raw[1 : len(raw)-1]
	}
	var b strings.Builder
	for i := 0; i < len(raw); {
		if raw[i] == '"' && i+1 < len(raw) && raw[i+1] == '"' {
			b.WriteByte('"')
			i += 2
			continue
		}
		if raw[i] == '\\' && i+1 < len(raw) && raw[i+1] == 'u' {
			if i+2 < len(raw) && raw[i+2] == '{' {
				end := strings.IndexByte(raw[i+3:], '}')
				if end >= 1 && end <= 5 {
					hexPart := raw[i+3 : i+3+end]
					if cp, err := strconv.ParseUint(hexPart, 16, 32); err == nil {
						if isSurrogateRune(rune(cp)) {
							return "", false
						}
						if cp <= 0x2FFFF {
							b.WriteRune(rune(cp))
							i += 4 + end
							continue
						}
					}
				}
			} else if i+6 <= len(raw) {
				hexPart := raw[i+2 : i+6]
				if cp, err := strconv.ParseUint(hexPart, 16, 32); err == nil {
					if isSurrogateRune(rune(cp)) {
						return "", false
					}
					b.WriteRune(rune(cp))
					i += 6
					continue
				}
			}
		}
		r, sz := utf8.DecodeRuneInString(raw[i:])
		if r == utf8.RuneError && sz == 1 {
			return "", false
		}
		b.WriteRune(r)
		i += sz
	}
	return b.String(), true
}

func splitTopLevelSexps(listExpr string) []string {
	s := strings.TrimSpace(listExpr)
	if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' {
		return nil
	}
	r := bufio.NewReader(strings.NewReader(s[1 : len(s)-1]))
	var elems []string
	for {
		el, err := readSexp(r)
		if err != nil {
			break
		}
		elems = append(elems, el)
	}
	return elems
}

func solverArgs(solverBin string) []string {
	base := normalizeBinaryBase(solverBin)
	switch {
	case matchCanonicalSolver(base, "cvc5") || strings.Contains(base, "cvc5") || strings.Contains(base, "cvc4"):
		return []string{"--lang", "smt2", "--produce-models"}
	case matchCanonicalSolver(base, "bitwuzla"):
		return []string{"--lang", "smt2", "--produce-models"}
	case matchCanonicalSolver(base, "yices-smt2"):
		return []string{}
	case matchCanonicalSolver(base, "boolector"):
		return []string{"--smt2"}
	default:
		return []string{"-smt2", "-in"}
	}
}

var valPairHexRe = regexp.MustCompile(`\(([A-Za-z0-9_]+)\s+#x([0-9a-fA-F]+)\)`)
var valPairBinRe = regexp.MustCompile(`\(([A-Za-z0-9_]+)\s+#b([01]+)\)`)
var valPairBoolRe = regexp.MustCompile(`\(([A-Za-z0-9_]+)\s+(true|false)\)`)
var valBVDecRe = regexp.MustCompile(`^\(_\s+bv([0-9]+)\s+[0-9]+\)$`)

func formatSMTValue(val, sortName string) (string, bool) {
	val = strings.TrimSpace(val)
	if strings.HasPrefix(val, "#x") {
		if uv, err := strconv.ParseUint(val[2:], 16, 64); err == nil {
			return strconv.FormatInt(int64(uv), 10), true
		}
		return val, true
	}
	if strings.HasPrefix(val, "#b") {
		if uv, err := strconv.ParseUint(val[2:], 2, 64); err == nil {
			return strconv.FormatInt(int64(uv), 10), true
		}
		return val, true
	}
	if m := valBVDecRe.FindStringSubmatch(val); m != nil {
		if uv, err := strconv.ParseUint(m[1], 10, 64); err == nil {
			return strconv.FormatInt(int64(uv), 10), true
		}
		return val, true
	}
	if sortName == "Bool" && (val == "true" || val == "false") {
		return val, true
	}
	if sortName == "String" && len(val) >= 2 && val[0] == '"' && val[len(val)-1] == '"' {
		s, ok := unescapeSMTString(val)
		if !ok {
			return "", false
		}
		return strconv.Quote(s), true
	}
	return "", false
}

func parseGetValue(out string, smtNames, origNames, sorts []string) map[string]string {
	smtToIdx := make(map[string]int, len(smtNames))
	for i, s := range smtNames {
		smtToIdx[s] = i
	}
	ce := make(map[string]string)
	r := bufio.NewReader(strings.NewReader(out))
	for {
		expr, err := readSexp(r)
		if err != nil {
			break
		}
		if !strings.HasPrefix(expr, "(") || strings.HasPrefix(expr, "(error") {
			continue
		}
		for _, pair := range splitTopLevelSexps(expr) {
			parts := splitTopLevelSexps(pair)
			if len(parts) != 2 {
				continue
			}
			if idx, ok := smtToIdx[parts[0]]; ok {
				if formatted, ok := formatSMTValue(parts[1], sorts[idx]); ok {
					ce[origNames[idx]] = formatted
				}
			}
		}
	}
	if len(ce) > 0 {
		return ce
	}
	for _, m := range valPairHexRe.FindAllStringSubmatch(out, -1) {
		if idx, ok := smtToIdx[m[1]]; ok {
			if uv, err := strconv.ParseUint(m[2], 16, 64); err == nil {
				ce[origNames[idx]] = strconv.FormatInt(int64(uv), 10)
			} else {
				ce[origNames[idx]] = "#x" + m[2]
			}
		}
	}
	for _, m := range valPairBinRe.FindAllStringSubmatch(out, -1) {
		if idx, ok := smtToIdx[m[1]]; ok {
			if uv, err := strconv.ParseUint(m[2], 2, 64); err == nil {
				ce[origNames[idx]] = strconv.FormatInt(int64(uv), 10)
			} else {
				ce[origNames[idx]] = "#b" + m[2]
			}
		}
	}
	for _, m := range valPairBoolRe.FindAllStringSubmatch(out, -1) {
		if idx, ok := smtToIdx[m[1]]; ok && sorts[idx] == "Bool" {
			ce[origNames[idx]] = m[2]
		}
	}
	if len(ce) == 0 {
		return nil
	}
	return ce
}

func sanitizeIdent(s string) string {
	escaped := strings.ReplaceAll(s, "_u", "_uu")
	var b strings.Builder
	modified := false
	for _, r := range escaped {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
			modified = true
		}
	}
	if modified {
		sum := sha256.Sum256([]byte(s))
		fmt.Fprintf(&b, "_u%x", sum[:4])
	}
	return b.String()
}

func (e *encoder) encodeCoreStmts(stmts []checker.CoreStmt, pc string, st *state) {
	for i := range stmts {
		e.encodeCoreStmt(&stmts[i], pc, st)
		if len(e.reasons) > 0 {
			return
		}
	}
}

func (e *encoder) encodeCoreStmt(s *checker.CoreStmt, pc string, st *state) {
	act := st.activeCond(pc)
	switch s.Op {
	case checker.CoreOpBind:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid bind at line %d", s.Pos.Line))
			return
		}
		val := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		dt := s.Type
		sortName, ok := smtSort(dt)
		if !ok {
			e.unsup(fmt.Sprintf("unsupported variable %q of type %s", s.Dest, dt.String()))
			return
		}
		v := e.fresh("let_"+sanitizeIdent(s.Dest), sortName, val)
		if s.DestSym > 0 {
			st.vars[s.DestSym] = v
			e.symSort[s.DestSym] = sortName
			e.symType[s.DestSym] = dt
		}

	case checker.CoreOpAssign:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid assign at line %d", s.Pos.Line))
			return
		}
		val := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		if s.DestSym <= 0 {
			e.unsup(fmt.Sprintf("unresolved assignment target %q", s.Dest))
			return
		}
		sortName := e.symSort[s.DestSym]
		prev := st.vars[s.DestSym]
		merged := fmt.Sprintf("(ite %s %s %s)", act, val, prev)
		st.vars[s.DestSym] = e.fresh("set_"+sanitizeIdent(s.Dest), sortName, merged)

	case checker.CoreOpUnary:
		if len(s.Args) != 1 {
			e.unsup(fmt.Sprintf("invalid unary op at line %d", s.Pos.Line))
			return
		}
		inner := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		switch s.Text {
		case "!":
			st.temps[s.Dest] = smtNot(inner)
		case "-":
			t := s.Args[0].Type
			if t == nil || t.PrimitiveKind() != types.KInt {
				e.unsup(fmt.Sprintf("non-int negation at line %d", s.Pos.Line))
				return
			}
			e.addVC(s.Pos, "overflow", "-", act, fmt.Sprintf("(neg_ok %s)", inner))
			st.temps[s.Dest] = fmt.Sprintf("(bvneg %s)", inner)
		default:
			e.unsup(fmt.Sprintf("unsupported unary operator %q", s.Text))
		}

	case checker.CoreOpBinary:
		if len(s.Args) != 2 {
			e.unsup(fmt.Sprintf("invalid binary op at line %d", s.Pos.Line))
			return
		}
		l := e.encodeCoreAtom(s.Args[0], st)
		r := e.encodeCoreAtom(s.Args[1], st)
		if len(e.reasons) > 0 {
			return
		}
		lt := s.Args[0].Type
		if lt == nil {
			e.unsup(fmt.Sprintf("untyped expression at line %d", s.Pos.Line))
			return
		}
		pk := lt.PrimitiveKind()
		if pk == types.KBool {
			switch s.Text {
			case "==":
				st.temps[s.Dest] = fmt.Sprintf("(= %s %s)", l, r)
				return
			case "!=":
				st.temps[s.Dest] = fmt.Sprintf("(not (= %s %s))", l, r)
				return
			}
		}
		if pk != types.KInt {
			e.unsup(fmt.Sprintf("unsupported operand type %s for %q at line %d", lt.String(), s.Text, s.Pos.Line))
			return
		}
		switch s.Text {
		case "+":
			e.addVC(s.Pos, "overflow", "+", act, fmt.Sprintf("(add_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvadd %s %s)", l, r)
		case "-":
			e.addVC(s.Pos, "overflow", "-", act, fmt.Sprintf("(sub_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvsub %s %s)", l, r)
		case "*":
			e.addVC(s.Pos, "overflow", "*", act, fmt.Sprintf("(mul_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvmul %s %s)", l, r)
		case "/":
			e.addVC(s.Pos, "div_zero_or_overflow", "/", act, fmt.Sprintf("(div_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvsdiv %s %s)", l, r)
		case "%":
			e.addVC(s.Pos, "div_zero_or_overflow", "%", act, fmt.Sprintf("(mod_ok %s %s)", l, r))
			st.temps[s.Dest] = fmt.Sprintf("(bvsrem %s %s)", l, r)
		case "==":
			st.temps[s.Dest] = fmt.Sprintf("(= %s %s)", l, r)
		case "!=":
			st.temps[s.Dest] = fmt.Sprintf("(not (= %s %s))", l, r)
		case "<":
			st.temps[s.Dest] = fmt.Sprintf("(bvslt %s %s)", l, r)
		case "<=":
			st.temps[s.Dest] = fmt.Sprintf("(bvsle %s %s)", l, r)
		case ">":
			st.temps[s.Dest] = fmt.Sprintf("(bvsgt %s %s)", l, r)
		case ">=":
			st.temps[s.Dest] = fmt.Sprintf("(bvsge %s %s)", l, r)
		default:
			e.unsup(fmt.Sprintf("unsupported binary operator %q", s.Text))
		}

	case checker.CoreOpShortCircuit:
		if len(s.Args) != 2 {
			e.unsup(fmt.Sprintf("invalid short-circuit op at line %d", s.Pos.Line))
			return
		}
		l := e.encodeCoreAtom(s.Args[0], st)
		if len(e.reasons) > 0 {
			return
		}
		guard := l
		if s.Text == "||" {
			guard = smtNot(l)
		}
		rhsPC := smtAnd(pc, guard)
		e.encodeCoreStmts(s.RHSPrep, rhsPC, st)
		if len(e.reasons) > 0 {
			return
		}
		r := e.encodeCoreAtom(s.Args[1], st)
		if len(e.reasons) > 0 {
			return
		}
		if s.Text == "&&" {
			st.temps[s.Dest] = smtAnd(l, r)
		} else {
			st.temps[s.Dest] = smtOr(l, r)
		}

	case checker.CoreOpReturn:
		if len(s.Args) > 0 && e.hasRetVal {
			val := e.encodeCoreAtom(s.Args[0], st)
			if len(e.reasons) > 0 {
				return
			}
			if e.fi.Return.Kind == types.KNamed && e.fi.Return.Base == types.KInt {
				pred, ok := typeConstraintExpr(val, e.fi.Return)
				if !ok {
					e.unsup(fmt.Sprintf("unsupported return type constraint on %s at line %d", e.fi.Return.Name, s.Pos.Line))
					return
				}
				if pred != "true" {
					e.addVC(s.Pos, "return_range", e.fi.Return.Name, act, pred)
				}
			}
			st.retVal = e.fresh("retv", e.retSort, fmt.Sprintf("(ite %s %s %s)", act, val, st.retVal))
		}
		st.returned = e.fresh("retf", "Bool", smtOr(st.returned, act))

	case checker.CoreOpBlock:
		e.encodeCoreStmts(s.Body, pc, st)

	case checker.CoreOpIf:
		e.encodeCoreIf(s, pc, st)

	case checker.CoreOpWhile:
		e.unsup(fmt.Sprintf("while loop at line %d requires inductive invariant (not supported in QF_BV)", s.Pos.Line))

	case checker.CoreOpForIn:
		e.unsup(fmt.Sprintf("for-in loop at line %d is not supported in QF_BV", s.Pos.Line))

	case checker.CoreOpBranch:
		e.unsup(fmt.Sprintf("loop branch %q at line %d is not supported in QF_BV", s.Text, s.Pos.Line))

	case checker.CoreOpEmit:
		e.unsup("emit statement in pure fn")

	case checker.CoreOpExpr:
		e.unsup(fmt.Sprintf("expression statement at line %d is not supported in QF_BV", s.Pos.Line))

	default:
		e.unsup(fmt.Sprintf("unsupported operation at line %d", s.Pos.Line))
	}
}

func (e *encoder) encodeCoreIf(ifSt *checker.CoreStmt, pc string, st *state) {
	remCond := "true"
	var branchConds []string
	var branchStates []*state

	for _, br := range ifSt.Branches {
		evalPC := smtAnd(pc, remCond)
		e.encodeCoreStmts(br.Prep, evalPC, st)
		if len(e.reasons) > 0 {
			return
		}
		cExpr := e.encodeCoreAtom(br.Cond, st)
		if len(e.reasons) > 0 {
			return
		}
		cSym := e.fresh("cond", "Bool", cExpr)
		thisCond := smtAnd(remCond, cSym)
		bst := st.clone()
		e.encodeCoreStmts(br.Body, smtAnd(pc, thisCond), bst)
		if len(e.reasons) > 0 {
			return
		}
		branchConds = append(branchConds, thisCond)
		branchStates = append(branchStates, bst)
		remCond = smtAnd(remCond, smtNot(cSym))
	}
	elseSt := st.clone()
	if len(ifSt.Else) > 0 {
		e.encodeCoreStmts(ifSt.Else, smtAnd(pc, remCond), elseSt)
		if len(e.reasons) > 0 {
			return
		}
	}

	// Merge only variables existing in outer scope st in deterministic order.
	var sids []int
	for sid := range st.vars {
		sids = append(sids, sid)
	}
	sort.Ints(sids)
	for _, sid := range sids {
		acc := elseSt.vars[sid]
		changed := acc != st.vars[sid]
		for i := len(branchStates) - 1; i >= 0; i-- {
			bv := branchStates[i].vars[sid]
			if bv != acc {
				changed = true
				acc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], bv, acc)
			}
		}
		if changed {
			st.vars[sid] = e.fresh("phi", e.symSort[sid], acc)
		}
	}
	retAcc := elseSt.returned
	for i := len(branchStates) - 1; i >= 0; i-- {
		if branchStates[i].returned != retAcc {
			retAcc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], branchStates[i].returned, retAcc)
		}
	}
	if retAcc != st.returned {
		st.returned = e.fresh("phiret", "Bool", retAcc)
	}
	if e.hasRetVal {
		rvAcc := elseSt.retVal
		for i := len(branchStates) - 1; i >= 0; i-- {
			if branchStates[i].retVal != rvAcc {
				rvAcc = fmt.Sprintf("(ite %s %s %s)", branchConds[i], branchStates[i].retVal, rvAcc)
			}
		}
		if rvAcc != st.retVal {
			st.retVal = e.fresh("phirv", e.retSort, rvAcc)
		}
	}
}

func (e *encoder) encodeCoreAtom(a checker.CoreAtom, st *state) string {
	switch a.Kind {
	case checker.CoreAtomLit:
		switch a.Lit.Kind {
		case ast.LitInt:
			return bv64(a.Lit.Int)
		case ast.LitBool:
			if a.Lit.Bool {
				return "true"
			}
			return "false"
		default:
			e.unsup(fmt.Sprintf("unsupported literal at line %d", a.Pos.Line))
			return ""
		}
	case checker.CoreAtomSym:
		if sym, has := st.vars[a.SymID]; has {
			return sym
		}
		e.unsup(fmt.Sprintf("unsupported identifier %q at line %d", a.Name, a.Pos.Line))
		return ""
	case checker.CoreAtomConst:
		if a.Const != nil {
			switch a.Const.Kind {
			case ast.LitInt:
				return bv64(a.Const.Int)
			case ast.LitBool:
				if a.Const.Bool {
					return "true"
				}
				return "false"
			}
		}
		e.unsup(fmt.Sprintf("unsupported identifier %q at line %d", a.Name, a.Pos.Line))
		return ""
	case checker.CoreAtomTemp:
		if sym, has := st.temps[a.Name]; has {
			return sym
		}
		e.unsup(fmt.Sprintf("unsupported temporary %q at line %d", a.Name, a.Pos.Line))
		return ""
	default:
		e.unsup(fmt.Sprintf("unsupported operand %s at line %d", a.String(), a.Pos.Line))
		return ""
	}
}

var _ = math.MinInt64
