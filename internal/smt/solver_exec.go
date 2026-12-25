package smt

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"sync"
	"time"
)

const defaultVCTimeout = 15 * time.Second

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

func solverSupportsReset(kind string) bool {
	return kind == "z3" || kind == "cvc5"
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
	runErr := cmd.Start()
	if runErr == nil {
		cleanupJob := attachSolverJob(cmd)
		runErr = cmd.Wait()
		cleanupJob()
	}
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
	cleanupJob      func()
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
	cleanupJob := attachSolverJob(cmd)
	return &incrementalSession{
		cmd:        cmd,
		stdinPipe:  stdinPipe,
		stdin:      bufio.NewWriter(stdinPipe),
		stdoutPipe: stdoutPipe,
		stdout:     bufio.NewReader(stdoutPipe),
		stderr:     stderr,
		header:     header,
		cleanupJob: cleanupJob,
	}, nil
}

func (s *incrementalSession) resetForReuse() bool {
	if s == nil {
		return false
	}
	if _, err := s.stdin.WriteString("(reset)\n"); err != nil {
		return false
	}
	if err := s.stdin.Flush(); err != nil {
		return false
	}
	s.header = ""
	s.headerSent = false
	s.stderr.Reset()
	return true
}

func (s *incrementalSession) closeStdin() {
	s.closeStdinOnce.Do(func() { _ = s.stdinPipe.Close() })
}

func (s *incrementalSession) closeStdout() {
	s.closeStdoutOnce.Do(func() { _ = s.stdoutPipe.Close() })
}

func (s *incrementalSession) wait() {
	s.waitOnce.Do(func() {
		_ = s.cmd.Wait()
		if s.cleanupJob != nil {
			s.cleanupJob()
		}
	})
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

// queryModelStep executes an incremental check-sat (after optionally asserting extraAssert)
// and, if atom == "sat" and getValSym != "", immediately fetches `(get-value (<getValSym>))`.
func (s *incrementalSession) queryModelStep(qctx context.Context, extraAssert, getValSym string) vcQueryResp {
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
		if extraAssert != "" {
			if _, err := s.stdin.WriteString(extraAssert); err != nil {
				ch <- vcQueryResp{err: err, broken: true}
				return
			}
		}
		if _, err := s.stdin.WriteString("(check-sat)\n"); err != nil {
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
		if atom == "unsat" {
			if buffered := s.stdout.Buffered(); buffered > 0 {
				if peeked, perr := s.stdout.Peek(buffered); perr == nil && containsSMTError(string(peeked)) {
					ch <- vcQueryResp{atom: atom, err: errors.New(strings.TrimSpace(string(peeked))), broken: true}
					return
				}
			}
			ch <- vcQueryResp{atom: atom}
			return
		}
		if atom != "sat" {
			ch <- vcQueryResp{atom: atom, broken: true}
			return
		}
		var val string
		if getValSym != "" {
			if _, err := s.stdin.WriteString("(get-value (" + getValSym + "))\n"); err != nil {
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
		ch <- vcQueryResp{atom: atom, val: val}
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
	if IsLeanBVSolver(solverBin) {
		return CheckUnitLeanBV(ctx, u)
	}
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
	isLean := IsLeanBVSolver(solverBin)
	if !isLean {
		_, _, _ = resolveSolverMetadata(solverBin)
	}
	results := make([]FuncResult, len(units))
	workers := runtime.GOMAXPROCS(0)
	if workers < 1 {
		workers = 1
	}
	if len(units) < workers {
		workers = len(units)
	}
	if isLean && workers > 4 {
		// Cap concurrent Lean/CaDiCaL compilations to keep memory bounded.
		workers = 4
	}
	if !isLean && len(units) > 1 && !HasSolverPool(ctx, solverBin) {
		pool := NewSolverPool(solverBin, workers)
		defer pool.Close()
		ctx = WithSolverPool(ctx, pool)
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
	pool := poolFromContext(ctx, solverBin)
	var sess *incrementalSession
	defer func() {
		if sess != nil {
			if pool != nil {
				pool.Release(sess, false)
			} else {
				sess.closeGraceful()
			}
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
			if pool != nil {
				sess, err = pool.Acquire(ctx, header)
			} else {
				sess, err = startIncrementalSession(solverBin, flags, header)
			}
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
			if pool != nil {
				pool.Release(sess, true)
			} else {
				sess.killAndWait()
			}
			sess = nil
		}
		switch {
		case r.atom == "unsat" && !hadErr && !r.broken:
			vcr.Status = "PROVED"
		case r.atom == "sat" && !hadErr && !r.broken:
			vcr.Status = "COUNTEREXAMPLE"
			if r.val != "" && !isSMTErrorSexp(r.val) {
				vcr.Counterexample = decodeCounterexample(parseGetValue(r.val, u.ParamSMT, u.ParamNames, u.ParamTypes), u.ParamEnumDecode)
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
	err := cmd.Start()
	if err == nil {
		cleanupJob := attachSolverJob(cmd)
		err = cmd.Wait()
		cleanupJob()
	}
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
				vcr.Counterexample = decodeCounterexample(parseGetValue(valOut, u.ParamSMT, u.ParamNames, u.ParamTypes), u.ParamEnumDecode)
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
