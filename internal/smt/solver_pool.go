package smt

import (
	"context"
	"runtime"
	"strings"
	"sync"
)

type solverPoolCtxKey struct{}

// SolverPool maintains a bounded set of warm incremental SMT solver sessions
// scoped to a single verification command or context. A semaphore caps active
// sessions to maxSize so concurrent callers reuse idle sessions via `(reset)`
// (never emitting `(echo ...)` for mock compatibility) instead of spawning a
// fresh process per unit. All idle sessions are terminated on Close.
type SolverPool struct {
	solverBin     string
	kind          string
	flags         []string
	incremental   bool
	supportsReset bool
	maxSize       int
	sem           chan struct{}

	mu     sync.Mutex
	closed bool
	idle   []*incrementalSession
}

// NewSolverPool creates a scoped solver session pool for solverBin.
// If maxSize <= 0, it defaults to max(1, runtime.GOMAXPROCS(0)).
func NewSolverPool(solverBin string, maxSize int) *SolverPool {
	if maxSize <= 0 {
		maxSize = runtime.GOMAXPROCS(0)
	}
	if maxSize < 1 {
		maxSize = 1
	}
	kind, flags, _, incremental := solverSpec(solverBin)
	supportsReset := solverSupportsReset(kind)
	return &SolverPool{
		solverBin:     solverBin,
		kind:          kind,
		flags:         flags,
		incremental:   incremental,
		supportsReset: supportsReset,
		maxSize:       maxSize,
		sem:           make(chan struct{}, maxSize),
	}
}

// WithSolverPool attaches pool to ctx so CheckUnit, CheckUnits, CheckTagProofs,
// CheckPredicateVacuity, and SampleTypeModels can reuse warm solver sessions.
func WithSolverPool(ctx context.Context, pool *SolverPool) context.Context {
	if ctx == nil {
		ctx = context.Background()
	}
	if pool == nil {
		return ctx
	}
	return context.WithValue(ctx, solverPoolCtxKey{}, pool)
}

// HasSolverPool reports whether ctx already carries an active SolverPool for solverBin.
func HasSolverPool(ctx context.Context, solverBin string) bool {
	return poolFromContext(ctx, solverBin) != nil
}

func poolFromContext(ctx context.Context, solverBin string) *SolverPool {
	if ctx == nil || strings.TrimSpace(solverBin) == "" {
		return nil
	}
	p, ok := ctx.Value(solverPoolCtxKey{}).(*SolverPool)
	if !ok || p == nil || p.solverBin != solverBin {
		return nil
	}
	p.mu.Lock()
	closed := p.closed
	p.mu.Unlock()
	if closed {
		return nil
	}
	return p
}

// Acquire returns a warm idle incrementalSession prepared with header, or
// starts a fresh solver process if none are available, bounded to maxSize
// concurrent active sessions.
func (p *SolverPool) Acquire(ctx context.Context, header string) (*incrementalSession, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	select {
	case p.sem <- struct{}{}:
	case <-ctx.Done():
		return nil, ctx.Err()
	}

	if p.incremental && p.supportsReset {
		p.mu.Lock()
		if !p.closed && len(p.idle) > 0 {
			n := len(p.idle)
			sess := p.idle[n-1]
			p.idle[n-1] = nil
			p.idle = p.idle[:n-1]
			p.mu.Unlock()
			sess.header = header
			sess.headerSent = false
			sess.stderr.Reset()
			return sess, nil
		}
		p.mu.Unlock()
	}
	sess, err := startIncrementalSession(p.solverBin, p.flags, header)
	if err != nil {
		<-p.sem
		return nil, err
	}
	return sess, nil
}

// Release returns a healthy session to the pool after issuing `(reset)`, or
// terminates it if broken, non-resettable, or if the pool is closed/full.
func (p *SolverPool) Release(sess *incrementalSession, broken bool) {
	if sess == nil {
		return
	}
	defer func() { <-p.sem }()

	if broken {
		sess.killAndWait()
		return
	}
	if !p.incremental || !p.supportsReset {
		sess.closeGraceful()
		return
	}
	p.mu.Lock()
	canStore := !p.closed && len(p.idle) < p.maxSize
	p.mu.Unlock()
	if !canStore {
		sess.closeGraceful()
		return
	}
	if !sess.resetForReuse() {
		sess.killAndWait()
		return
	}
	p.mu.Lock()
	if !p.closed && len(p.idle) < p.maxSize {
		p.idle = append(p.idle, sess)
		p.mu.Unlock()
		return
	}
	p.mu.Unlock()
	sess.closeGraceful()
}

// Close shuts down all idle solver processes held by the pool and prevents
// further sessions from being cached.
func (p *SolverPool) Close() {
	if p == nil {
		return
	}
	p.mu.Lock()
	if p.closed {
		p.mu.Unlock()
		return
	}
	p.closed = true
	sessions := p.idle
	p.idle = nil
	p.mu.Unlock()

	if len(sessions) == 1 {
		sessions[0].closeGraceful()
		return
	}
	var wg sync.WaitGroup
	wg.Add(len(sessions))
	for _, sess := range sessions {
		s := sess
		go func() {
			defer wg.Done()
			s.closeGraceful()
		}()
	}
	wg.Wait()
}
