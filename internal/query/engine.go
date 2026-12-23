package query

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/smt"
)

// Options configures a Salsa-style incremental query Engine.
type Options struct {
	CacheDir    string // optional override for L2 disk cache root
	DisableDisk bool   // disables L2 disk persistence when true
}

// Stats captures cache hits/misses and incremental recomputation counts.
type Stats struct {
	TagProofMemHits     int64
	TagProofDiskHits    int64
	TagProofMisses      int64
	MutationMemHits     int64
	MutationDiskHits    int64
	MutationMisses      int64
	RecheckMemHits      int64
	RecheckMisses       int64
	CheckFuncReused     int64
	CheckFuncRecomputed int64
}

type diskTagProofEntry struct {
	Version string               `json:"version"`
	Results []smt.TagProofResult `json:"results"`
}

type diskMutationEntry struct {
	Version   string `json:"version"`
	AllProved bool   `json:"all_proved"`
}

type recheckEntry struct {
	cp    *checker.CheckedProgram
	diags []diag.Diagnostic
}

type checkSnapshot struct {
	declFP     string
	funcBodies map[string]string
	cp         *checker.CheckedProgram
	diags      []diag.Diagnostic
}

// Engine provides Salsa-style function-granularity memoized queries backed by
// an L1 in-memory cache and an L2 content-addressed disk cache.
type Engine struct {
	opts Options

	mu          sync.RWMutex
	tagProofMem map[string][]smt.TagProofResult
	mutationMem map[string]bool
	recheckMem  map[string]recheckEntry
	snapshots   map[string]*checkSnapshot
	solverFPs   map[string]string

	tagProofMemHits     atomic.Int64
	tagProofDiskHits    atomic.Int64
	tagProofMisses      atomic.Int64
	mutationMemHits     atomic.Int64
	mutationDiskHits    atomic.Int64
	mutationMisses      atomic.Int64
	recheckMemHits      atomic.Int64
	recheckMisses       atomic.Int64
	checkFuncReused     atomic.Int64
	checkFuncRecomputed atomic.Int64
}

// NewEngine creates a fresh incremental query Engine.
func NewEngine(opts Options) *Engine {
	return &Engine{
		opts:        opts,
		tagProofMem: make(map[string][]smt.TagProofResult),
		mutationMem: make(map[string]bool),
		recheckMem:  make(map[string]recheckEntry),
		snapshots:   make(map[string]*checkSnapshot),
		solverFPs:   make(map[string]string),
	}
}

var (
	defaultEngineOnce sync.Once
	defaultEngine     *Engine
)

// DefaultEngine returns the process-wide shared query Engine.
func DefaultEngine() *Engine {
	defaultEngineOnce.Do(func() {
		defaultEngine = NewEngine(Options{})
	})
	return defaultEngine
}

type engineCtxKey struct{}

// WithEngine attaches eng to ctx so downstream prove/audit/diagnose stages share L1/L2 caches.
func WithEngine(ctx context.Context, eng *Engine) context.Context {
	if ctx == nil {
		ctx = context.Background()
	}
	if eng == nil {
		return ctx
	}
	return context.WithValue(ctx, engineCtxKey{}, eng)
}

// FromContext returns the Engine attached to ctx, or DefaultEngine() if none is attached.
func FromContext(ctx context.Context) *Engine {
	if ctx != nil {
		if eng, ok := ctx.Value(engineCtxKey{}).(*Engine); ok && eng != nil {
			return eng
		}
	}
	return DefaultEngine()
}

// Stats returns a point-in-time copy of cache and incremental recomputation metrics.
func (e *Engine) Stats() Stats {
	return Stats{
		TagProofMemHits:     e.tagProofMemHits.Load(),
		TagProofDiskHits:    e.tagProofDiskHits.Load(),
		TagProofMisses:      e.tagProofMisses.Load(),
		MutationMemHits:     e.mutationMemHits.Load(),
		MutationDiskHits:    e.mutationDiskHits.Load(),
		MutationMisses:      e.mutationMisses.Load(),
		RecheckMemHits:      e.recheckMemHits.Load(),
		RecheckMisses:       e.recheckMisses.Load(),
		CheckFuncReused:     e.checkFuncReused.Load(),
		CheckFuncRecomputed: e.checkFuncRecomputed.Load(),
	}
}

func (e *Engine) diskDir() string {
	dir, ok := resolveDiskCacheDir(e.opts.CacheDir, e.opts.DisableDisk)
	if !ok {
		return ""
	}
	return dir
}

func (e *Engine) getSolverFP(solverBin string) string {
	e.mu.RLock()
	fp, ok := e.solverFPs[solverBin]
	e.mu.RUnlock()
	if ok {
		return fp
	}
	fp = solverFingerprint(solverBin)
	e.mu.Lock()
	e.solverFPs[solverBin] = fp
	e.mu.Unlock()
	return fp
}

func makeQueryKey(parts ...string) string {
	h := sha256.New()
	writeField(h, queryFormatVersion)
	for _, p := range parts {
		writeField(h, p)
	}
	return hex.EncodeToString(h.Sum(nil))
}

func cloneTagProofResults(in []smt.TagProofResult, fi *checker.FuncInfo) []smt.TagProofResult {
	out := make([]smt.TagProofResult, len(in))
	for i, r := range in {
		cp := r
		if fi != nil && fi.Decl != nil {
			cp.File = fi.Decl.Pos.File
			cp.Line = fi.Decl.Pos.Line
		}
		if len(r.Counterexample) > 0 {
			m := make(map[string]string, len(r.Counterexample))
			for k, v := range r.Counterexample {
				m[k] = v
			}
			cp.Counterexample = m
		}
		out[i] = cp
	}
	return out
}

func canPersistTagProofs(res []smt.TagProofResult) bool {
	for _, r := range res {
		if r.Status == "UNVERIFIED" {
			d := strings.ToLower(r.Detail)
			if strings.Contains(d, "timeout") || strings.Contains(d, "canceled") || strings.Contains(d, "context") || strings.Contains(d, "exec") {
				return false
			}
		}
	}
	return true
}

func flowHasProvesObligation(cp *checker.CheckedProgram, fi *checker.FuncInfo) bool {
	if cp == nil || fi == nil || fi.Decl == nil || !fi.Decl.IsFlow {
		return false
	}
	for _, prod := range fi.Produces {
		base := checker.TagBaseName(prod)
		if td := cp.TagDecls[base]; td != nil && td.Proves != nil {
			return true
		}
	}
	return false
}

// CheckTagProofs evaluates `proves (...)` contracts for all predicate-producing flows
// in cp, serving unchanged flows from L1 memory or L2 disk caches and only invoking
// the verifier/solver for cache misses.
func (e *Engine) CheckTagProofs(ctx context.Context, cp *checker.CheckedProgram, solverBin string) []smt.TagProofResult {
	if cp == nil {
		return nil
	}
	declFP := DeclFingerprint(cp)
	solverFP := e.getSolverFP(solverBin)
	diskDir := e.diskDir()

	type flowSlot struct {
		name string
		fi   *checker.FuncInfo
		key  string
		res  []smt.TagProofResult
		hit  bool
	}

	var slots []flowSlot
	for _, fname := range cp.FuncOrder {
		fi := cp.Funcs[fname]
		if !flowHasProvesObligation(cp, fi) {
			continue
		}
		bodyFP := FlowClosureBodyFingerprint(cp, fname)
		key := makeQueryKey("tag_proof", declFP, fname, bodyFP, solverFP)
		slot := flowSlot{name: fname, fi: fi, key: key}

		e.mu.RLock()
		cached, ok := e.tagProofMem[key]
		e.mu.RUnlock()
		if ok {
			e.tagProofMemHits.Add(1)
			slot.res = cloneTagProofResults(cached, fi)
			slot.hit = true
		} else if diskDir != "" {
			if ent, dok := readDiskJSON[diskTagProofEntry](diskDir, key); dok && ent.Version == queryFormatVersion {
				e.tagProofDiskHits.Add(1)
				e.mu.Lock()
				e.tagProofMem[key] = cloneTagProofResults(ent.Results, nil)
				e.mu.Unlock()
				slot.res = cloneTagProofResults(ent.Results, fi)
				slot.hit = true
			}
		}
		slots = append(slots, slot)
	}

	if len(slots) == 0 {
		return nil
	}

	var missIdxs []int
	for i := range slots {
		if !slots[i].hit {
			missIdxs = append(missIdxs, i)
		}
	}

	if len(missIdxs) > 0 {
		e.tagProofMisses.Add(int64(len(missIdxs)))
		workers := 1
		if solverBin != "" && len(missIdxs) > 1 {
			workers = runtime.GOMAXPROCS(0)
			if workers < 1 {
				workers = 1
			}
			if len(missIdxs) < workers {
				workers = len(missIdxs)
			}
			if !smt.HasSolverPool(ctx, solverBin) {
				pool := smt.NewSolverPool(solverBin, workers)
				defer pool.Close()
				ctx = smt.WithSolverPool(ctx, pool)
			}
		}

		computeOne := func(slotIdx int) {
			sl := &slots[slotIdx]
			res := smt.CheckFlowTagProofs(ctx, cp, sl.name, solverBin)
			sl.res = res
			e.mu.Lock()
			e.tagProofMem[sl.key] = cloneTagProofResults(res, nil)
			e.mu.Unlock()
			if diskDir != "" && canPersistTagProofs(res) {
				writeDiskJSON(diskDir, sl.key, diskTagProofEntry{
					Version: queryFormatVersion,
					Results: cloneTagProofResults(res, nil),
				})
			}
		}

		if workers == 1 {
			for _, idx := range missIdxs {
				computeOne(idx)
			}
		} else {
			jobs := make(chan int, len(missIdxs))
			for _, idx := range missIdxs {
				jobs <- idx
			}
			close(jobs)
			var wg sync.WaitGroup
			wg.Add(workers)
			for w := 0; w < workers; w++ {
				go func() {
					defer wg.Done()
					for idx := range jobs {
						computeOne(idx)
					}
				}()
			}
			wg.Wait()
		}
	}

	var out []smt.TagProofResult
	for _, sl := range slots {
		out = append(out, sl.res...)
	}
	return out
}

// CheckFlowTagProofsAllProved memoizes single-flow mutation/proves verification
// keyed by declaration fingerprint, mutated flow closure body hash, and solver fingerprint.
func (e *Engine) CheckFlowTagProofsAllProved(ctx context.Context, cp *checker.CheckedProgram, flowName, solverBin, declFP, bodyFP string) bool {
	if cp == nil {
		return false
	}
	if declFP == "" {
		declFP = DeclFingerprint(cp)
	}
	if bodyFP == "" {
		bodyFP = FlowClosureBodyFingerprint(cp, flowName)
	}
	solverFP := e.getSolverFP(solverBin)
	key := makeQueryKey("mut_all_proved", declFP, flowName, bodyFP, solverFP)

	e.mu.RLock()
	val, ok := e.mutationMem[key]
	e.mu.RUnlock()
	if ok {
		e.mutationMemHits.Add(1)
		return val
	}

	diskDir := e.diskDir()
	if diskDir != "" {
		if ent, dok := readDiskJSON[diskMutationEntry](diskDir, key); dok && ent.Version == queryFormatVersion {
			e.mutationDiskHits.Add(1)
			e.mu.Lock()
			e.mutationMem[key] = ent.AllProved
			e.mu.Unlock()
			return ent.AllProved
		}
	}

	e.mutationMisses.Add(1)
	res := smt.CheckFlowTagProofsAllProved(ctx, cp, flowName, solverBin)
	e.mu.Lock()
	e.mutationMem[key] = res
	e.mu.Unlock()
	if diskDir != "" && ctx.Err() == nil {
		writeDiskJSON(diskDir, key, diskMutationEntry{
			Version:   queryFormatVersion,
			AllProved: res,
		})
	}
	return res
}

// RecheckFunc memoizes checker.RecheckFunc keyed by declaration fingerprint and
// the target function's current body fingerprint.
func (e *Engine) RecheckFunc(base *checker.CheckedProgram, fnName, declFP, bodyFP string) (*checker.CheckedProgram, []diag.Diagnostic) {
	if base == nil {
		return nil, nil
	}
	if declFP == "" {
		declFP = DeclFingerprint(base)
	}
	if bodyFP == "" {
		if fi := base.Funcs[fnName]; fi != nil && fi.Decl != nil {
			bodyFP = FuncBodyFingerprint(fi.Decl)
		}
	}
	key := makeQueryKey("recheck_func", declFP, fnName, bodyFP)

	e.mu.RLock()
	ent, ok := e.recheckMem[key]
	e.mu.RUnlock()
	if ok {
		e.recheckMemHits.Add(1)
		return ent.cp, append([]diag.Diagnostic(nil), ent.diags...)
	}

	e.recheckMisses.Add(1)
	mCP, mDiags := checker.RecheckFunc(base, fnName)
	e.mu.Lock()
	e.recheckMem[key] = recheckEntry{
		cp:    mCP,
		diags: append([]diag.Diagnostic(nil), mDiags...),
	}
	e.mu.Unlock()
	return mCP, mDiags
}

// IncrementalCheck parses target and performs Salsa-style incremental checking:
// when declaration tables are unchanged from the previous snapshot for target,
// only functions whose body AST (or pure callee bodies) changed are rechecked via
// checker.RecheckFunc, while unchanged functions reuse their previous Core IR and results.
func (e *Engine) IncrementalCheck(target string) (*checker.CheckedProgram, []diag.Diagnostic) {
	prog, pdiags := parser.ParseTarget(target)
	if len(pdiags) > 0 {
		diag.Sort(pdiags)
		return nil, pdiags
	}
	return e.IncrementalCheckProgram(target, prog)
}

// IncrementalCheckProgram runs incremental checking against an already-parsed AST Program.
func (e *Engine) IncrementalCheckProgram(snapshotKey string, prog *ast.Program) (*checker.CheckedProgram, []diag.Diagnostic) {
	declFP := ProgramDeclFingerprint(prog)
	fnMap, fnOrder := ProgramFuncMap(prog)
	currBodies := make(map[string]string, len(fnOrder))
	for _, name := range fnOrder {
		currBodies[name] = FuncBodyFingerprint(fnMap[name])
	}

	e.mu.RLock()
	prev := e.snapshots[snapshotKey]
	e.mu.RUnlock()

	if prev != nil && prev.cp != nil && len(prev.diags) == 0 && prev.declFP == declFP {
		affected := AffectedFuncs(false, prev.funcBodies, currBodies, prev.cp.CallGraph, fnOrder)
		if len(affected) == 0 {
			e.checkFuncReused.Add(int64(len(fnOrder)))
			return prev.cp, nil
		}

		// Recompute only affected functions incrementally when all functions are present in prev.cp.
		canIncremental := true
		for _, name := range affected {
			if prev.cp.Funcs[name] == nil {
				canIncremental = false
				break
			}
		}
		if canIncremental {
			merged := shallowCloneCheckedProgram(prev.cp, prog, fnMap)
			var allDiags []diag.Diagnostic
			recomputed := make(map[string]bool, len(affected))
			for _, name := range affected {
				recomputed[name] = true
				subCP, subDiags := checker.RecheckFunc(merged, name)
				if len(subDiags) > 0 {
					allDiags = append(allDiags, subDiags...)
				}
				if subCP != nil {
					mergeFuncIntoProgram(merged, subCP, name)
				}
			}
			e.checkFuncRecomputed.Add(int64(len(affected)))
			e.checkFuncReused.Add(int64(len(fnOrder) - len(affected)))
			diag.Sort(allDiags)
			if len(allDiags) == 0 {
				e.mu.Lock()
				e.snapshots[snapshotKey] = &checkSnapshot{
					declFP:     declFP,
					funcBodies: currBodies,
					cp:         merged,
					diags:      nil,
				}
				e.mu.Unlock()
			}
			return merged, allDiags
		}
	}

	// Full check fallback (initial run, declaration change, or previous snapshot had errors).
	cp, cdiags := checker.Check(prog)
	diag.Sort(cdiags)
	e.checkFuncRecomputed.Add(int64(len(fnOrder)))
	if cp != nil && len(cdiags) == 0 {
		e.mu.Lock()
		e.snapshots[snapshotKey] = &checkSnapshot{
			declFP:     declFP,
			funcBodies: currBodies,
			cp:         cp,
			diags:      nil,
		}
		e.mu.Unlock()
	}
	return cp, cdiags
}

func shallowCloneCheckedProgram(base *checker.CheckedProgram, newProg *ast.Program, newFnMap map[string]*ast.FuncDecl) *checker.CheckedProgram {
	cp := *base
	cp.Program = newProg

	cp.Funcs = make(map[string]*checker.FuncInfo, len(base.Funcs))
	for name, fi := range base.Funcs {
		cpFi := *fi
		if nDecl, ok := newFnMap[name]; ok {
			cpFi.Decl = nDecl
		}
		cp.Funcs[name] = &cpFi
	}
	cp.CallGraph = make(map[string][]string, len(base.CallGraph))
	for k, v := range base.CallGraph {
		cp.CallGraph[k] = append([]string(nil), v...)
	}
	if base.Core != nil {
		coreFuncs := make(map[string]*checker.CoreFunc, len(base.Core.Funcs))
		for k, v := range base.Core.Funcs {
			coreFuncs[k] = v
		}
		cp.Core = &checker.CoreProgram{
			FuncOrder: append([]string(nil), base.Core.FuncOrder...),
			Funcs:     coreFuncs,
		}
	}
	cp.CheckedOps = append([]checker.ArithCheckRecord(nil), base.CheckedOps...)
	cp.ExprTypes = cloneMap(base.ExprTypes)
	cp.Coercions = cloneMap(base.Coercions)
	cp.NarrowedIdents = cloneMap(base.NarrowedIdents)
	cp.SchemaReads = cloneMap(base.SchemaReads)
	cp.SchemaViews = cloneMap(base.SchemaViews)
	cp.EmitInfos = cloneMap(base.EmitInfos)
	cp.TypeParses = cloneMap(base.TypeParses)
	cp.TypeWidens = cloneMap(base.TypeWidens)
	cp.TryKinds = cloneMap(base.TryKinds)
	cp.MatchValueMode = cloneMap(base.MatchValueMode)
	cp.VarTypes = cloneMap(base.VarTypes)
	cp.PendingTags = cloneMap(base.PendingTags)
	cp.EmitInvalidatedTags = cloneMap(base.EmitInvalidatedTags)
	cp.CallInvalidatedTags = cloneMap(base.CallInvalidatedTags)
	cp.CallConsumedTags = cloneMap(base.CallConsumedTags)
	cp.FuncDeferredTags = cloneMap(base.FuncDeferredTags)
	cp.CallDeferredTarget = cloneMap(base.CallDeferredTarget)
	cp.CallClearedDeferred = cloneMap(base.CallClearedDeferred)
	cp.AssignClearedDeferred = cloneMap(base.AssignClearedDeferred)
	cp.TryTransferredTags = cloneMap(base.TryTransferredTags)
	cp.MatchTransferredTags = cloneMap(base.MatchTransferredTags)
	cp.EmitWriteInvalidations = cloneMap(base.EmitWriteInvalidations)
	cp.CallWriteInvalidations = cloneMap(base.CallWriteInvalidations)
	cp.ProvedSafeOps = cloneMap(base.ProvedSafeOps)
	cp.ExprIntervals = cloneMap(base.ExprIntervals)
	cp.IdentSymID = cloneMap(base.IdentSymID)
	cp.DeclSymID = cloneMap(base.DeclSymID)
	cp.AssignSymID = cloneMap(base.AssignSymID)
	return &cp
}

func cloneMap[K comparable, V any](src map[K]V) map[K]V {
	if src == nil {
		return nil
	}
	dst := make(map[K]V, len(src))
	for k, v := range src {
		dst[k] = v
	}
	return dst
}

func copyIntoMap[K comparable, V any](dst, src map[K]V) {
	if dst == nil || src == nil {
		return
	}
	for k, v := range src {
		dst[k] = v
	}
}

func mergeFuncIntoProgram(dst, sub *checker.CheckedProgram, fnName string) {
	if sub.Core != nil && dst.Core != nil {
		if cf, ok := sub.Core.Funcs[fnName]; ok {
			dst.Core.Funcs[fnName] = cf
		}
	}
	dst.CallGraph[fnName] = append([]string(nil), sub.CallGraph[fnName]...)
	copyIntoMap(dst.ExprTypes, sub.ExprTypes)
	copyIntoMap(dst.Coercions, sub.Coercions)
	copyIntoMap(dst.NarrowedIdents, sub.NarrowedIdents)
	copyIntoMap(dst.SchemaReads, sub.SchemaReads)
	copyIntoMap(dst.SchemaViews, sub.SchemaViews)
	copyIntoMap(dst.EmitInfos, sub.EmitInfos)
	copyIntoMap(dst.TypeParses, sub.TypeParses)
	copyIntoMap(dst.TypeWidens, sub.TypeWidens)
	copyIntoMap(dst.TryKinds, sub.TryKinds)
	copyIntoMap(dst.MatchValueMode, sub.MatchValueMode)
	copyIntoMap(dst.VarTypes, sub.VarTypes)
	copyIntoMap(dst.PendingTags, sub.PendingTags)
	copyIntoMap(dst.EmitInvalidatedTags, sub.EmitInvalidatedTags)
	copyIntoMap(dst.CallInvalidatedTags, sub.CallInvalidatedTags)
	copyIntoMap(dst.CallConsumedTags, sub.CallConsumedTags)
	if slots, ok := sub.FuncDeferredTags[fnName]; ok {
		dst.FuncDeferredTags[fnName] = slots
	}
	copyIntoMap(dst.CallDeferredTarget, sub.CallDeferredTarget)
	copyIntoMap(dst.CallClearedDeferred, sub.CallClearedDeferred)
	copyIntoMap(dst.AssignClearedDeferred, sub.AssignClearedDeferred)
	copyIntoMap(dst.TryTransferredTags, sub.TryTransferredTags)
	copyIntoMap(dst.MatchTransferredTags, sub.MatchTransferredTags)
	copyIntoMap(dst.EmitWriteInvalidations, sub.EmitWriteInvalidations)
	copyIntoMap(dst.CallWriteInvalidations, sub.CallWriteInvalidations)
	copyIntoMap(dst.ProvedSafeOps, sub.ProvedSafeOps)
	copyIntoMap(dst.ExprIntervals, sub.ExprIntervals)
	copyIntoMap(dst.IdentSymID, sub.IdentSymID)
	copyIntoMap(dst.DeclSymID, sub.DeclSymID)
	copyIntoMap(dst.AssignSymID, sub.AssignSymID)

	// Replace CheckedOps entries belonging to fnName with freshly analyzed ones.
	filtered := dst.CheckedOps[:0]
	for _, rec := range dst.CheckedOps {
		if rec.Func != fnName {
			filtered = append(filtered, rec)
		}
	}
	for _, rec := range sub.CheckedOps {
		if rec.Func == fnName {
			filtered = append(filtered, rec)
		}
	}
	dst.CheckedOps = filtered
}
