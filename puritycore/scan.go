package puritycore

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

// Scan analyzes the specified Go import paths and produces a deterministic Lockfile.
func Scan(pkgPaths []string, opts Options) (*Lockfile, error) {
	var err error
	opts, err = ResolveEnv(opts)
	if err != nil {
		return nil, err
	}
	bctx := NewBuildContext(opts.GoRoot, opts.GOOS, opts.GOARCH)
	fset := token.NewFileSet()

	s := &scanner{
		opts:          opts,
		fset:          fset,
		bctx:          bctx,
		exportImp:     newExportImporter(fset, bctx.GOROOT, opts.GOOS, opts.GOARCH),
		pkgs:          make(map[string]*loadedPkg),
		loading:       make(map[string]bool),
		results:       make(map[string]funcResult),
		nodeIndex:     make(map[string]int),
		nodeLow:       make(map[string]int),
		onStack:       make(map[string]bool),
		selfRecursive: make(map[string]bool),
		specCount:     make(map[string]int),
		specSeen:      make(map[string]bool),
		waivers:       make(map[string][]WaiverEntry),
		rejectedSeen:  make(map[string]bool),
		initVisiting:  make(map[string]bool),
		touched:       make(map[string]bool),
	}

	if opts.WaiversPath != "" {
		wmap, err := loadWaiversFile(opts.WaiversPath)
		if err != nil {
			return nil, err
		}
		s.waivers = wmap
	}

	sortedPkgs := append([]string(nil), pkgPaths...)
	sort.Strings(sortedPkgs)

	var stdlibRoots []string
	for _, impPath := range sortedPkgs {
		if opts.SrcDir != "" {
			cand := filepath.Join(opts.SrcDir, filepath.FromSlash(impPath))
			if st, err := os.Stat(cand); err == nil && st.IsDir() {
				continue
			}
		}
		stdlibRoots = append(stdlibRoots, impPath)
	}
	s.exportImp.preload(stdlibRoots)

	lf := &Lockfile{
		Version:   1,
		GoVersion: opts.GoVersion,
		GOOS:      opts.GOOS,
		GOARCH:    opts.GOARCH,
		Packages:  make(map[string]*PackageReport, len(sortedPkgs)),
	}
	symbolBlockers := make(map[string]map[string]bool)
	for _, impPath := range sortedPkgs {
		lp := s.loadPackage(impPath)
		rep := &PackageReport{
			InitPure: true,
			Files:    lp.files,
			Symbols:  make(map[string]*SymbolReport),
		}
		if rep.Files == nil {
			rep.Files = map[string]string{}
		}
		if lp.loadErr != "" {
			rep.InitPure = false
			rep.InitReason = lp.loadErr
			lf.Packages[impPath] = rep
			continue
		}
		if lp.hasSyso {
			rep.InitPure = false
			rep.InitReason = "package contains precompiled .syso object"
		} else if lp.hasCgo {
			rep.InitPure = false
			rep.InitReason = "package imports \"C\" (cgo)"
		} else if len(lp.typeErrors) > 0 {
			rep.InitPure = false
			rep.InitReason = fmt.Sprintf("type-checker error in %s: %s", lp.importPath, lp.typeErrors[0])
		} else {
			initOK, initReason := s.analyzeInits(lp)
			rep.InitPure = initOK
			rep.InitReason = initReason
		}
		if lp.pkg != nil {
			scope := lp.pkg.Scope()
			for _, name := range scope.Names() {
				obj := scope.Lookup(name)
				fn, ok := obj.(*types.Func)
				if !ok || !fn.Exported() {
					continue
				}
				res := s.analyzeFuncObj(lp, fn)
				rep.Symbols[name] = &SymbolReport{
					Status:         res.status,
					ReadOnlyParams: res.readOnlyParams,
					Reason:         res.reason,
					Waived:         res.waived,
					Cert:           buildPurityCert(string(res.status), res.directCallees, res.readOnlyParams, res.mutatesGlobals, res.escapesGlobals),
				}
				if statusRank(res.status) >= statusRank(Conditional) {
					bs := copyStringSet(res.blockers)
					if len(bs) == 0 {
						bs = map[string]bool{impPath + "." + name: true}
					}
					symbolBlockers[impPath+"."+name] = bs
				}
			}
		}
		lf.Packages[impPath] = rep
	}
	depFiles := make(map[string]map[string]string)
	for impPath, lp := range s.pkgs {
		if _, isRoot := lf.Packages[impPath]; isRoot {
			continue
		}
		if len(lp.files) == 0 {
			continue
		}
		cp := make(map[string]string, len(lp.files))
		for fn, h := range lp.files {
			cp[fn] = h
		}
		depFiles[impPath] = cp
	}
	if len(depFiles) > 0 {
		lf.DepFiles = depFiles
	}
	lf.BlockerImpact = computeBlockerImpact(symbolBlockers)
	sort.Strings(s.waiverRejections)
	lf.WaiverRejections = s.waiverRejections
	return lf, nil
}

func funcKey(importPath string, fn *types.Func) string {
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	if recv := sig.Recv(); recv != nil {
		return fmt.Sprintf("%s.(%s).%s", importPath, recv.Type().String(), fn.Name())
	}
	return importPath + "." + fn.Name()
}

func specFuncKey(baseKey string, bindings map[int]cbBinding) string {
	if len(bindings) == 0 {
		return baseKey
	}
	idxs := make([]int, 0, len(bindings))
	for i := range bindings {
		idxs = append(idxs, i)
	}
	sort.Ints(idxs)
	var b strings.Builder
	b.WriteString(baseKey)
	b.WriteByte('<')
	for pos, i := range idxs {
		if pos > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(i))
		b.WriteByte('=')
		b.WriteString(bindings[i].key)
	}
	b.WriteByte('>')
	return b.String()
}

func formatLitKey(st Status, ro []bool) string {
	var b strings.Builder
	b.WriteString("lit:")
	b.WriteString(string(st))
	b.WriteByte(':')
	for _, r := range ro {
		if r {
			b.WriteByte('T')
		} else {
			b.WriteByte('F')
		}
	}
	return b.String()
}

func isMathFloatBitsIntrinsic(importPath string, fn *types.Func, fd *ast.FuncDecl, info *types.Info, validGoRoot bool) bool {
	if !validGoRoot || importPath != "math" || fn == nil || fd == nil || info == nil {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() != nil || sig.Params().Len() != 1 || sig.Results().Len() != 1 {
		return false
	}
	pb, ok1 := sig.Params().At(0).Type().(*types.Basic)
	rb, ok2 := sig.Results().At(0).Type().(*types.Basic)
	if !ok1 || !ok2 {
		return false
	}
	sigMatch := false
	switch fn.Name() {
	case "Float64bits":
		sigMatch = pb.Kind() == types.Float64 && rb.Kind() == types.Uint64
	case "Float64frombits":
		sigMatch = pb.Kind() == types.Uint64 && rb.Kind() == types.Float64
	case "Float32bits":
		sigMatch = pb.Kind() == types.Float32 && rb.Kind() == types.Uint32
	case "Float32frombits":
		sigMatch = pb.Kind() == types.Uint32 && rb.Kind() == types.Float32
	}
	if !sigMatch || fd.Type == nil || fd.Type.Params == nil || len(fd.Type.Params.List) != 1 || len(fd.Type.Params.List[0].Names) != 1 {
		return false
	}
	paramObj := info.Defs[fd.Type.Params.List[0].Names[0]]
	if paramObj == nil || fd.Body == nil || len(fd.Body.List) != 1 {
		return false
	}
	ret, ok := fd.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	deref, ok := unwrapParens(ret.Results[0]).(*ast.StarExpr)
	if !ok {
		return false
	}
	cast, ok := unwrapParens(deref.X).(*ast.CallExpr)
	if !ok || len(cast.Args) != 1 {
		return false
	}
	castTV, ok := info.Types[cast.Fun]
	if !ok || !castTV.IsType() {
		return false
	}
	ptrT, ok := castTV.Type.Underlying().(*types.Pointer)
	if !ok || !types.Identical(ptrT.Elem(), rb) {
		return false
	}
	uptr, ok := unwrapParens(cast.Args[0]).(*ast.CallExpr)
	if !ok || len(uptr.Args) != 1 {
		return false
	}
	uTV, ok := info.Types[uptr.Fun]
	if !ok || !uTV.IsType() {
		return false
	}
	ub, ok := types.Unalias(uTV.Type).(*types.Basic)
	if !ok || ub.Kind() != types.UnsafePointer {
		return false
	}
	addr, ok := unwrapParens(uptr.Args[0]).(*ast.UnaryExpr)
	if !ok || addr.Op != token.AND {
		return false
	}
	pid, ok := unwrapParens(addr.X).(*ast.Ident)
	return ok && info.Uses[pid] == paramObj
}

func allTrueBools(n int) []bool {
	if n == 0 {
		return nil
	}
	ro := make([]bool, n)
	for i := range ro {
		ro[i] = true
	}
	return ro
}

func joinFuncResult(prev, cur funcResult, paramCount int) (funcResult, bool) {
	st, reason := worse(prev.status, prev.reason, cur.status, cur.reason)
	var ro []bool
	changed := st != prev.status
	if paramCount > 0 {
		ro = make([]bool, paramCount)
		for i := 0; i < paramCount; i++ {
			p := i < len(prev.readOnlyParams) && prev.readOnlyParams[i]
			c := i < len(cur.readOnlyParams) && cur.readOnlyParams[i]
			ro[i] = p && c
			if ro[i] != p {
				changed = true
			}
		}
	}
	blockers := copyStringSet(prev.blockers)
	if len(cur.blockers) > 0 {
		if blockers == nil {
			blockers = make(map[string]bool, len(cur.blockers))
		}
		for b := range cur.blockers {
			if !blockers[b] {
				blockers[b] = true
				changed = true
			}
		}
	}
	callees := copyStringSet(prev.directCallees)
	if len(cur.directCallees) > 0 {
		if callees == nil {
			callees = make(map[string]bool, len(cur.directCallees))
		}
		for c := range cur.directCallees {
			if !callees[c] {
				callees[c] = true
				changed = true
			}
		}
	}
	mutGlob := prev.mutatesGlobals || cur.mutatesGlobals
	if mutGlob != prev.mutatesGlobals {
		changed = true
	}
	escGlob := prev.escapesGlobals || cur.escapesGlobals
	if escGlob != prev.escapesGlobals {
		changed = true
	}
	prevOK := prev.status != Impure || prev.paramAliasOnly
	curOK := cur.status != Impure || cur.paramAliasOnly
	paramAliasOnly := st == Impure && prevOK && curOK
	if paramAliasOnly != prev.paramAliasOnly {
		changed = true
	}
	deps := mergeSortedStrings(prev.deps, cur.deps)
	if len(deps) != len(prev.deps) {
		changed = true
	}
	return funcResult{
		status:               st,
		reason:               reason,
		readOnlyParams:       ro,
		blockers:             blockers,
		directCallees:        callees,
		mutatesGlobals:       mutGlob,
		escapesGlobals:       escGlob,
		paramAliasOnly:       paramAliasOnly,
		readsNonSentinelGlob: prev.readsNonSentinelGlob || cur.readsNonSentinelGlob,
		deps:                 deps,
	}, changed || (cur.readsNonSentinelGlob && !prev.readsNonSentinelGlob)
}

func hasASTRecvTypeParams(recv *ast.FieldList) bool {
	if recv == nil || len(recv.List) == 0 {
		return false
	}
	t := recv.List[0].Type
	for {
		switch x := t.(type) {
		case *ast.ParenExpr:
			t = x.X
		case *ast.StarExpr:
			t = x.X
		case *ast.IndexExpr, *ast.IndexListExpr:
			return true
		default:
			return false
		}
	}
}

func hasGenericSignature(sig *types.Signature, fd *ast.FuncDecl) (recvTP, funcTP bool) {
	recvTP = (sig.RecvTypeParams() != nil && sig.RecvTypeParams().Len() > 0) || (fd != nil && hasASTRecvTypeParams(fd.Recv))
	funcTP = (sig.TypeParams() != nil && sig.TypeParams().Len() > 0) || (fd != nil && fd.Type != nil && fd.Type.TypeParams != nil && fd.Type.TypeParams.NumFields() > 0)
	return recvTP, funcTP
}

func (s *scanner) analyzeFuncObj(lp *loadedPkg, fn *types.Func) funcResult {
	return s.analyzeFuncSpecialized(lp, fn, nil)
}

func (s *scanner) analyzeFuncSpecialized(lp *loadedPkg, fn *types.Func, bindings map[int]cbBinding) funcResult {
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	paramCount := sig.Params().Len()
	if sig.Recv() != nil {
		paramCount++
	}
	defaultRO := make([]bool, paramCount)
	if lp.hasSyso {
		return funcResult{status: Inconclusive, readOnlyParams: defaultRO, reason: "package contains precompiled .syso object", blockers: map[string]bool{"syso:" + lp.importPath: true}}
	}
	if lp.hasCgo {
		return funcResult{status: Inconclusive, readOnlyParams: defaultRO, reason: "package uses cgo import \"C\"", blockers: map[string]bool{"cgo:" + lp.importPath: true}}
	}
	if len(lp.typeErrors) > 0 {
		return funcResult{status: Inconclusive, readOnlyParams: defaultRO, reason: fmt.Sprintf("type-checker error in %s: %s", lp.importPath, lp.typeErrors[0]), blockers: map[string]bool{"typeerr:" + lp.importPath: true}}
	}
	baseKey := funcKey(lp.importPath, fn)
	fd := lp.funcDecls[fn]
	if isMathFloatBitsIntrinsic(lp.importPath, fn, fd, lp.info, isUsableGoRoot(s.bctx.GOROOT) && !s.isSrcDirOverride(lp)) {
		res := funcResult{status: PureTotal, readOnlyParams: []bool{true}, deps: []string{lp.importPath}}
		s.markDeps(res.deps)
		s.results[baseKey] = res
		return res
	}
	_, _ = hasGenericSignature(sig, fd)
	if _, bad := lp.directives[fn.Name()]; bad || fd == nil || fd.Body == nil {
		bindings = nil
	}
	key := specFuncKey(baseKey, bindings)
	if len(bindings) > 0 {
		if _, cached := s.results[key]; !cached && !s.onStack[key] && !s.inSCCSet[key] {
			if s.specDepth >= maxSpecDepth || (!s.specSeen[key] && s.specCount[baseKey] >= maxSpecsPerFunc) {
				bindings = nil
				key = baseKey
			} else if !s.specSeen[key] {
				s.specSeen[key] = true
				s.specCount[baseKey]++
			}
		}
	}

	if res, ok := s.results[key]; ok {
		s.markDep(lp.importPath)
		s.markDeps(res.deps)
		return res
	}
	if dir, bad := lp.directives[fn.Name()]; bad {
		res := funcResult{status: Inconclusive, readOnlyParams: defaultRO, reason: fmt.Sprintf("directive %s", dir), blockers: map[string]bool{baseKey: true}, deps: []string{lp.importPath}}
		res = s.applyWaiver(lp, baseKey, paramCount, len(bindings) == 0, res)
		s.markDeps(res.deps)
		s.results[key] = res
		return res
	}
	if fd == nil || fd.Body == nil {
		res := funcResult{status: Inconclusive, readOnlyParams: defaultRO, reason: "bodyless function (assembly or linkname stub)", blockers: map[string]bool{baseKey: true}, deps: []string{lp.importPath}}
		res = s.applyWaiver(lp, baseKey, paramCount, len(bindings) == 0, res)
		s.markDeps(res.deps)
		s.results[key] = res
		return res
	}

	node := sccNode{
		key:        key,
		baseKey:    baseKey,
		lp:         lp,
		fn:         fn,
		fd:         fd,
		paramCount: paramCount,
		bindings:   bindings,
	}

	// During SCC fixed-point iteration, read summaries from the previous iteration table.
	if s.inSCCSet != nil {
		if s.inSCCSet[key] {
			return s.sccSummary[key]
		}
		// Any external callee should already be finalized; if unexpectedly unseen, isolate Tarjan traversal.
		savedSet, savedSummary, savedCur := s.inSCCSet, s.sccSummary, s.currentKey
		s.inSCCSet = nil
		s.sccSummary = nil
		s.currentKey = ""
		res := s.tarjanVisit(node)
		s.inSCCSet, s.sccSummary, s.currentKey = savedSet, savedSummary, savedCur
		return res
	}

	return s.tarjanVisit(node)
}

func (s *scanner) tarjanVisit(node sccNode) funcResult {
	callerKey := s.currentKey
	if s.onStack[node.key] {
		if callerKey == node.key {
			s.selfRecursive[node.key] = true
		}
		if callerKey != "" && s.nodeIndex[node.key] < s.nodeLow[callerKey] {
			s.nodeLow[callerKey] = s.nodeIndex[node.key]
		}
		return funcResult{status: PurePartial, readOnlyParams: allTrueBools(node.paramCount), reason: "recursive call"}
	}

	s.tarjanIndex++
	idx := s.tarjanIndex
	s.nodeIndex[node.key] = idx
	s.nodeLow[node.key] = idx
	s.onStack[node.key] = true
	s.stack = append(s.stack, node)

	if len(node.bindings) > 0 {
		s.specDepth++
	}
	s.currentKey = node.key
	firstRes := s.evalNode(node)
	s.currentKey = callerKey
	if len(node.bindings) > 0 {
		s.specDepth--
	}

	if s.nodeLow[node.key] == idx {
		var scc []sccNode
		for {
			top := s.stack[len(s.stack)-1]
			s.stack = s.stack[:len(s.stack)-1]
			delete(s.onStack, top.key)
			scc = append(scc, top)
			if top.key == node.key {
				break
			}
		}
		isCyclic := len(scc) > 1 || s.selfRecursive[node.key]
		for _, m := range scc {
			delete(s.nodeIndex, m.key)
			delete(s.nodeLow, m.key)
			delete(s.selfRecursive, m.key)
		}
		if !isCyclic {
			finalRes := s.applyWaiver(node.lp, node.baseKey, node.paramCount, len(node.bindings) == 0, firstRes)
			s.results[node.key] = finalRes
			return finalRes
		}

		// Sort SCC members canonically so fixed-point propagation order is independent of entry symbol.
		sort.Slice(scc, func(i, j int) bool { return scc[i].key < scc[j].key })
		inSet := make(map[string]bool, len(scc))
		summary := make(map[string]funcResult, len(scc))
		totalParams := 0
		for _, m := range scc {
			inSet[m.key] = true
			summary[m.key] = funcResult{
				status:         PurePartial,
				readOnlyParams: allTrueBools(m.paramCount),
				reason:         "recursive call",
			}
			totalParams += m.paramCount
		}
		maxIter := 6*len(scc) + totalParams + 16
		if maxIter < 32 {
			maxIter = 32
		}
		converged := false
		for iter := 0; iter < maxIter; iter++ {
			s.inSCCSet = inSet
			s.sccSummary = summary
			next := make(map[string]funcResult, len(scc))
			changed := false
			for _, m := range scc {
				if len(m.bindings) > 0 {
					s.specDepth++
				}
				cur := s.evalNode(m)
				if len(m.bindings) > 0 {
					s.specDepth--
				}
				joined, c := joinFuncResult(summary[m.key], cur, m.paramCount)
				if c {
					changed = true
				}
				next[m.key] = joined
			}
			summary = next
			if !changed {
				converged = true
				break
			}
		}
		s.inSCCSet = nil
		s.sccSummary = nil
		if !converged {
			for _, m := range scc {
				summary[m.key] = funcResult{
					status:         Inconclusive,
					readOnlyParams: make([]bool, m.paramCount),
					reason:         "recursive purity fixed-point did not converge",
					blockers:       map[string]bool{m.baseKey: true},
					deps:           summary[m.key].deps,
				}
			}
		}
		for _, m := range scc {
			finalRes := s.applyWaiver(m.lp, m.baseKey, m.paramCount, len(m.bindings) == 0, summary[m.key])
			s.results[m.key] = finalRes
		}
		return s.results[node.key]
	}

	// Part of an enclosing SCC: propagate lowlink upward without caching results yet.
	if callerKey != "" && s.nodeLow[node.key] < s.nodeLow[callerKey] {
		s.nodeLow[callerKey] = s.nodeLow[node.key]
	}
	return firstRes
}

func (s *scanner) evalNode(node sccNode) funcResult {
	s.pushDepFrame()
	s.markDep(node.lp.importPath)
	s.markDeps(node.lp.loadDeps)
	fa := newFuncAnalyzer(s, node.lp, node.fd, false, node.bindings)
	fa.visitBlock(node.fd.Body)
	res := fa.finalize(node.baseKey, node.paramCount)
	res.deps = s.popDepFrame()
	return res
}

func (s *scanner) pushDepFrame() {
	s.depStack = append(s.depStack, make(map[string]bool))
}

func (s *scanner) popDepFrame() []string {
	n := len(s.depStack)
	if n == 0 {
		return nil
	}
	top := s.depStack[n-1]
	s.depStack = s.depStack[:n-1]
	out := make([]string, 0, len(top))
	for p := range top {
		out = append(out, p)
		if n > 1 {
			s.depStack[n-2][p] = true
		}
	}
	sort.Strings(out)
	return out
}

func (s *scanner) markDep(importPath string) {
	if importPath == "" {
		return
	}
	s.touched[importPath] = true
	if n := len(s.depStack); n > 0 {
		s.depStack[n-1][importPath] = true
	}
}

func (s *scanner) markDeps(deps []string) {
	for _, d := range deps {
		s.markDep(d)
	}
}

func (s *scanner) sortedTouched(rootPkg string) []string {
	var out []string
	for p := range s.touched {
		if p == rootPkg {
			continue
		}
		if lp := s.pkgs[p]; lp != nil && len(lp.files) > 0 {
			out = append(out, p)
		}
	}
	sort.Strings(out)
	return out
}

func mergeSortedStrings(a, b []string) []string {
	if len(b) == 0 {
		return a
	}
	if len(a) == 0 {
		return append([]string(nil), b...)
	}
	m := make(map[string]bool, len(a)+len(b))
	for _, s := range a {
		m[s] = true
	}
	for _, s := range b {
		m[s] = true
	}
	out := make([]string, 0, len(m))
	for s := range m {
		out = append(out, s)
	}
	sort.Strings(out)
	return out
}

func computeBlockerImpact(symbolBlockers map[string]map[string]bool) []BlockerImpactEntry {
	if len(symbolBlockers) == 0 {
		return nil
	}
	type agg struct {
		blocked int
		sole    int
		samples []string
	}
	byBlocker := make(map[string]*agg)
	syms := make([]string, 0, len(symbolBlockers))
	for sym := range symbolBlockers {
		syms = append(syms, sym)
	}
	sort.Strings(syms)
	for _, sym := range syms {
		bs := symbolBlockers[sym]
		isSole := len(bs) == 1
		for b := range bs {
			a := byBlocker[b]
			if a == nil {
				a = &agg{}
				byBlocker[b] = a
			}
			a.blocked++
			if isSole {
				a.sole++
			}
			if len(a.samples) < 5 {
				a.samples = append(a.samples, sym)
			}
		}
	}
	out := make([]BlockerImpactEntry, 0, len(byBlocker))
	for b, a := range byBlocker {
		out = append(out, BlockerImpactEntry{
			Blocker:          b,
			BlockedCount:     a.blocked,
			SoleBlockerCount: a.sole,
			SampleSymbols:    a.samples,
		})
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].SoleBlockerCount != out[j].SoleBlockerCount {
			return out[i].SoleBlockerCount > out[j].SoleBlockerCount
		}
		if out[i].BlockedCount != out[j].BlockedCount {
			return out[i].BlockedCount > out[j].BlockedCount
		}
		return out[i].Blocker < out[j].Blocker
	})
	return out
}
