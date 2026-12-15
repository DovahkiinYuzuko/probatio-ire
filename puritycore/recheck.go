package puritycore

import (
	"fmt"
	"go/token"
	"go/types"
)

// Rechecker performs cached, on-demand purity re-analysis backed by the single-source scanner engine.
type Rechecker struct {
	s *scanner
}

// NewRechecker constructs an isolated purity rechecker for GOROOT packages under goVer/goos/goarch.
func NewRechecker(goRoot, goVer, goos, goarch string, waivers map[string][]WaiverEntry) *Rechecker {
	bctx := NewBuildContext(goRoot, goos, goarch)
	fset := token.NewFileSet()
	wcopy := make(map[string][]WaiverEntry, len(waivers))
	for k, list := range waivers {
		wcopy[k] = append([]WaiverEntry(nil), list...)
	}
	return &Rechecker{
		s: &scanner{
			opts: Options{
				GoRoot:    goRoot,
				GoVersion: goVer,
				GOOS:      goos,
				GOARCH:    goarch,
			},
			fset:          fset,
			bctx:          bctx,
			exportImp:     newExportImporter(fset, bctx.GOROOT, goos, goarch),
			pkgs:          make(map[string]*loadedPkg),
			loading:       make(map[string]bool),
			results:       make(map[string]funcResult),
			nodeIndex:     make(map[string]int),
			nodeLow:       make(map[string]int),
			onStack:       make(map[string]bool),
			selfRecursive: make(map[string]bool),
			specCount:     make(map[string]int),
			specSeen:      make(map[string]bool),
			waivers:       wcopy,
			rejectedSeen:  make(map[string]bool),
			initVisiting:  make(map[string]bool),
			touched:       make(map[string]bool),
		},
	}
}

// VerifySymbol derives init purity, symbol purity, and transitive touched package dependencies for goPkg.goSym.
func (r *Rechecker) VerifySymbol(goPkg, goSym string) (initPure bool, initReason string, symRes RecheckResult, touchedDeps []string) {
	s := r.s
	s.touched = make(map[string]bool)
	s.depStack = nil
	s.exportImp.preload([]string{goPkg})
	lp := s.loadPackage(goPkg)
	if lp.loadErr != "" {
		return false, lp.loadErr, RecheckResult{Status: string(Inconclusive), Reason: lp.loadErr}, s.sortedTouched(goPkg)
	}
	defaultRO := func() []bool {
		if lp.pkg == nil {
			return nil
		}
		fn, ok := lp.pkg.Scope().Lookup(goSym).(*types.Func)
		if !ok || !fn.Exported() {
			return nil
		}
		sig, ok := fn.Type().(*types.Signature)
		if !ok {
			return nil
		}
		n := sig.Params().Len()
		if sig.Recv() != nil {
			n++
		}
		if n == 0 {
			return nil
		}
		return make([]bool, n)
	}
	if lp.hasSyso {
		msg := "package contains precompiled .syso object"
		return false, msg, RecheckResult{Status: string(Inconclusive), ReadOnlyParams: defaultRO(), Reason: msg}, s.sortedTouched(goPkg)
	}
	if lp.hasCgo {
		msg := "package imports \"C\" (cgo)"
		return false, msg, RecheckResult{Status: string(Inconclusive), ReadOnlyParams: defaultRO(), Reason: msg}, s.sortedTouched(goPkg)
	}
	if len(lp.typeErrors) > 0 {
		msg := fmt.Sprintf("type-checker error in %s: %s", lp.importPath, lp.typeErrors[0])
		return false, msg, RecheckResult{Status: string(Inconclusive), ReadOnlyParams: defaultRO(), Reason: msg}, s.sortedTouched(goPkg)
	}
	initPure, initReason = s.analyzeInits(lp)
	obj := lp.pkg.Scope().Lookup(goSym)
	fn, ok := obj.(*types.Func)
	if !ok || !fn.Exported() {
		return initPure, initReason, RecheckResult{Status: string(Inconclusive), Reason: "exported function not found in GOROOT source"}, s.sortedTouched(goPkg)
	}
	symRes = s.analyzeFuncObj(lp, fn).toRecheckResult()
	return initPure, initReason, symRes, s.sortedTouched(goPkg)
}
