package main

import (
	"go/types"

	"probatio-ire/puritycore"
)

type recheckResult struct {
	status         string
	reason         string
	readOnlyParams []bool
	waived         bool
	directCallees  map[string]bool
	mutatesGlobals bool
	escapesGlobals bool
}

type stdlibRechecker struct {
	inner *puritycore.Rechecker
}

func newStdlibRechecker(goRoot, goVer, goos, goarch string, waivers map[string][]verifyWaiverEntry) *stdlibRechecker {
	var converted map[string][]puritycore.WaiverEntry
	if len(waivers) > 0 {
		converted = make(map[string][]puritycore.WaiverEntry, len(waivers))
		for k, list := range waivers {
			out := make([]puritycore.WaiverEntry, len(list))
			for i, w := range list {
				var ro []bool
				if w.ReadOnlyParams != nil {
					ro = make([]bool, len(w.ReadOnlyParams))
					copy(ro, w.ReadOnlyParams)
				}
				digests := make(map[string]string, len(w.FileSHA256))
				for fk, fv := range w.FileSHA256 {
					digests[fk] = fv
				}
				out[i] = puritycore.WaiverEntry{
					Symbol:         w.Symbol,
					GoVersion:      w.GoVersion,
					GOOS:           w.GOOS,
					GOARCH:         w.GOARCH,
					Status:         puritycore.Status(w.Status),
					ReadOnlyParams: ro,
					FileSHA256:     digests,
					Justification:  w.Justification,
				}
			}
			converted[k] = out
		}
	}
	return &stdlibRechecker{
		inner: puritycore.NewRechecker(goRoot, goVer, goos, goarch, converted),
	}
}

func (r *stdlibRechecker) verifySymbol(goPkg, goSym string) (bool, string, recheckResult, []string) {
	initPure, initReason, res, deps := r.inner.VerifySymbol(goPkg, goSym)
	return initPure, initReason, recheckResult{
		status:         res.Status,
		reason:         res.Reason,
		readOnlyParams: res.ReadOnlyParams,
		waived:         res.Waived,
		directCallees:  res.DirectCallees,
		mutatesGlobals: res.MutatesGlobals,
		escapesGlobals: res.EscapesGlobals,
	}, deps
}

func (r *stdlibRechecker) packageFiles(importPath string) (map[string]string, bool, bool) {
	if r == nil || r.inner == nil {
		return nil, false, false
	}
	return r.inner.PackageFiles(importPath)
}

func (r *stdlibRechecker) packageASTImports(importPath string) ([]string, bool) {
	if r == nil || r.inner == nil {
		return nil, false
	}
	return r.inner.PackageASTImports(importPath)
}

func verifyPurityCert(cert *PurityCert, derived recheckResult) error {
	return puritycore.VerifyPurityCert(cert, puritycore.RecheckResult{
		Status:         derived.status,
		Reason:         derived.reason,
		ReadOnlyParams: derived.readOnlyParams,
		Waived:         derived.waived,
		DirectCallees:  derived.directCallees,
		MutatesGlobals: derived.mutatesGlobals,
		EscapesGlobals: derived.escapesGlobals,
	})
}

func rcIsRef(t types.Type) bool {
	return puritycore.IsPointerOrRef(t)
}
