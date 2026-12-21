package main

import (
	"fmt"
	"go/ast"
	"strings"
)

func (v *verifier) hasFailCode(codes ...string) bool {
	set := make(map[string]bool, len(codes))
	for _, c := range codes {
		set[c] = true
	}
	for _, f := range v.findings {
		if f.Severity == "FAIL" && set[f.Code] {
			return true
		}
	}
	return false
}

func (v *verifier) buildProofSummary() *proofSummary {
	ps := &proofSummary{
		Proved:         []string{},
		RuntimeChecked: []string{},
		Unverified:     []string{},
	}
	for _, sym := range v.lockVerifiedSyms {
		ps.Proved = append(ps.Proved, "purity lock verified: "+sym)
	}
	if v.manifest != nil {
		if !v.hasFailCode("TAMPERED_RUNTIME", "MISSING_PACKAGE") {
			ps.Proved = append(ps.Proved, "canonical rt package SHA-256 integrity")
		}
		if !v.hasFailCode("INVALID_MINT_TOKEN", "MISSING_MINT_TOKEN", "UNAUTHENTICATED_TAG_MINT", "FORGED_SEALED_LITERAL", "INVALID_SEALED_TYPE") {
			ps.Proved = append(ps.Proved, "sealed wrapper & mint.Token capability isolation")
		}
		if !v.hasFailCode("CAP_VIOLATION", "CAP_FORGED_TAG_MINT", "CAP_FLOW_ATTRIBUTION", "FLOW_CAP_MISMATCH") {
			ps.Proved = append(ps.Proved, "per-flow read/write capability scoping")
		}
		if !v.hasFailCode("PURE_FN_CALLS_IMPURE_EXTERN", "PURE_FN_SIDE_EFFECT", "PURE_FN_CALLS_FLOW") {
			ps.Proved = append(ps.Proved, "pure fn isolation")
		}
		if !v.hasFailCode("UNCONSUMED_AFFINE_WITNESS") {
			hasCons := false
			for _, f := range v.manifest.Funcs {
				if len(f.Consumes) > 0 {
					hasCons = true
					break
				}
			}
			if hasCons {
				ps.Proved = append(ps.Proved, "affine consumes witness single-use move-and-clear")
			}
		}
	}
	// Count runtime arithmetic checks, witness asserts, and Parse_* boundary calls in package main.
	safeArith := 0
	witnessAsserts := 0
	parseCalls := 0
	if mainPkg := v.pkgs["."]; mainPkg != nil {
		for _, f := range mainPkg.files {
			ast.Inspect(f, func(n ast.Node) bool {
				call, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				sel, ok := call.Fun.(*ast.SelectorExpr)
				if !ok {
					return true
				}
				switch sel.Sel.Name {
				case "SafeAdd", "SafeSub", "SafeMul", "SafeNeg", "SafeDiv", "SafeMod":
					safeArith++
				case "AssertValid", "AssertBound", "AssertFresh":
					witnessAsserts++
				default:
					if strings.HasPrefix(sel.Sel.Name, "Parse_") {
						parseCalls++
					}
				}
				return true
			})
		}
	}
	if safeArith > 0 {
		ps.RuntimeChecked = append(ps.RuntimeChecked, fmt.Sprintf("rt.Safe* int64 overflow/zero traps (%d call sites)", safeArith))
	}
	if witnessAsserts > 0 {
		ps.RuntimeChecked = append(ps.RuntimeChecked, fmt.Sprintf("flow prologue tag witness assertions (%d call sites)", witnessAsserts))
	}
	if parseCalls > 0 {
		ps.RuntimeChecked = append(ps.RuntimeChecked, fmt.Sprintf("sealed.Parse_* boundary validation (%d call sites)", parseCalls))
	}
	for _, f := range v.findings {
		if f.Severity == "INCONCLUSIVE" {
			ps.Unverified = append(ps.Unverified, fmt.Sprintf("%s: %s", f.Code, f.Message))
		}
	}
	ps.ProvedCount = len(ps.Proved)
	ps.RuntimeCount = len(ps.RuntimeChecked)
	ps.UnverifiedCount = len(ps.Unverified)
	return ps
}
