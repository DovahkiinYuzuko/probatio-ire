package main

import (
	"fmt"
	"go/types"
	"strings"
)

func (v *verifier) isLockVerifiedPure(goPkg, goSym string) (okPure bool, mismatch bool, detail string) {
	if v.purityLock == nil {
		return false, false, ""
	}
	pkgEntry, ok := v.purityLock.Packages[goPkg]
	if !ok {
		return false, false, ""
	}
	sym := goPkg + "." + goSym
	symEntry, hasSym := pkgEntry.Symbols[goSym]
	if v.rechecker == nil {
		v.rechecker = newStdlibRechecker(v.goRoot, v.goVersion, v.goos, v.goarch, v.purityWaivers)
	}
	derivedInitPure, derivedInitReason, derivedSym, touchedDeps := v.rechecker.verifySymbol(goPkg, goSym)
	if !v.verifyLockClosureForPkg(goPkg, touchedDeps) {
		return false, true, fmt.Sprintf("purity lock digest mismatch in import closure of %s", goPkg)
	}
	for _, dep := range touchedDeps {
		_, inPkgs := v.purityLock.Packages[dep]
		_, inDeps := v.purityLock.DepFiles[dep]
		if !inPkgs && !inDeps {
			msg := fmt.Sprintf("purity lock is missing transitive dependency digests for %q (required by %s)", dep, sym)
			v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
			return false, true, msg
		}
	}
	if pkgEntry.InitPure && !derivedInitPure {
		msg := fmt.Sprintf("forged init_pure=true for package %s (independent re-analysis: %s)", goPkg, derivedInitReason)
		v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
		return false, true, msg
	}
	if !pkgEntry.InitPure {
		return false, false, fmt.Sprintf("package %s init() is not pure (%s)", goPkg, pkgEntry.InitReason)
	}
	if !hasSym {
		return false, false, ""
	}
	var certErr error
	if symEntry.Cert != nil {
		certErr = verifyPurityCert(symEntry.Cert, derivedSym)
	}
	if symEntry.Waived && !derivedSym.waived {
		msg := fmt.Sprintf("symbol %s is marked waived=true in purity lock without a matching audited --waivers entry", sym)
		v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
		if certErr != nil {
			v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
		}
		return false, true, msg
	}
	if lockStatusRank(symEntry.Status) < lockStatusRank(derivedSym.status) {
		msg := fmt.Sprintf("purity lock claims %s is %s, but independent GOROOT re-analysis derived %s (%s)", sym, symEntry.Status, derivedSym.status, derivedSym.reason)
		v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
		if certErr != nil {
			v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
		}
		return false, true, msg
	}
	if len(derivedSym.readOnlyParams) > 0 {
		if len(symEntry.ReadOnlyParams) != len(derivedSym.readOnlyParams) {
			msg := fmt.Sprintf("purity lock read_only_params length mismatch for %s (lock=%d, derived=%d)", sym, len(symEntry.ReadOnlyParams), len(derivedSym.readOnlyParams))
			v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
			if certErr != nil {
				v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
			}
			return false, true, msg
		}
		for i, derivedRO := range derivedSym.readOnlyParams {
			if symEntry.ReadOnlyParams[i] && !derivedRO {
				msg := fmt.Sprintf("purity lock claims param %d of %s is read-only, but independent re-analysis found mutation", i, sym)
				v.addFail("PURITY_LOCK_MISMATCH", sym, "%s", msg)
				if certErr != nil {
					v.addFail("PURITY_CERT_MISMATCH", sym, "purity certificate verification failed for %s: %v", sym, certErr)
				}
				return false, true, msg
			}
		}
	}
	if certErr != nil {
		msg := fmt.Sprintf("purity certificate verification failed for %s: %v", sym, certErr)
		v.addFail("PURITY_CERT_MISMATCH", sym, "%s", msg)
		return false, true, msg
	}
	v.verifiedROParams[sym] = derivedSym.readOnlyParams
	if symEntry.Status == "PURE_TOTAL" || symEntry.Status == "PURE_PARTIAL" || symEntry.Status == "PURE_ISOLATED_MUT" {
		return true, false, symEntry.Status
	}
	return false, false, fmt.Sprintf("purity lock classifies %s as %s (%s)", sym, symEntry.Status, symEntry.Reason)
}

func isGoIdentByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

func normalizeGoTypeAliases(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); {
		if isGoIdentByte(s[i]) {
			start := i
			for i < len(s) && isGoIdentByte(s[i]) {
				i++
			}
			tok := s[start:i]
			// Do not rewrite selector fields or package path segments (preceded by '.' or '/', or followed by '.' or '/').
			prevSep := start > 0 && (s[start-1] == '.' || s[start-1] == '/')
			nextSep := i < len(s) && (s[i] == '.' || s[i] == '/')
			if !prevSep && !nextSep {
				switch tok {
				case "rune":
					b.WriteString("int32")
					continue
				case "byte":
					b.WriteString("uint8")
					continue
				}
			}
			b.WriteString(tok)
		} else {
			b.WriteByte(s[i])
			i++
		}
	}
	return b.String()
}

func goTypeStringEqual(got, want string) bool {
	return normalizeGoTypeAliases(got) == normalizeGoTypeAliases(want)
}

func (v *verifier) verifyExterns() {
	typeBase := make(map[string]string)
	for _, t := range v.manifest.Types {
		typeBase[t.Name] = t.Base
	}
	opaqueMap := make(map[string]manifestOpaqueType)
	for _, ot := range v.manifest.OpaqueTypes {
		opaqueMap[ot.Name] = ot
	}
	for _, ext := range v.manifest.Externs {
		sym := ext.GoPkg + "." + ext.GoSymbol
		if isForbiddenFFIPkg(ext.GoPkg) {
			v.addFail("FORBIDDEN_IMPORT", sym, "extern %q references forbidden Go package %q", ext.Name, ext.GoPkg)
			continue
		}
		pkg, err := v.imp.Import(ext.GoPkg)
		if err != nil {
			v.addInconclusive("EXTERN_PKG_UNRESOLVED", sym, "unable to load Go export data for %q: %v", ext.GoPkg, err)
			continue
		}
		obj := pkg.Scope().Lookup(ext.GoSymbol)
		if obj == nil || !obj.Exported() {
			v.addFail("EXTERN_SYMBOL_NOT_FOUND", sym, "extern %q: exported symbol %s not found", ext.Name, sym)
			continue
		}
		fn, ok := obj.(*types.Func)
		if !ok {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: %s is not a function", ext.Name, sym)
			continue
		}
		sig := fn.Type().(*types.Signature)
		if sig.Recv() != nil {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: %s must be a package-level function, not a method", ext.Name, sym)
			continue
		}
		if sig.Variadic() {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: variadic Go function %s is unsupported", ext.Name, sym)
			continue
		}
		if sig.Params().Len() != len(ext.Params) {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: manifest declares %d params, Go %s expects %d", ext.Name, len(ext.Params), sym, sig.Params().Len())
		} else {
			for i, p := range ext.Params {
				pt := stripParamName(p)
				hint := ""
				if i < len(ext.ParamGoTypes) {
					hint = ext.ParamGoTypes[i]
				}
				want, ok := ireExternParamGoType(pt, hint, typeBase, opaqueMap)
				if !ok {
					v.addInconclusive("EXTERN_TYPE_UNSUPPORTED", sym, "extern %q param %d type %q is outside verifier mapping", ext.Name, i, pt)
					continue
				}
				got := sig.Params().At(i).Type().String()
				if !goTypeStringEqual(got, want) {
					v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q param %d: manifest %q expects Go %s, actual Go type is %s", ext.Name, i, pt, want, got)
				}
			}
		}
		wantRets, ok := ireExternReturnGoTypes(ext.Return, ext.ReturnGoType, ext.Lift, typeBase, opaqueMap)
		if !ok {
			v.addInconclusive("EXTERN_TYPE_UNSUPPORTED", sym, "extern %q return type %q is outside verifier mapping", ext.Name, ext.Return)
		} else if sig.Results().Len() != len(wantRets) {
			v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q: manifest return %q expects %d Go results, actual %s returns %d", ext.Name, ext.Return, len(wantRets), sym, sig.Results().Len())
		} else {
			for i, want := range wantRets {
				got := sig.Results().At(i).Type().String()
				if !goTypeStringEqual(got, want) {
					v.addFail("EXTERN_SIGNATURE_MISMATCH", sym, "extern %q return %d: manifest %q expects Go %s, actual Go type is %s", ext.Name, i, ext.Return, want, got)
				}
			}
		}
		if ext.Pure {
			if v.purityLockRequested {
				if v.purityLock == nil {
					v.addFail("PURITY_LOCK_REJECTED", sym, "extern pure %q (%s) rejected because --purity-lock failed verification", ext.Name, sym)
					continue
				}
				lockOK, lockMismatch, lockDetail := v.isLockVerifiedPure(ext.GoPkg, ext.GoSymbol)
				if lockMismatch {
					continue
				}
				if lockOK {
					v.lockVerifiedSyms = append(v.lockVerifiedSyms, fmt.Sprintf("%s (%s)", sym, lockDetail))
				} else if lockDetail != "" {
					v.addFail("PURITY_LOCK_REJECTED", sym, "extern pure %q (%s) rejected under --purity-lock: %s", ext.Name, sym, lockDetail)
				} else {
					v.addFail("PURITY_LOCK_REJECTED", sym, "extern pure %q (%s) is not verified pure in --purity-lock", ext.Name, sym)
				}
			} else if !knownPureStdlib[sym] {
				v.addInconclusive("UNVERIFIED_EFFECT", sym, "extern pure %q (%s) is not in the curated known-pure Go stdlib allowlist or verified --purity-lock", ext.Name, sym)
			}
		}
	}
}

func stripParamName(p string) string {
	if _, rhs, ok := strings.Cut(p, ":"); ok {
		return strings.TrimSpace(rhs)
	}
	return strings.TrimSpace(p)
}

func ireExternParamGoType(t, goHint string, typeBase map[string]string, opaqueMap map[string]manifestOpaqueType) (string, bool) {
	if base, ok := typeBase[t]; ok {
		t = base
	}
	if ot, ok := opaqueMap[t]; ok {
		if ot.IsPointer {
			return "*" + ot.GoPkg + "." + ot.GoType, true
		}
		return ot.GoPkg + "." + ot.GoType, true
	}
	switch t {
	case "string":
		return "string", true
	case "int":
		switch goHint {
		case "int64", "int32", "rune", "uint8", "byte":
			return goHint, true
		default:
			return "int", true
		}
	case "uint64":
		return "uint64", true
	case "float64":
		return "float64", true
	case "bool":
		return "bool", true
	case "bytes":
		return "[]byte", true
	default:
		if strings.HasPrefix(t, "List<") && strings.HasSuffix(t, ">") {
			inner := strings.TrimSpace(t[len("List<") : len(t)-1])
			if inner == "int" && (goHint == "[]int64" || goHint == "int64") {
				return "[]int64", true
			}
			elem, ok := ireExternParamGoType(inner, "", typeBase, opaqueMap)
			if ok {
				return "[]" + elem, true
			}
		}
		if strings.HasPrefix(t, "Map<") && strings.HasSuffix(t, ">") {
			inner := strings.TrimSpace(t[len("Map<") : len(t)-1])
			kPart, vPart, hasComma := strings.Cut(inner, ",")
			if !hasComma || strings.TrimSpace(kPart) != "string" {
				return "", false
			}
			valName := strings.TrimSpace(vPart)
			if valName == "int" && (goHint == "map[string]int64" || goHint == "int64") {
				return "map[string]int64", true
			}
			elem, ok := ireExternParamGoType(valName, "", typeBase, opaqueMap)
			if ok {
				return "map[string]" + elem, true
			}
		}
		return "", false
	}
}

func ireExternReturnGoTypes(t, retHint, lift string, typeBase map[string]string, opaqueMap map[string]manifestOpaqueType) ([]string, bool) {
	t = strings.TrimSpace(t)
	switch lift {
	case "error":
		if !strings.HasPrefix(t, "Result<") || !strings.HasSuffix(t, ">") {
			return nil, false
		}
		inner := strings.TrimSpace(t[len("Result<") : len(t)-1])
		comma := strings.LastIndexByte(inner, ',')
		if comma < 0 || strings.TrimSpace(inner[comma+1:]) != "Error" {
			return nil, false
		}
		okPart := strings.TrimSpace(inner[:comma])
		if okPart == "Unit" {
			return []string{"error"}, true
		}
		gt, ok := ireExternParamGoType(okPart, retHint, typeBase, opaqueMap)
		if !ok {
			return nil, false
		}
		return []string{gt, "error"}, true
	case "bool":
		var inner string
		if strings.HasSuffix(t, "?") {
			inner = strings.TrimSpace(t[:len(t)-1])
		} else if strings.HasPrefix(t, "Option<") && strings.HasSuffix(t, ">") {
			inner = strings.TrimSpace(t[len("Option<") : len(t)-1])
		} else {
			return nil, false
		}
		gt, ok := ireExternParamGoType(inner, retHint, typeBase, opaqueMap)
		if !ok {
			return nil, false
		}
		return []string{gt, "bool"}, true
	}
	if t == "Unit" {
		return nil, true
	}
	if strings.HasPrefix(t, "Result<") && strings.HasSuffix(t, ">") {
		inner := strings.TrimSpace(t[len("Result<") : len(t)-1])
		comma := strings.LastIndexByte(inner, ',')
		if comma < 0 || strings.TrimSpace(inner[comma+1:]) != "Error" {
			return nil, false
		}
		gt, ok := ireExternParamGoType(strings.TrimSpace(inner[:comma]), retHint, typeBase, opaqueMap)
		if !ok {
			return nil, false
		}
		return []string{gt}, true
	}
	gt, ok := ireExternParamGoType(t, retHint, typeBase, opaqueMap)
	if !ok {
		return nil, false
	}
	return []string{gt}, true
}
