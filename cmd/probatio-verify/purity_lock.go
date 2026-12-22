package main

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"go/build"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"

	"probatio-ire/puritycore"
	"probatio-ire/runtime/rt"
)

type purityLock struct {
	Version   int
	GoVersion string
	GOOS      string
	GOARCH    string
	Packages  map[string]*purityLockPkg
	DepFiles  map[string]map[string]string
}

type purityLockPkg struct {
	InitPure   bool
	InitReason string
	Files      map[string]string
	Symbols    map[string]purityLockSym
}

type purityLockSym struct {
	Status         string
	ReadOnlyParams []bool
	Reason         string
	Waived         bool
	Cert           *PurityCert `json:"cert,omitempty"`
}

func isValidLockImportPath(p string) bool {
	return p != "" && !strings.HasPrefix(p, "/") && !strings.Contains(p, "..") && !strings.Contains(p, `\`) && !strings.Contains(p, ":")
}

func parseOptPurityCert(obj *rt.JsonNode, ctx string) (*PurityCert, error) {
	n, ok := objField(obj, "cert")
	if !ok || n.Kind == rt.JSONNull {
		return nil, nil
	}
	cctx := ctx + ".cert"
	if n.Kind != rt.JSONObject {
		return nil, fmt.Errorf("%s: expected object", cctx)
	}
	allowedCert := map[string]bool{
		"version":          true,
		"status":           true,
		"direct_callees":   true,
		"read_only_params": true,
		"mutates_globals":  true,
		"escapes_globals":  true,
		"summary_sha256":   true,
	}
	if err := checkAllowedKeys(n, allowedCert, cctx); err != nil {
		return nil, err
	}
	ver, err := reqInt(n, "version", cctx)
	if err != nil {
		return nil, err
	}
	st, err := reqString(n, "status", cctx)
	if err != nil {
		return nil, err
	}
	var callees []string
	if dcNode, hasDC := objField(n, "direct_callees"); hasDC && dcNode.Kind != rt.JSONNull {
		callees, err = reqStringArray(n, "direct_callees", cctx)
		if err != nil {
			return nil, err
		}
	}
	ro, err := parseOptBoolArray(n, "read_only_params", cctx)
	if err != nil {
		return nil, err
	}
	mutG, err := optBool(n, "mutates_globals", cctx)
	if err != nil {
		return nil, err
	}
	escG, err := optBool(n, "escapes_globals", cctx)
	if err != nil {
		return nil, err
	}
	sumHex, err := reqString(n, "summary_sha256", cctx)
	if err != nil {
		return nil, err
	}
	return &PurityCert{
		Version:        int(ver),
		Status:         st,
		DirectCallees:  callees,
		ReadOnlyParams: ro,
		MutatesGlobals: mutG,
		EscapesGlobals: escG,
		SummarySHA256:  sumHex,
	}, nil
}

type verifyWaiverEntry struct {
	Symbol         string
	GoVersion      string
	GOOS           string
	GOARCH         string
	Status         string
	ReadOnlyParams []bool
	FileSHA256     map[string]string
	Justification  string
}

func lockStatusRank(st string) int {
	switch st {
	case "PURE_TOTAL":
		return 0
	case "PURE_PARTIAL":
		return 1
	case "PURE_ISOLATED_MUT":
		return 2
	case "CONDITIONAL":
		return 3
	case "INCONCLUSIVE":
		return 4
	case "IMPURE":
		return 5
	default:
		return 4
	}
}

func parseDigestMap(node *rt.JsonNode, ctx string) (map[string]string, error) {
	if node == nil || node.Kind != rt.JSONObject {
		return nil, fmt.Errorf("%s: expected object", ctx)
	}
	files := make(map[string]string, len(node.Fields))
	for _, ff := range node.Fields {
		if ff.Node.Kind != rt.JSONString || len(ff.Node.Str) != 64 {
			return nil, fmt.Errorf("%s[%q]: expected 64-char hex sha256", ctx, ff.Key)
		}
		if _, err := hex.DecodeString(ff.Node.Str); err != nil {
			return nil, fmt.Errorf("%s[%q]: invalid hex sha256", ctx, ff.Key)
		}
		files[ff.Key] = strings.ToLower(ff.Node.Str)
	}
	return files, nil
}

func parseOptBoolArray(obj *rt.JsonNode, key, ctx string) ([]bool, error) {
	n, ok := objField(obj, key)
	if !ok || n.Kind == rt.JSONNull {
		return nil, nil
	}
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s.%s: expected array", ctx, key)
	}
	out := make([]bool, len(n.Elems))
	for i, el := range n.Elems {
		if el.Kind != rt.JSONBool {
			return nil, fmt.Errorf("%s.%s[%d]: expected bool", ctx, key, i)
		}
		out[i] = el.Bool
	}
	return out, nil
}

func parseReqBoolArray(obj *rt.JsonNode, key, ctx string) ([]bool, error) {
	n, ok := objField(obj, key)
	if !ok {
		return nil, fmt.Errorf("%s: missing required field %q", ctx, key)
	}
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s.%s: expected boolean array", ctx, key)
	}
	out := make([]bool, len(n.Elems))
	for i, el := range n.Elems {
		if el.Kind != rt.JSONBool {
			return nil, fmt.Errorf("%s.%s[%d]: expected bool", ctx, key, i)
		}
		out[i] = el.Bool
	}
	return out, nil
}

func loadPurityLockStrict(path string) (*purityLock, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read purity lock: %w", err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("strict JSON parse failed: %w", err)
	}
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("purity lock root must be a JSON object")
	}
	allowedRoot := map[string]bool{
		"version":           true,
		"go_version":        true,
		"goos":              true,
		"goarch":            true,
		"packages":          true,
		"dep_files":         true,
		"blocker_impact":    true,
		"waiver_rejections": true,
	}
	if err := checkAllowedKeys(root, allowedRoot, "purity_lock"); err != nil {
		return nil, err
	}
	ver, err := reqInt(root, "version", "purity_lock")
	if err != nil {
		return nil, err
	}
	if ver != 1 {
		return nil, fmt.Errorf("unsupported purity lock version %d (expected 1)", ver)
	}
	goVer, err := reqString(root, "go_version", "purity_lock")
	if err != nil {
		return nil, err
	}
	goos, err := reqString(root, "goos", "purity_lock")
	if err != nil {
		return nil, err
	}
	goarch, err := reqString(root, "goarch", "purity_lock")
	if err != nil {
		return nil, err
	}
	if _, err := optStringArray(root, "waiver_rejections", "purity_lock"); err != nil {
		return nil, err
	}
	if biNode, hasBI := objField(root, "blocker_impact"); hasBI && biNode.Kind != rt.JSONArray && biNode.Kind != rt.JSONNull {
		return nil, fmt.Errorf("purity_lock.blocker_impact must be an array")
	}
	pkgsNode, ok := objField(root, "packages")
	if !ok || pkgsNode.Kind != rt.JSONObject {
		return nil, fmt.Errorf("purity_lock.packages must be an object")
	}
	lock := &purityLock{
		Version:   int(ver),
		GoVersion: goVer,
		GOOS:      goos,
		GOARCH:    goarch,
		Packages:  make(map[string]*purityLockPkg, len(pkgsNode.Fields)),
		DepFiles:  make(map[string]map[string]string),
	}
	if depNode, hasDep := objField(root, "dep_files"); hasDep && depNode.Kind != rt.JSONNull {
		if depNode.Kind != rt.JSONObject {
			return nil, fmt.Errorf("purity_lock.dep_files must be an object")
		}
		for _, df := range depNode.Fields {
			if !isValidLockImportPath(df.Key) {
				return nil, fmt.Errorf("purity_lock.dep_files[%q]: invalid import path", df.Key)
			}
			dm, err := parseDigestMap(df.Node, "purity_lock.dep_files["+df.Key+"]")
			if err != nil {
				return nil, err
			}
			lock.DepFiles[df.Key] = dm
		}
	}
	for _, pf := range pkgsNode.Fields {
		pctx := "purity_lock.packages[" + pf.Key + "]"
		if !isValidLockImportPath(pf.Key) {
			return nil, fmt.Errorf("%s: invalid import path", pctx)
		}
		if pf.Node.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s: expected object", pctx)
		}
		allowedPkg := map[string]bool{
			"init_pure":   true,
			"init_reason": true,
			"files":       true,
			"symbols":     true,
		}
		if err := checkAllowedKeys(pf.Node, allowedPkg, pctx); err != nil {
			return nil, err
		}
		initPure, err := reqBool(pf.Node, "init_pure", pctx)
		if err != nil {
			return nil, err
		}
		initReason, err := optString(pf.Node, "init_reason", pctx)
		if err != nil {
			return nil, err
		}
		filesNode, _ := objField(pf.Node, "files")
		files, err := parseDigestMap(filesNode, pctx+".files")
		if err != nil {
			return nil, err
		}
		symsNode, ok := objField(pf.Node, "symbols")
		if !ok || symsNode.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s.symbols: expected object", pctx)
		}
		syms := make(map[string]purityLockSym, len(symsNode.Fields))
		allowedSym := map[string]bool{
			"status":           true,
			"read_only_params": true,
			"reason":           true,
			"waived":           true,
			"cert":             true,
		}
		for _, sf := range symsNode.Fields {
			sctx := pctx + ".symbols[" + sf.Key + "]"
			if sf.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("%s: expected object", sctx)
			}
			if err := checkAllowedKeys(sf.Node, allowedSym, sctx); err != nil {
				return nil, err
			}
			st, err := reqString(sf.Node, "status", sctx)
			if err != nil {
				return nil, err
			}
			switch st {
			case "PURE_TOTAL", "PURE_PARTIAL", "PURE_ISOLATED_MUT", "CONDITIONAL", "INCONCLUSIVE", "IMPURE":
			default:
				return nil, fmt.Errorf("%s.status: invalid status %q", sctx, st)
			}
			reason, err := optString(sf.Node, "reason", sctx)
			if err != nil {
				return nil, err
			}
			waived, err := optBool(sf.Node, "waived", sctx)
			if err != nil {
				return nil, err
			}
			roParams, err := parseOptBoolArray(sf.Node, "read_only_params", sctx)
			if err != nil {
				return nil, err
			}
			cert, err := parseOptPurityCert(sf.Node, sctx)
			if err != nil {
				return nil, err
			}
			syms[sf.Key] = purityLockSym{
				Status:         st,
				ReadOnlyParams: roParams,
				Reason:         reason,
				Waived:         waived,
				Cert:           cert,
			}
		}
		lock.Packages[pf.Key] = &purityLockPkg{
			InitPure:   initPure,
			InitReason: initReason,
			Files:      files,
			Symbols:    syms,
		}
	}
	return lock, nil
}

func loadWaiversStrict(path string) (map[string][]verifyWaiverEntry, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read waivers: %w", err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("strict JSON parse failed: %w", err)
	}
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("waivers root must be a JSON object")
	}
	if err := checkAllowedKeys(root, map[string]bool{"version": true, "waivers": true}, "waivers"); err != nil {
		return nil, err
	}
	ver, err := reqInt(root, "version", "waivers")
	if err != nil {
		return nil, err
	}
	if ver != 1 {
		return nil, fmt.Errorf("unsupported waiver file version %d (expected 1)", ver)
	}
	arr, ok := objField(root, "waivers")
	if !ok || arr.Kind != rt.JSONArray {
		return nil, fmt.Errorf("waivers.waivers must be an array")
	}
	allowed := map[string]bool{
		"symbol":           true,
		"go_version":       true,
		"goos":             true,
		"goarch":           true,
		"status":           true,
		"read_only_params": true,
		"file_sha256":      true,
		"justification":    true,
	}
	out := make(map[string][]verifyWaiverEntry)
	for i, el := range arr.Elems {
		ctx := fmt.Sprintf("waivers[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s: expected object", ctx)
		}
		if err := checkAllowedKeys(el, allowed, ctx); err != nil {
			return nil, err
		}
		sym, err := reqString(el, "symbol", ctx)
		if err != nil {
			return nil, err
		}
		goVer, err := reqString(el, "go_version", ctx)
		if err != nil {
			return nil, err
		}
		goos, err := reqString(el, "goos", ctx)
		if err != nil {
			return nil, err
		}
		goarch, err := reqString(el, "goarch", ctx)
		if err != nil {
			return nil, err
		}
		st, err := reqString(el, "status", ctx)
		if err != nil {
			return nil, err
		}
		if st != "PURE_TOTAL" && st != "PURE_PARTIAL" {
			return nil, fmt.Errorf("%s.status: invalid waiver status %q (must be PURE_TOTAL or PURE_PARTIAL)", ctx, st)
		}
		just, err := reqString(el, "justification", ctx)
		if err != nil {
			return nil, err
		}
		fn, _ := objField(el, "file_sha256")
		digests, err := parseDigestMap(fn, ctx+".file_sha256")
		if err != nil {
			return nil, err
		}
		ro, err := parseReqBoolArray(el, "read_only_params", ctx)
		if err != nil {
			return nil, err
		}
		out[sym] = append(out[sym], verifyWaiverEntry{
			Symbol:         sym,
			GoVersion:      goVer,
			GOOS:           goos,
			GOARCH:         goarch,
			Status:         st,
			ReadOnlyParams: ro,
			FileSHA256:     digests,
			Justification:  just,
		})
	}
	return out, nil
}

var (
	goEnvBatchMu    sync.RWMutex
	goEnvBatchCache = make(map[string]map[string]string)
)

func goEnvBatchCacheKey() string {
	return strings.Join([]string{
		os.Getenv("GOROOT"),
		os.Getenv("GOOS"),
		os.Getenv("GOARCH"),
		os.Getenv("GOENV"),
		os.Getenv("PATH"),
	}, "\x00")
}

func currentGoEnvBatchInDir(dir string) map[string]string {
	ck := goEnvBatchCacheKey()
	goEnvBatchMu.RLock()
	cached, ok := goEnvBatchCache[ck]
	goEnvBatchMu.RUnlock()
	if ok {
		return cached
	}
	cmd := exec.Command("go", "env", "-json", "GOVERSION", "GOOS", "GOARCH", "GOROOT")
	if dir != "" {
		cmd.Dir = dir
	}
	cmd.Env = puritycore.WithIsolatedGoEnv(os.Environ())
	out, err := cmd.Output()
	if err != nil {
		return nil
	}
	var vals map[string]string
	if err := json.Unmarshal(out, &vals); err != nil {
		return nil
	}
	if strings.TrimSpace(vals["GOROOT"]) != "" {
		goEnvBatchMu.Lock()
		goEnvBatchCache[ck] = vals
		goEnvBatchMu.Unlock()
	}
	return vals
}

func currentGoEnv(key string) string {
	return currentGoEnvInDir("", key)
}

func currentGoEnvInDir(dir, key string) string {
	cmd := exec.Command("go", "env", key)
	if dir != "" {
		cmd.Dir = dir
	}
	cmd.Env = puritycore.WithIsolatedGoEnv(os.Environ())
	out, err := cmd.Output()
	if err != nil {
		return ""
	}
	return strings.TrimSpace(string(out))
}

func newStdlibBuildContext(goRoot, goos, goarch string) build.Context {
	return puritycore.NewBuildContext(goRoot, goos, goarch)
}

// hashStdlibDir computes SHA-256 hex digests for every matching non-test source file in dir
// via puritycore.HashPackageDir.
func hashStdlibDir(dir string) (map[string]string, bool, error) {
	return puritycore.HashPackageDir(dir)
}

// hashStdlibDirContext computes SHA-256 hex digests for every matching non-test source file in dir
// under bctx via puritycore.HashPackageDirContext.
func hashStdlibDirContext(dir string, bctx build.Context) (map[string]string, bool, error) {
	return puritycore.HashPackageDirContext(dir, bctx)
}

func compareDigestMaps(pkgPath string, gotFiles map[string]string, hasSyso bool, want map[string]string) error {
	if len(want) == 0 {
		return fmt.Errorf("package %q has empty files digest map", pkgPath)
	}
	if hasSyso {
		return fmt.Errorf("package %q contains forbidden precompiled .syso file", pkgPath)
	}
	if len(gotFiles) != len(want) {
		return fmt.Errorf("package %q file count mismatch (lock=%d, goroot=%d)", pkgPath, len(want), len(gotFiles))
	}
	for fname, wantHash := range want {
		gotHash, ok := gotFiles[fname]
		if !ok || gotHash != wantHash {
			return fmt.Errorf("package %q file %s SHA-256 mismatch against GOROOT", pkgPath, fname)
		}
	}
	return nil
}

func verifyDigestMapMatches(goRoot, goos, goarch, pkgPath string, want map[string]string) error {
	if len(want) == 0 {
		return fmt.Errorf("package %q has empty files digest map", pkgPath)
	}
	dir := filepath.Join(goRoot, "src", filepath.FromSlash(pkgPath))
	gotFiles, hasSyso, err := hashStdlibDirContext(dir, newStdlibBuildContext(goRoot, goos, goarch))
	if err != nil {
		return fmt.Errorf("cannot read GOROOT source for %q: %v", pkgPath, err)
	}
	return compareDigestMaps(pkgPath, gotFiles, hasSyso, want)
}

func stdlibPackageImports(goRoot, goos, goarch, pkgPath string) []string {
	dir := filepath.Join(goRoot, "src", filepath.FromSlash(pkgPath))
	bctx := newStdlibBuildContext(goRoot, goos, goarch)
	bp, err := bctx.ImportDir(dir, 0)
	var imps []string
	if err == nil {
		imps = append(imps, bp.Imports...)
	} else {
		entries, rerr := os.ReadDir(dir)
		if rerr != nil {
			return nil
		}
		fset := token.NewFileSet()
		for _, e := range entries {
			if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
				continue
			}
			matched, merr := bctx.MatchFile(dir, e.Name())
			if merr != nil || !matched {
				continue
			}
			af, perr := parser.ParseFile(fset, filepath.Join(dir, e.Name()), nil, parser.ImportsOnly)
			if perr != nil {
				continue
			}
			for _, imp := range af.Imports {
				if imp == nil || imp.Path == nil {
					continue
				}
				if p, uerr := strconv.Unquote(imp.Path.Value); uerr == nil && p != "" {
					imps = append(imps, p)
				}
			}
		}
	}
	if len(imps) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(imps))
	out := make([]string, 0, len(imps))
	for _, p := range imps {
		if p == "" || p == "unsafe" || p == "C" || seen[p] {
			continue
		}
		seen[p] = true
		out = append(out, p)
	}
	sort.Strings(out)
	return out
}

// verifyLockClosureForPkg verifies SHA-256 digests in v.purityLock for goPkg,
// its transitive AST import closure (restricted to packages present in the lockfile),
// and any extraDeps reported by Rechecker, reusing Rechecker's in-memory hashes first.
func (v *verifier) verifyLockClosureForPkg(goPkg string, extraDeps []string) bool {
	if v.purityLock == nil {
		return false
	}
	if v.verifiedLockPkgs == nil {
		v.verifiedLockPkgs = make(map[string]bool)
	}
	queue := make([]string, 0, 1+len(extraDeps))
	inQueue := make(map[string]bool, 1+len(extraDeps))
	enqueue := func(p string) {
		if p == "" || p == "unsafe" || p == "C" || inQueue[p] || v.verifiedLockPkgs[p] {
			return
		}
		inQueue[p] = true
		queue = append(queue, p)
	}
	enqueue(goPkg)
	for _, d := range extraDeps {
		enqueue(d)
	}
	allOK := true
	for len(queue) > 0 {
		pkgPath := queue[0]
		queue = queue[1:]
		if v.verifiedLockPkgs[pkgPath] {
			continue
		}
		var want map[string]string
		isDepOnly := false
		if pe, ok := v.purityLock.Packages[pkgPath]; ok && pe != nil {
			want = pe.Files
		} else if df, ok := v.purityLock.DepFiles[pkgPath]; ok {
			want = df
			isDepOnly = true
		} else {
			continue
		}
		var verr error
		if v.rechecker != nil {
			if gotFiles, hasSyso, ok := v.rechecker.packageFiles(pkgPath); ok {
				verr = compareDigestMaps(pkgPath, gotFiles, hasSyso, want)
			} else {
				verr = verifyDigestMapMatches(v.goRoot, v.goos, v.goarch, pkgPath, want)
			}
		} else {
			verr = verifyDigestMapMatches(v.goRoot, v.goos, v.goarch, pkgPath, want)
		}
		if verr != nil {
			if isDepOnly {
				v.addFail("PURITY_LOCK_MISMATCH", v.purityLockPath, "transitive dependency %v", verr)
			} else {
				v.addFail("PURITY_LOCK_MISMATCH", v.purityLockPath, "%v", verr)
			}
			allOK = false
		}
		v.verifiedLockPkgs[pkgPath] = true

		var imps []string
		if v.rechecker != nil {
			if loadedImps, ok := v.rechecker.packageASTImports(pkgPath); ok {
				imps = loadedImps
			} else {
				imps = stdlibPackageImports(v.goRoot, v.goos, v.goarch, pkgPath)
			}
		} else {
			imps = stdlibPackageImports(v.goRoot, v.goos, v.goarch, pkgPath)
		}
		for _, imp := range imps {
			if _, ok := v.purityLock.Packages[imp]; ok {
				enqueue(imp)
			} else if _, ok := v.purityLock.DepFiles[imp]; ok {
				enqueue(imp)
			}
		}
	}
	return allOK
}

func (v *verifier) loadAndVerifyPurityLock(lockPath, waiversPath string) {
	lock, err := loadPurityLockStrict(lockPath)
	if err != nil {
		v.addFail("PURITY_LOCK_INVALID", lockPath, "%v", err)
		return
	}
	if waiversPath != "" {
		wmap, err := loadWaiversStrict(waiversPath)
		if err != nil {
			v.addFail("WAIVERS_INVALID", waiversPath, "%v", err)
			return
		}
		v.purityWaivers = wmap
	}
	envVals := currentGoEnvBatchInDir(v.modDir)
	curVer := strings.TrimSpace(envVals["GOVERSION"])
	if curVer == "" {
		curVer = runtime.Version()
	}
	curOS := strings.TrimSpace(envVals["GOOS"])
	if curOS == "" {
		curOS = runtime.GOOS
	}
	curArch := strings.TrimSpace(envVals["GOARCH"])
	if curArch == "" {
		curArch = runtime.GOARCH
	}
	if lock.GoVersion != curVer {
		v.addFail("PURITY_LOCK_MISMATCH", lockPath, "lockfile go_version %q does not match active toolchain %q", lock.GoVersion, curVer)
		return
	}
	if lock.GOOS != curOS || lock.GOARCH != curArch {
		v.addFail("PURITY_LOCK_MISMATCH", lockPath, "lockfile platform %s/%s does not match active platform %s/%s", lock.GOOS, lock.GOARCH, curOS, curArch)
		return
	}
	goRoot := strings.TrimSpace(envVals["GOROOT"])
	if goRoot == "" {
		v.addFail("PURITY_LOCK_MISMATCH", lockPath, "unable to resolve GOROOT to verify purity lockfile digests")
		return
	}
	v.purityLock = lock
	v.purityLockPath = lockPath
	v.goRoot = goRoot
	v.goVersion = curVer
	v.goos = curOS
	v.goarch = curArch
	v.verifiedLockPkgs = make(map[string]bool)
}
