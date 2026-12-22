package puritycore

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"go/build"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
)

type cachedGoEnv struct {
	goRoot    string
	goVersion string
	goos      string
	goarch    string
	err       error
}

var (
	resolveEnvCacheMu sync.RWMutex
	resolveEnvCache   = make(map[string]cachedGoEnv)
)

func resolveEnvCacheKey() string {
	return strings.Join([]string{
		os.Getenv("GOROOT"),
		os.Getenv("GOOS"),
		os.Getenv("GOARCH"),
		os.Getenv("GOENV"),
		os.Getenv("PATH"),
	}, "\x00")
}

// WithIsolatedGoEnv returns a copy of base with ambient GOWORK, GOTOOLCHAIN, and GOFLAGS
// stripped, GOWORK=off and GOTOOLCHAIN=local forced, and any extra KEY=VAL entries applied
// (overriding earlier occurrences of the same key).
func WithIsolatedGoEnv(base []string, extra ...string) []string {
	overrides := make(map[string]bool, len(extra)+3)
	overrides["GOWORK"] = true
	overrides["GOTOOLCHAIN"] = true
	overrides["GOFLAGS"] = true
	extraKeys := make(map[string]bool, len(extra))
	for _, kv := range extra {
		if k, _, ok := strings.Cut(kv, "="); ok && k != "" {
			overrides[k] = true
			extraKeys[k] = true
		}
	}
	out := make([]string, 0, len(base)+len(extra)+2)
	for _, kv := range base {
		k, _, ok := strings.Cut(kv, "=")
		if ok && overrides[k] {
			continue
		}
		out = append(out, kv)
	}
	if !extraKeys["GOWORK"] {
		out = append(out, "GOWORK=off")
	}
	if !extraKeys["GOTOOLCHAIN"] {
		out = append(out, "GOTOOLCHAIN=local")
	}
	out = append(out, extra...)
	return out
}

// NewBuildContext constructs a deterministic gc build.Context with CgoEnabled disabled
// and ambient BuildTags cleared.
func NewBuildContext(goRoot, goos, goarch string) build.Context {
	bctx := build.Default
	if goRoot != "" {
		bctx.GOROOT = goRoot
	}
	bctx.GOPATH = ""
	bctx.GOOS = goos
	bctx.GOARCH = goarch
	bctx.CgoEnabled = false
	bctx.Compiler = "gc"
	bctx.BuildTags = nil
	bctx.ReleaseTags = append([]string(nil), build.Default.ReleaseTags...)
	return bctx
}

// ResolveEnv fills empty GoRoot/GoVersion/GOOS/GOARCH fields using an isolated `go env -json` invocation
// (cached in-process per Go toolchain environment key).
func ResolveEnv(opts Options) (Options, error) {
	needRoot := opts.GoRoot == "" && opts.SrcDir == ""
	needVer := opts.GoVersion == ""
	needOS := opts.GOOS == ""
	needArch := opts.GOARCH == ""
	if !needRoot && !needVer && !needOS && !needArch {
		return opts, nil
	}

	ck := resolveEnvCacheKey()
	resolveEnvCacheMu.RLock()
	cached, ok := resolveEnvCache[ck]
	resolveEnvCacheMu.RUnlock()

	if !ok {
		var envVals struct {
			GOROOT    string `json:"GOROOT"`
			GOVERSION string `json:"GOVERSION"`
			GOOS      string `json:"GOOS"`
			GOARCH    string `json:"GOARCH"`
		}
		cmd := exec.Command("go", "env", "-json", "GOROOT", "GOVERSION", "GOOS", "GOARCH")
		cmd.Env = WithIsolatedGoEnv(os.Environ())
		out, err := cmd.Output()
		if err == nil {
			if jerr := json.Unmarshal(out, &envVals); jerr != nil {
				err = jerr
			}
		}
		cached = cachedGoEnv{
			goRoot:    strings.TrimSpace(envVals.GOROOT),
			goVersion: strings.TrimSpace(envVals.GOVERSION),
			goos:      strings.TrimSpace(envVals.GOOS),
			goarch:    strings.TrimSpace(envVals.GOARCH),
			err:       err,
		}
		if err == nil && cached.goRoot != "" {
			resolveEnvCacheMu.Lock()
			resolveEnvCache[ck] = cached
			resolveEnvCacheMu.Unlock()
		}
	}

	if needRoot {
		if cached.err != nil || cached.goRoot == "" {
			return opts, fmt.Errorf("unable to resolve GOROOT (fail closed): %v", cached.err)
		}
		opts.GoRoot = cached.goRoot
	}
	if needVer {
		if cached.err == nil && cached.goVersion != "" {
			opts.GoVersion = cached.goVersion
		} else {
			opts.GoVersion = runtime.Version()
		}
	}
	if needOS {
		if cached.err == nil && cached.goos != "" {
			opts.GOOS = cached.goos
		} else {
			opts.GOOS = runtime.GOOS
		}
	}
	if needArch {
		if cached.err == nil && cached.goarch != "" {
			opts.GOARCH = cached.goarch
		} else {
			opts.GOARCH = runtime.GOARCH
		}
	}
	return opts, nil
}

// HashPackageDir computes SHA-256 hex digests for every non-test .go, .s, .S, .h, .c, .cc, .cpp,
// and .syso file in dir matching the deterministic gc build context with CgoEnabled disabled.
func HashPackageDir(dir string) (map[string]string, bool, error) {
	return HashPackageDirContext(dir, NewBuildContext(build.Default.GOROOT, build.Default.GOOS, build.Default.GOARCH))
}

// HashPackageDirContext computes SHA-256 hex digests for every non-test .go, .s, .S, .h, .c, .cc,
// .cpp, and .syso file in dir that matches bctx via bctx.MatchFile, reading each matched file at most once.
func HashPackageDirContext(dir string, bctx build.Context) (map[string]string, bool, error) {
	files, _, hasSyso, _, err := scanAndHashPackageDir(dir, bctx, false)
	return files, hasSyso, err
}

func scanAndHashPackageDir(dir string, bctx build.Context, retainGoBytes bool) (map[string]string, map[string][]byte, bool, build.Context, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, nil, false, bctx, err
	}
	for _, e := range entries {
		if e.Type()&os.ModeSymlink != 0 {
			return nil, nil, false, bctx, fmt.Errorf("symlink %q is not allowed in scanned package directory", e.Name())
		}
	}

	cleanDir := filepath.Clean(dir)
	rawCache := make(map[string][]byte, len(entries))
	origOpen := bctx.OpenFile
	readOnce := func(path string) ([]byte, error) {
		cleanPath := filepath.Clean(path)
		if data, ok := rawCache[cleanPath]; ok {
			return data, nil
		}
		var data []byte
		var rerr error
		if origOpen != nil {
			rc, oerr := origOpen(path)
			if oerr != nil {
				return nil, oerr
			}
			data, rerr = io.ReadAll(rc)
			_ = rc.Close()
		} else {
			data, rerr = os.ReadFile(path)
		}
		if rerr != nil {
			return nil, rerr
		}
		rawCache[cleanPath] = data
		return data, nil
	}

	cbctx := bctx
	cbctx.OpenFile = func(path string) (io.ReadCloser, error) {
		data, rerr := readOnce(path)
		if rerr != nil {
			return nil, rerr
		}
		return io.NopCloser(bytes.NewReader(data)), nil
	}
	if retainGoBytes {
		nonTestInfos := make([]fs.FileInfo, 0, len(entries))
		for _, e := range entries {
			if !e.IsDir() && strings.HasSuffix(e.Name(), "_test.go") {
				continue
			}
			fi, ierr := e.Info()
			if ierr != nil {
				return nil, nil, false, bctx, ierr
			}
			nonTestInfos = append(nonTestInfos, fi)
		}
		origReadDir := bctx.ReadDir
		cbctx.ReadDir = func(d string) ([]fs.FileInfo, error) {
			if filepath.Clean(d) == cleanDir {
				return nonTestInfos, nil
			}
			if origReadDir != nil {
				return origReadDir(d)
			}
			des, rerr := os.ReadDir(d)
			if rerr != nil {
				return nil, rerr
			}
			infos := make([]fs.FileInfo, 0, len(des))
			for _, de := range des {
				fi, ierr := de.Info()
				if ierr != nil {
					return nil, ierr
				}
				infos = append(infos, fi)
			}
			return infos, nil
		}
	}

	out := make(map[string]string, len(entries))
	var rawGo map[string][]byte
	if retainGoBytes {
		rawGo = make(map[string][]byte, len(entries))
	}
	hasSyso := false
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		name := e.Name()
		isGo := strings.HasSuffix(name, ".go") && !strings.HasSuffix(name, "_test.go")
		isNativeSrc := strings.HasSuffix(name, ".s") ||
			strings.HasSuffix(name, ".S") ||
			strings.HasSuffix(name, ".h") ||
			strings.HasSuffix(name, ".c") ||
			strings.HasSuffix(name, ".cc") ||
			strings.HasSuffix(name, ".cpp")
		isSyso := strings.HasSuffix(name, ".syso")
		if !isGo && !isNativeSrc && !isSyso {
			continue
		}
		fp := filepath.Join(dir, name)
		cleanFP := filepath.Clean(fp)
		matched, merr := cbctx.MatchFile(dir, name)
		if merr != nil {
			return nil, nil, false, bctx, merr
		}
		if !matched {
			delete(rawCache, cleanFP)
			continue
		}
		if isSyso {
			hasSyso = true
		}
		raw, rerr := readOnce(fp)
		if rerr != nil {
			return nil, nil, false, bctx, rerr
		}
		sum := sha256.Sum256(raw)
		out[name] = hex.EncodeToString(sum[:])
		if retainGoBytes && isGo {
			rawGo[name] = raw
		} else {
			delete(rawCache, cleanFP)
		}
	}
	return out, rawGo, hasSyso, cbctx, nil
}
