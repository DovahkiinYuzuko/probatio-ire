package puritycore

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"go/build"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
)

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

// ResolveEnv fills empty GoRoot/GoVersion/GOOS/GOARCH fields using an isolated `go env -json` invocation.
func ResolveEnv(opts Options) (Options, error) {
	needRoot := opts.GoRoot == "" && opts.SrcDir == ""
	needVer := opts.GoVersion == ""
	needOS := opts.GOOS == ""
	needArch := opts.GOARCH == ""
	if !needRoot && !needVer && !needOS && !needArch {
		return opts, nil
	}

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

	if needRoot {
		v := strings.TrimSpace(envVals.GOROOT)
		if err != nil || v == "" {
			return opts, fmt.Errorf("unable to resolve GOROOT (fail closed): %v", err)
		}
		opts.GoRoot = v
	}
	if needVer {
		if v := strings.TrimSpace(envVals.GOVERSION); err == nil && v != "" {
			opts.GoVersion = v
		} else {
			opts.GoVersion = runtime.Version()
		}
	}
	if needOS {
		if v := strings.TrimSpace(envVals.GOOS); err == nil && v != "" {
			opts.GOOS = v
		} else {
			opts.GOOS = runtime.GOOS
		}
	}
	if needArch {
		if v := strings.TrimSpace(envVals.GOARCH); err == nil && v != "" {
			opts.GOARCH = v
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
// .cpp, and .syso file in dir that matches bctx via bctx.MatchFile.
func HashPackageDirContext(dir string, bctx build.Context) (map[string]string, bool, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, false, err
	}
	out := make(map[string]string)
	hasSyso := false
	for _, e := range entries {
		if e.Type()&os.ModeSymlink != 0 {
			return nil, false, fmt.Errorf("symlink %q is not allowed in scanned package directory", e.Name())
		}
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
		matched, err := bctx.MatchFile(dir, name)
		if err != nil {
			return nil, false, err
		}
		if !matched {
			continue
		}
		if isSyso {
			hasSyso = true
		}
		raw, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			return nil, false, err
		}
		sum := sha256.Sum256(raw)
		out[name] = hex.EncodeToString(sum[:])
	}
	return out, hasSyso, nil
}
