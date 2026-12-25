package driver

import (
	"bytes"
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"probatio-ire/internal/diag"
	runtimeembed "probatio-ire/runtime"
)

const (
	binCacheFormatVersion = "probatio-ire-bincache-v1"
	generatedGoModContent = "module probatio-ire-app\n\ngo 1.27\n"
	binCacheMaxBytes      = int64(512) << 20 // 512 MiB
	binCacheMaxAge        = 30 * 24 * time.Hour
	binCacheGCInterval    = time.Hour
	binCacheTmpStaleAge   = time.Hour
	binCacheTouchInterval = time.Hour
)

var (
	embeddedRTHashOnce sync.Once
	embeddedRTHash     [32]byte
	embeddedRTHashErr  error
)

func getEmbeddedRTHash() ([32]byte, error) {
	embeddedRTHashOnce.Do(func() {
		h := sha256.New()
		embeddedRTHashErr = fs.WalkDir(runtimeembed.FS, "rt", func(p string, d fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if d.IsDir() {
				return nil
			}
			raw, rerr := runtimeembed.FS.ReadFile(p)
			if rerr != nil {
				return rerr
			}
			writeHashField(h, p)
			writeHashBytes(h, raw)
			return nil
		})
		if embeddedRTHashErr == nil {
			copy(embeddedRTHash[:], h.Sum(nil))
		}
	})
	return embeddedRTHash, embeddedRTHashErr
}

func writeHashField(h io.Writer, s string) {
	var lenBuf [8]byte
	binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(s)))
	_, _ = h.Write(lenBuf[:])
	_, _ = io.WriteString(h, s)
}

func writeHashBytes(h io.Writer, b []byte) {
	var lenBuf [8]byte
	binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(b)))
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write(b)
}

var goBuildEnvKeys = []string{
	"GOOS", "GOARCH", "GOAMD64", "GO386", "GOARM", "GOARM64",
	"GOMIPS", "GOMIPS64", "GOPPC64", "GORISCV64", "GOWASM",
	"CGO_ENABLED", "GOEXPERIMENT", "GOFIPS140", "GOFLAGS",
	"GOROOT", "GO111MODULE", "GOENV",
	"CC", "CXX", "AR", "CGO_CFLAGS", "CGO_CPPFLAGS", "CGO_CXXFLAGS",
	"CGO_FFLAGS", "CGO_LDFLAGS", "PKG_CONFIG",
}

func writeGoEnvFingerprint(h io.Writer) {
	writeHashField(h, "host")
	writeHashField(h, runtime.GOOS)
	writeHashField(h, runtime.GOARCH)
	writeHashField(h, runtime.Version())

	goExe, err := exec.LookPath("go")
	if err == nil {
		if realGo, eerr := filepath.EvalSymlinks(goExe); eerr == nil {
			goExe = realGo
		}
		writeHashField(h, "goexe")
		writeHashField(h, filepath.Clean(goExe))
		if fi, serr := os.Stat(goExe); serr == nil {
			writeHashField(h, fmt.Sprintf("%d:%d", fi.Size(), fi.ModTime().UnixNano()))
		}
	}

	goroot := strings.TrimSpace(os.Getenv("GOROOT"))
	if goroot == "" && goExe != "" {
		goroot = filepath.Dir(filepath.Dir(goExe))
	}
	if goroot != "" {
		if raw, rerr := os.ReadFile(filepath.Join(goroot, "VERSION")); rerr == nil {
			writeHashField(h, "goroot_version")
			writeHashBytes(h, raw)
		}
		if raw, rerr := os.ReadFile(filepath.Join(goroot, "go.env")); rerr == nil {
			writeHashField(h, "goroot_goenv")
			writeHashBytes(h, raw)
		}
	}

	userGoEnv := strings.TrimSpace(os.Getenv("GOENV"))
	if userGoEnv == "" {
		if cfgDir, cerr := os.UserConfigDir(); cerr == nil && cfgDir != "" {
			userGoEnv = filepath.Join(cfgDir, "go", "env")
		}
	}
	if userGoEnv != "" && userGoEnv != "off" {
		if raw, rerr := os.ReadFile(userGoEnv); rerr == nil {
			writeHashField(h, "user_goenv")
			writeHashBytes(h, raw)
		}
	}

	writeHashField(h, "env")
	for _, k := range goBuildEnvKeys {
		v, ok := os.LookupEnv(k)
		if ok {
			writeHashField(h, k+"=1:"+v)
		} else {
			writeHashField(h, k+"=0")
		}
	}
}

func effectiveTargetGOOS() string {
	if v := strings.TrimSpace(os.Getenv("GOOS")); v != "" {
		return v
	}
	return runtime.GOOS
}

func computeBinaryCacheKey(files map[string][]byte) (string, string, error) {
	rtHash, err := getEmbeddedRTHash()
	if err != nil {
		return "", "", err
	}
	h := sha256.New()
	writeHashField(h, binCacheFormatVersion)
	writeHashField(h, generatedGoModContent)
	writeHashField(h, "rt_sha256")
	writeHashBytes(h, rtHash[:])

	paths := make([]string, 0, len(files))
	for p := range files {
		paths = append(paths, p)
	}
	sort.Strings(paths)
	for _, p := range paths {
		writeHashField(h, filepath.ToSlash(p))
		writeHashBytes(h, files[p])
	}
	writeGoEnvFingerprint(h)

	ext := ""
	if effectiveTargetGOOS() == "windows" {
		ext = ".exe"
	}
	return hex.EncodeToString(h.Sum(nil)), ext, nil
}

func resolveBinaryCacheDir() (string, bool) {
	noCache := strings.TrimSpace(os.Getenv("PROBATIO_IRE_NO_CACHE"))
	if noCache == "1" || strings.EqualFold(noCache, "true") || strings.EqualFold(noCache, "yes") {
		return "", false
	}
	if custom := strings.TrimSpace(os.Getenv("PROBATIO_IRE_CACHE_DIR")); custom != "" {
		if strings.EqualFold(custom, "off") || strings.EqualFold(custom, "none") {
			return "", false
		}
		return custom, true
	}
	base, err := os.UserCacheDir()
	if err != nil || strings.TrimSpace(base) == "" {
		return "", false
	}
	return filepath.Join(base, "probatio-ire", "bin-cache", "v1"), true
}

// buildIsolatedGoEnv isolates GOWORK and GOTOOLCHAIN while preserving user GOFLAGS/CGO_ENABLED
// (which are hashed into the content-addressed cache key).
func buildIsolatedGoEnv() []string {
	base := os.Environ()
	out := make([]string, 0, len(base)+2)
	for _, kv := range base {
		k, _, ok := strings.Cut(kv, "=")
		if ok && (k == "GOWORK" || k == "GOTOOLCHAIN") {
			continue
		}
		out = append(out, kv)
	}
	out = append(out, "GOWORK=off", "GOTOOLCHAIN=local")
	return out
}

func isRegularNonEmptyFile(p string) (os.FileInfo, bool) {
	fi, err := os.Lstat(p)
	if err != nil || !fi.Mode().IsRegular() || fi.Size() <= 0 {
		return nil, false
	}
	return fi, true
}

func randomCacheHex(nBytes int) string {
	b := make([]byte, nBytes)
	if _, err := rand.Read(b); err != nil {
		return fmt.Sprintf("%d", time.Now().UnixNano())
	}
	return hex.EncodeToString(b)
}

func writeModuleFilesOnly(dir string, files map[string][]byte) error {
	for rel, content := range files {
		dst := filepath.Join(dir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(dst), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(dst, content, 0o644); err != nil {
			return err
		}
	}
	return nil
}

// ensureSharedRTStageDir materializes the embedded rt package once per content
// hash so internal `go build` runs can reference it via a temporary `replace`
// directive instead of re-copying and recompiling rt in every temp directory.
func ensureSharedRTStageDir() (string, bool) {
	cacheDir, enabled := resolveBinaryCacheDir()
	if !enabled {
		return "", false
	}
	rtHash, err := getEmbeddedRTHash()
	if err != nil {
		return "", false
	}
	hashHex := hex.EncodeToString(rtHash[:])
	stageRoot := filepath.Join(filepath.Dir(cacheDir), "rt-stage", "v1")
	finalDir := filepath.Join(stageRoot, hashHex[:24])
	marker := filepath.Join(finalDir, "go.mod")
	if _, ok := isRegularNonEmptyFile(marker); ok {
		return finalDir, true
	}
	if err := os.MkdirAll(stageRoot, 0o700); err != nil {
		return "", false
	}
	tmpDir := filepath.Join(stageRoot, fmt.Sprintf(".tmp-%s-%d-%s", hashHex[:12], os.Getpid(), randomCacheHex(6)))
	if err := os.MkdirAll(tmpDir, 0o700); err != nil {
		return "", false
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte("module probatio-ire-app/rt\n\ngo 1.27\n"), 0o644); err != nil {
		_ = os.RemoveAll(tmpDir)
		return "", false
	}
	walkErr := fs.WalkDir(runtimeembed.FS, "rt", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		rel := strings.TrimPrefix(filepath.ToSlash(p), "rt/")
		if rel == "" || rel == p && !strings.Contains(p, "/") {
			rel = filepath.Base(p)
		}
		data, rerr := runtimeembed.FS.ReadFile(p)
		if rerr != nil {
			return rerr
		}
		dst := filepath.Join(tmpDir, filepath.FromSlash(rel))
		if mkErr := os.MkdirAll(filepath.Dir(dst), 0o755); mkErr != nil {
			return mkErr
		}
		return os.WriteFile(dst, data, 0o644)
	})
	if walkErr != nil {
		_ = os.RemoveAll(tmpDir)
		return "", false
	}
	for attempt := 0; attempt < 5; attempt++ {
		if rerr := os.Rename(tmpDir, finalDir); rerr == nil {
			return finalDir, true
		}
		if _, ok := isRegularNonEmptyFile(marker); ok {
			_ = os.RemoveAll(tmpDir)
			return finalDir, true
		}
		time.Sleep(time.Duration(attempt+1) * 15 * time.Millisecond)
	}
	_ = os.RemoveAll(tmpDir)
	if _, ok := isRegularNonEmptyFile(marker); ok {
		return finalDir, true
	}
	return "", false
}

func hasCustomRTFiles(files map[string][]byte) bool {
	for rel := range files {
		s := filepath.ToSlash(rel)
		if s == "go.mod" || s == "rt" || strings.HasPrefix(s, "rt/") {
			return true
		}
	}
	return false
}

func compileGeneratedModuleTo(files map[string][]byte, outBin string) []diag.Diagnostic {
	tmpDir, err := os.MkdirTemp("", "probatio-ire-build-*")
	if err != nil {
		return []diag.Diagnostic{{
			Code:            "PIRE902",
			Rule:            "build_env",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to create temp build directory: " + err.Error(),
			DoNotWorkaround: true,
		}}
	}
	defer os.RemoveAll(tmpDir)

	var stageErr error
	if !hasCustomRTFiles(files) {
		if rtStageDir, ok := ensureSharedRTStageDir(); ok {
			goMod := generatedGoModContent +
				"\nreplace probatio-ire-app/rt => " + strconv.Quote(filepath.ToSlash(rtStageDir)) + "\n" +
				"\nrequire probatio-ire-app/rt v0.0.0\n"
			if stageErr = os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o644); stageErr == nil {
				stageErr = writeModuleFilesOnly(tmpDir, files)
			}
		} else {
			stageErr = writeBuildModule(tmpDir, files)
		}
	} else {
		stageErr = writeBuildModule(tmpDir, files)
	}
	if stageErr != nil {
		return []diag.Diagnostic{{
			Code:            "PIRE902",
			Rule:            "build_env",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to stage generated Go module: " + stageErr.Error(),
			DoNotWorkaround: true,
		}}
	}

	cmd := exec.Command("go", "build", "-o", outBin, ".")
	cmd.Dir = tmpDir
	cmd.Env = buildIsolatedGoEnv()
	var combined bytes.Buffer
	cmd.Stdout = &combined
	cmd.Stderr = &combined
	if err := cmd.Run(); err != nil {
		outStr := strings.TrimSpace(combined.String())
		msg := "generated Go code failed to compile"
		if outStr != "" {
			msg += ":\n" + outStr
		}
		return []diag.Diagnostic{{
			Code:            "PIRE900",
			Rule:            "go_codegen",
			Category:        diag.CatInternalCompilerError,
			Message:         msg,
			Hint:            "Probatio Ire type-checking succeeded but the Go backend rejected emitted code. This is a compiler or extern signature mismatch bug—do not apply workarounds to valid .ire logic.",
			DoNotWorkaround: true,
		}}
	}
	return nil
}

// ensureCachedBinary returns a ready-to-execute path for files using the content-addressed
// binary cache when enabled, falling back cleanly to a temporary binary if caching is disabled
// or the cache directory is unavailable.
func ensureCachedBinary(files map[string][]byte) (binPath string, cleanup func(), diags []diag.Diagnostic) {
	noop := func() {}
	cacheDir, enabled := resolveBinaryCacheDir()
	if enabled {
		if key, ext, err := computeBinaryCacheKey(files); err == nil {
			if mkErr := os.MkdirAll(cacheDir, 0o700); mkErr == nil {
				finalPath := filepath.Join(cacheDir, key+ext)
				if fi, ok := isRegularNonEmptyFile(finalPath); ok {
					if time.Since(fi.ModTime()) > binCacheTouchInterval {
						now := time.Now()
						_ = os.Chtimes(finalPath, now, now)
					}
					return finalPath, noop, nil
				}
				tmpBin := filepath.Join(cacheDir, fmt.Sprintf(".tmp-%s-%d-%s%s", key[:16], os.Getpid(), randomCacheHex(6), ext))
				if ds := compileGeneratedModuleTo(files, tmpBin); len(ds) > 0 {
					_ = os.Remove(tmpBin)
					return "", noop, ds
				}
				// Publish atomically; tolerate concurrent winner or brief Windows AV locks.
				published := false
				for attempt := 0; attempt < 5; attempt++ {
					if rerr := os.Rename(tmpBin, finalPath); rerr == nil {
						published = true
						break
					}
					if _, ok := isRegularNonEmptyFile(finalPath); ok {
						_ = os.Remove(tmpBin)
						published = true
						break
					}
					time.Sleep(time.Duration(attempt+1) * 35 * time.Millisecond)
				}
				maybeRunBinaryCacheGC(cacheDir)
				if published {
					return finalPath, noop, nil
				}
				// Fallback: execute staged temp binary directly and delete after use.
				return tmpBin, func() { _ = os.Remove(tmpBin) }, nil
			}
		}
	}

	// Cache disabled or unavailable: compile into a fresh temporary directory.
	tmpRunDir, err := os.MkdirTemp("", "probatio-ire-run-*")
	if err != nil {
		return "", noop, []diag.Diagnostic{{
			Code:            "PIRE902",
			Rule:            "build_env",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to create temp run directory: " + err.Error(),
			DoNotWorkaround: true,
		}}
	}
	binName := "probatio-ire-app"
	if effectiveTargetGOOS() == "windows" {
		binName += ".exe"
	}
	outPath := filepath.Join(tmpRunDir, binName)
	if ds := compileGeneratedModuleTo(files, outPath); len(ds) > 0 {
		_ = os.RemoveAll(tmpRunDir)
		return "", noop, ds
	}
	return outPath, func() { _ = os.RemoveAll(tmpRunDir) }, nil
}

func maybeRunBinaryCacheGC(cacheDir string) {
	stampPath := filepath.Join(cacheDir, ".gc-stamp")
	if fi, err := os.Stat(stampPath); err == nil && time.Since(fi.ModTime()) < binCacheGCInterval {
		return
	}
	_ = os.WriteFile(stampPath, []byte(time.Now().UTC().Format(time.RFC3339)+"\n"), 0o600)

	entries, err := os.ReadDir(cacheDir)
	if err != nil {
		return
	}
	now := time.Now()
	type cacheItem struct {
		path    string
		size    int64
		modTime time.Time
	}
	var items []cacheItem
	var totalBytes int64
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || name == ".gc-stamp" {
			continue
		}
		p := filepath.Join(cacheDir, name)
		fi, ierr := e.Info()
		if ierr != nil {
			continue
		}
		if strings.HasPrefix(name, ".tmp-") {
			if now.Sub(fi.ModTime()) > binCacheTmpStaleAge {
				_ = os.Remove(p)
			}
			continue
		}
		if now.Sub(fi.ModTime()) > binCacheMaxAge {
			_ = os.Remove(p)
			continue
		}
		items = append(items, cacheItem{path: p, size: fi.Size(), modTime: fi.ModTime()})
		totalBytes += fi.Size()
	}
	if totalBytes <= binCacheMaxBytes {
		return
	}
	sort.Slice(items, func(i, j int) bool {
		return items[i].modTime.Before(items[j].modTime)
	})
	for _, it := range items {
		if totalBytes <= binCacheMaxBytes {
			break
		}
		if err := os.Remove(it.path); err == nil {
			totalBytes -= it.size
		}
	}
}

func copyBinaryAtomic(srcPath, dstPath string) error {
	if runtime.GOOS != "windows" {
		if cpExe, err := exec.LookPath("cp"); err == nil {
			return copyBinaryViaSubprocess(cpExe, srcPath, dstPath)
		}
	}
	return copyBinaryInProcess(srcPath, dstPath)
}

// copyBinaryViaSubprocess copies srcPath to a fresh temporary path in dstPath's directory
// inside a child process and atomically renames it into place. Because the parent Go process
// never opens a writable file descriptor for the output inode, concurrent fork()/exec() calls
// in other goroutines cannot leak a write descriptor and trigger ETXTBSY on Linux.
func copyBinaryViaSubprocess(cpExe, srcPath, dstPath string) error {
	dstDir := filepath.Dir(dstPath)
	tmpPath := filepath.Join(dstDir, fmt.Sprintf(".probatio-bin-%d-%s", os.Getpid(), randomCacheHex(6)))
	cleanupTmp := true
	defer func() {
		if cleanupTmp {
			_ = os.Remove(tmpPath)
		}
	}()

	cmd := exec.Command(cpExe, "--", srcPath, tmpPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		msg := strings.TrimSpace(string(out))
		if msg != "" {
			return fmt.Errorf("cp failed: %w: %s", err, msg)
		}
		return fmt.Errorf("cp failed: %w", err)
	}
	if err := os.Chmod(tmpPath, 0o755); err != nil && runtime.GOOS != "windows" {
		return err
	}
	if err := os.Rename(tmpPath, dstPath); err != nil {
		if runtime.GOOS == "windows" {
			_ = os.Remove(dstPath)
			if rerr := os.Rename(tmpPath, dstPath); rerr != nil {
				return rerr
			}
		} else {
			return err
		}
	}
	cleanupTmp = false
	return nil
}

func copyBinaryInProcess(srcPath, dstPath string) error {
	src, err := os.Open(srcPath)
	if err != nil {
		return err
	}
	defer src.Close()

	dstDir := filepath.Dir(dstPath)
	tmpFile, err := os.CreateTemp(dstDir, ".probatio-bin-*")
	if err != nil {
		return err
	}
	tmpPath := tmpFile.Name()
	cleanupTmp := true
	defer func() {
		if cleanupTmp {
			_ = os.Remove(tmpPath)
		}
	}()

	if _, err := io.Copy(tmpFile, src); err != nil {
		_ = tmpFile.Close()
		return err
	}
	if err := tmpFile.Close(); err != nil {
		return err
	}
	if err := os.Chmod(tmpPath, 0o755); err != nil && runtime.GOOS != "windows" {
		return err
	}
	if err := os.Rename(tmpPath, dstPath); err != nil {
		if runtime.GOOS == "windows" {
			_ = os.Remove(dstPath)
			if rerr := os.Rename(tmpPath, dstPath); rerr != nil {
				return rerr
			}
		} else {
			return err
		}
	}
	cleanupTmp = false
	return nil
}
