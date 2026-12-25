package testutil

import (
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"
)

const testToolBinCacheVersion = "probatio-ire-test-tool-v1"

type cachedToolEntry struct {
	once sync.Once
	path string
	err  error
}

var (
	toolBinMu    sync.Mutex
	toolBinCache = make(map[string]*cachedToolEntry)
)

// RepoRoot walks upward from the current working directory until go.mod is found.
func RepoRoot(t testing.TB) string {
	t.Helper()
	dir, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	for {
		if st, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil && !st.IsDir() {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			t.Fatalf("could not locate repository root (go.mod) from %s", dir)
		}
		dir = parent
	}
}

func toolCacheDir() (string, bool) {
	noCache := strings.TrimSpace(os.Getenv("PROBATIO_IRE_NO_CACHE"))
	if noCache == "1" || strings.EqualFold(noCache, "true") || strings.EqualFold(noCache, "yes") {
		return "", false
	}
	if custom := strings.TrimSpace(os.Getenv("PROBATIO_TEST_BIN_CACHE_DIR")); custom != "" {
		return custom, true
	}
	base, err := os.UserCacheDir()
	if err != nil || strings.TrimSpace(base) == "" {
		return "", false
	}
	return filepath.Join(base, "probatio-ire", "test-tool-cache", "v1"), true
}

func writeHashString(h interface{ Write([]byte) (int, error) }, s string) {
	var lenBuf [8]byte
	binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(s)))
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write([]byte(s))
}

func writeHashBytes(h interface{ Write([]byte) (int, error) }, b []byte) {
	var lenBuf [8]byte
	binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(b)))
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write(b)
}

func hashTreeNonTest(h interface{ Write([]byte) (int, error) }, root, relDir string) error {
	base := filepath.Join(root, filepath.FromSlash(relDir))
	if _, err := os.Stat(base); err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		return err
	}
	var files []string
	err := filepath.WalkDir(base, func(p string, d fs.DirEntry, werr error) error {
		if werr != nil {
			return werr
		}
		if d.IsDir() {
			return nil
		}
		name := d.Name()
		if strings.HasSuffix(name, "_test.go") {
			return nil
		}
		if strings.HasSuffix(name, ".go") || strings.HasSuffix(name, ".mod") || strings.HasSuffix(name, ".json") {
			rel, rerr := filepath.Rel(root, p)
			if rerr != nil {
				return rerr
			}
			files = append(files, filepath.ToSlash(rel))
		}
		return nil
	})
	if err != nil {
		return err
	}
	sort.Strings(files)
	for _, rel := range files {
		raw, rerr := os.ReadFile(filepath.Join(root, filepath.FromSlash(rel)))
		if rerr != nil {
			return rerr
		}
		writeHashString(h, rel)
		writeHashBytes(h, raw)
	}
	return nil
}

func toolBinaryCacheKey(root, toolName string) (string, string, error) {
	h := sha256.New()
	writeHashString(h, testToolBinCacheVersion)
	writeHashString(h, toolName)
	writeHashString(h, runtime.GOOS)
	writeHashString(h, runtime.GOARCH)
	writeHashString(h, runtime.Version())
	for _, k := range []string{"GOOS", "GOARCH", "CGO_ENABLED", "GOFLAGS", "GOEXPERIMENT", "GOROOT"} {
		v, ok := os.LookupEnv(k)
		if ok {
			writeHashString(h, k+"=1:"+v)
		} else {
			writeHashString(h, k+"=0")
		}
	}
	goMod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return "", "", err
	}
	writeHashString(h, "go.mod")
	writeHashBytes(h, goMod)

	dirs := []string{"cmd/" + toolName, "puritycore", "runtime"}
	if toolName == "probatio-ire" {
		dirs = append(dirs, "internal")
	}
	for _, d := range dirs {
		if err := hashTreeNonTest(h, root, d); err != nil {
			return "", "", err
		}
	}
	ext := ""
	targetGOOS := strings.TrimSpace(os.Getenv("GOOS"))
	if targetGOOS == "" {
		targetGOOS = runtime.GOOS
	}
	if targetGOOS == "windows" {
		ext = ".exe"
	}
	return hex.EncodeToString(h.Sum(nil)), ext, nil
}

func isUsableBinary(p string) bool {
	fi, err := os.Lstat(p)
	return err == nil && fi.Mode().IsRegular() && fi.Size() > 0
}

func randHex(nBytes int) string {
	b := make([]byte, nBytes)
	if _, err := rand.Read(b); err != nil {
		return fmt.Sprintf("%d", time.Now().UnixNano())
	}
	return hex.EncodeToString(b)
}

// ToolBinary builds (or reuses from the content-addressed cross-package test
// cache) ./cmd/<toolName> and returns the path to the executable binary.
func ToolBinary(t testing.TB, toolName string) string {
	t.Helper()
	root := RepoRoot(t)
	cacheKey := root + "\x00" + toolName
	toolBinMu.Lock()
	entry, ok := toolBinCache[cacheKey]
	if !ok {
		entry = &cachedToolEntry{}
		toolBinCache[cacheKey] = entry
	}
	toolBinMu.Unlock()

	entry.once.Do(func() {
		cacheDir, enabled := toolCacheDir()
		if enabled {
			if key, ext, err := toolBinaryCacheKey(root, toolName); err == nil {
				if mkErr := os.MkdirAll(cacheDir, 0o700); mkErr == nil {
					finalPath := filepath.Join(cacheDir, toolName+"-"+key[:24]+ext)
					if isUsableBinary(finalPath) {
						entry.path = finalPath
						return
					}
					tmpPath := filepath.Join(cacheDir, fmt.Sprintf(".tmp-%s-%d-%s%s", toolName, os.Getpid(), randHex(6), ext))
					cmd := exec.Command("go", "build", "-o", tmpPath, "./cmd/"+toolName)
					cmd.Dir = root
					if out, berr := cmd.CombinedOutput(); berr != nil {
						_ = os.Remove(tmpPath)
						entry.err = fmt.Errorf("build ./cmd/%s: %w\n%s", toolName, berr, string(out))
						return
					}
					for attempt := 0; attempt < 5; attempt++ {
						if rerr := os.Rename(tmpPath, finalPath); rerr == nil {
							entry.path = finalPath
							return
						}
						if isUsableBinary(finalPath) {
							_ = os.Remove(tmpPath)
							entry.path = finalPath
							return
						}
						time.Sleep(time.Duration(attempt+1) * 20 * time.Millisecond)
					}
					// Fall back to the freshly built binary if another process held a lock on finalPath.
					if isUsableBinary(tmpPath) {
						entry.path = tmpPath
						return
					}
				}
			}
		}

		// Non-cached fallback: build into a dedicated temp directory.
		tmpDir, err := os.MkdirTemp("", "probatio-test-tool-"+toolName+"-*")
		if err != nil {
			entry.err = err
			return
		}
		ext := ""
		if runtime.GOOS == "windows" {
			ext = ".exe"
		}
		outBin := filepath.Join(tmpDir, toolName+ext)
		cmd := exec.Command("go", "build", "-o", outBin, "./cmd/"+toolName)
		cmd.Dir = root
		if out, berr := cmd.CombinedOutput(); berr != nil {
			entry.err = fmt.Errorf("build ./cmd/%s: %w\n%s", toolName, berr, string(out))
			return
		}
		entry.path = outBin
	})

	if entry.err != nil {
		t.Fatal(entry.err)
	}
	return entry.path
}
