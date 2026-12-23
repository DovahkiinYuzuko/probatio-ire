package query

import (
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

const diskCacheVersion = "v1"

// resolveDiskCacheDir mirrors internal/driver/bincache.go environment variables:
//   - PROBATIO_IRE_NO_CACHE=1|true|yes disables disk caching
//   - PROBATIO_IRE_CACHE_DIR=<dir> overrides the cache root (or "off"/"none")
func resolveDiskCacheDir(overrideDir string, disableDisk bool) (string, bool) {
	if disableDisk {
		return "", false
	}
	noCache := strings.TrimSpace(os.Getenv("PROBATIO_IRE_NO_CACHE"))
	if noCache == "1" || strings.EqualFold(noCache, "true") || strings.EqualFold(noCache, "yes") {
		return "", false
	}
	if overrideDir != "" {
		return filepath.Join(overrideDir, "query-cache", diskCacheVersion), true
	}
	if custom := strings.TrimSpace(os.Getenv("PROBATIO_IRE_CACHE_DIR")); custom != "" {
		if strings.EqualFold(custom, "off") || strings.EqualFold(custom, "none") {
			return "", false
		}
		return filepath.Join(custom, "query-cache", diskCacheVersion), true
	}
	base, err := os.UserCacheDir()
	if err != nil || strings.TrimSpace(base) == "" {
		return "", false
	}
	return filepath.Join(base, "probatio-ire", "query-cache", diskCacheVersion), true
}

func solverFingerprint(solverBin string) string {
	s := strings.TrimSpace(solverBin)
	if s == "" {
		return "builtin"
	}
	h := sha256.New()
	writeField(h, "solver")
	resolved := s
	if p, err := exec.LookPath(s); err == nil {
		if realP, rerr := filepath.EvalSymlinks(p); rerr == nil {
			resolved = realP
		} else {
			resolved = p
		}
	}
	writeField(h, filepath.Clean(resolved))
	if fi, err := os.Stat(resolved); err == nil {
		writeField(h, fmt.Sprintf("%d:%d", fi.Size(), fi.ModTime().UnixNano()))
	}
	return hex.EncodeToString(h.Sum(nil))
}

func readDiskJSON[T any](dir, key string) (T, bool) {
	var zero T
	if dir == "" || key == "" {
		return zero, false
	}
	path := filepath.Join(dir, key[:2], key+".json")
	raw, err := os.ReadFile(path)
	if err != nil {
		return zero, false
	}
	var val T
	if err := json.Unmarshal(raw, &val); err != nil {
		return zero, false
	}
	return val, true
}

func writeDiskJSON(dir, key string, val any) {
	if dir == "" || key == "" {
		return
	}
	raw, err := json.Marshal(val)
	if err != nil {
		return
	}
	sub := filepath.Join(dir, key[:2])
	if err := os.MkdirAll(sub, 0o755); err != nil {
		return
	}
	var rnd [6]byte
	_, _ = rand.Read(rnd[:])
	tmp := filepath.Join(sub, key+".tmp-"+hex.EncodeToString(rnd[:]))
	if err := os.WriteFile(tmp, raw, 0o644); err != nil {
		return
	}
	dst := filepath.Join(sub, key+".json")
	if err := os.Rename(tmp, dst); err != nil {
		_ = os.Remove(tmp)
	}
}
