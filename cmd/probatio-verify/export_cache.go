package main

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
)

var (
	exportCacheMu sync.RWMutex
	exportCache   = make(map[string]map[string]string) // envKey -> importPath -> exportArchive
)

func verifyEnvCacheKey() string {
	return verifyEnvCacheKeyForTarget(false)
}

func verifyEnvCacheKeyForTarget(wasm bool) string {
	goroot := os.Getenv("GOROOT")
	if goroot == "" {
		goroot = runtime.GOROOT()
	}
	goos := os.Getenv("GOOS")
	if goos == "" {
		goos = runtime.GOOS
	}
	goarch := os.Getenv("GOARCH")
	if goarch == "" {
		goarch = runtime.GOARCH
	}
	if wasm {
		goos = "js"
		goarch = "wasm"
	}
	gocache := os.Getenv("GOCACHE")
	return strings.Join([]string{goroot, goos, goarch, gocache, "GOWORK=off", "GOTOOLCHAIN=local"}, "|")
}

func isPathUnderDir(target, dir string) bool {
	if target == "" || dir == "" {
		return false
	}
	absT, err1 := filepath.Abs(target)
	absD, err2 := filepath.Abs(dir)
	if err1 != nil || err2 != nil {
		return false
	}
	rel, err := filepath.Rel(absD, absT)
	if err != nil {
		return false
	}
	return rel == "." || (!strings.HasPrefix(rel, ".."+string(filepath.Separator)) && rel != "..")
}

func lookupCachedExport(envKey, importPath string) (string, bool) {
	exportCacheMu.RLock()
	m := exportCache[envKey]
	exp := m[importPath]
	exportCacheMu.RUnlock()
	if exp == "" {
		return "", false
	}
	if _, err := os.Stat(exp); err != nil {
		exportCacheMu.Lock()
		if cur := exportCache[envKey]; cur != nil && cur[importPath] == exp {
			delete(cur, importPath)
		}
		exportCacheMu.Unlock()
		return "", false
	}
	return exp, true
}

func storeCachedExport(envKey, importPath, exp, modDir string) {
	if importPath == "" || exp == "" || isPathUnderDir(exp, modDir) {
		return
	}
	exportCacheMu.Lock()
	m := exportCache[envKey]
	if m == nil {
		m = make(map[string]string)
		exportCache[envKey] = m
	}
	m[importPath] = exp
	exportCacheMu.Unlock()
}
