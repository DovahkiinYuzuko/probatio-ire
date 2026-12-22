package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sync"
	"testing"
)

var (
	sharedApplyBinDir string
	applyCompilerOnce sync.Once
	applyCompilerBin  string
	applyCompilerErr  error
)

func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "probatio-apply-bins-*")
	if err != nil {
		fmt.Fprintf(os.Stderr, "mkdtemp: %v\n", err)
		os.Exit(1)
	}
	sharedApplyBinDir = dir
	code := m.Run()
	_ = os.RemoveAll(dir)
	os.Exit(code)
}

func sharedCompilerBin(t *testing.T) string {
	t.Helper()
	applyCompilerOnce.Do(func() {
		root, err := filepath.Abs(filepath.Join("..", ".."))
		if err != nil {
			applyCompilerErr = fmt.Errorf("resolve repo root: %w", err)
			return
		}
		base := sharedApplyBinDir
		if base == "" {
			base, err = os.MkdirTemp("", "probatio-apply-compiler-*")
			if err != nil {
				applyCompilerErr = err
				return
			}
		}
		ext := ""
		if runtime.GOOS == "windows" {
			ext = ".exe"
		}
		bin := filepath.Join(base, "probatio-ire"+ext)
		if out, err := exec.Command("go", "build", "-o", bin, filepath.Join(root, "cmd", "probatio-ire")).CombinedOutput(); err != nil {
			applyCompilerErr = fmt.Errorf("build probatio-ire: %v\n%s", err, string(out))
			return
		}
		applyCompilerBin = bin
	})
	if applyCompilerErr != nil {
		t.Fatal(applyCompilerErr)
	}
	return applyCompilerBin
}
