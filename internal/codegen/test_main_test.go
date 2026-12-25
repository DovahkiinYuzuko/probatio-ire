package codegen

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

var (
	sharedCodegenRTDir string
	sharedCodegenRTErr error
	sharedCodegenOnce  sync.Once
	sharedCodegenRoot  string
)

func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "probatio-codegen-rt-*")
	if err != nil {
		fmt.Fprintf(os.Stderr, "mkdtemp: %v\n", err)
		os.Exit(1)
	}
	sharedCodegenRoot = dir
	code := m.Run()
	_ = os.RemoveAll(dir)
	os.Exit(code)
}

func getSharedCodegenRTDir(t *testing.T) string {
	t.Helper()
	sharedCodegenOnce.Do(func() {
		rtSrcDir, err := filepath.Abs(filepath.Join("..", "..", "runtime", "rt"))
		if err != nil {
			sharedCodegenRTErr = fmt.Errorf("abs runtime/rt: %w", err)
			return
		}
		rtEntries, err := os.ReadDir(rtSrcDir)
		if err != nil {
			sharedCodegenRTErr = fmt.Errorf("readdir runtime/rt: %w", err)
			return
		}
		dstDir := filepath.Join(sharedCodegenRoot, "rt")
		if err := os.MkdirAll(dstDir, 0o755); err != nil {
			sharedCodegenRTErr = fmt.Errorf("mkdir rt: %w", err)
			return
		}
		if err := os.WriteFile(filepath.Join(dstDir, "go.mod"), []byte("module example.com/auditapp/rt\n\ngo 1.27\n"), 0o644); err != nil {
			sharedCodegenRTErr = fmt.Errorf("write rt go.mod: %w", err)
			return
		}
		for _, ent := range rtEntries {
			if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".go") || strings.HasSuffix(ent.Name(), "_test.go") {
				continue
			}
			b, err := os.ReadFile(filepath.Join(rtSrcDir, ent.Name()))
			if err != nil {
				sharedCodegenRTErr = fmt.Errorf("read rt/%s: %w", ent.Name(), err)
				return
			}
			if err := os.WriteFile(filepath.Join(dstDir, ent.Name()), b, 0o644); err != nil {
				sharedCodegenRTErr = fmt.Errorf("write rt/%s: %w", ent.Name(), err)
				return
			}
		}
		sharedCodegenRTDir = dstDir
	})
	if sharedCodegenRTErr != nil {
		t.Fatal(sharedCodegenRTErr)
	}
	return sharedCodegenRTDir
}
