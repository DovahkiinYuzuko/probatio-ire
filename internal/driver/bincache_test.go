package driver

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
)

func TestBinaryCacheHitInvalidationAndConcurrency(t *testing.T) {
	cacheDir := t.TempDir()
	t.Setenv("PROBATIO_IRE_CACHE_DIR", cacheDir)
	t.Setenv("PROBATIO_IRE_NO_CACHE", "")

	workDir := t.TempDir()
	irePath := filepath.Join(workDir, "app.ire")
	src1 := `
entry flow main() -> Result<Unit, Error> {
	print("cache-v1")
	return Ok(unit())
}
`
	if err := os.WriteFile(irePath, []byte(src1), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Cold miss populates cacheDir and executes cleanly.
	var out1, err1 bytes.Buffer
	code, ds := RunWithOptions(irePath, RunOptions{}, &out1, &err1)
	if len(ds) > 0 || code != 0 || strings.TrimSpace(out1.String()) != "cache-v1" {
		t.Fatalf("first run failed: code=%d ds=%+v out=%q err=%q", code, ds, out1.String(), err1.String())
	}
	entries1, err := os.ReadDir(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	binCount := func(ents []os.DirEntry) int {
		n := 0
		for _, e := range ents {
			if !e.IsDir() && !strings.HasPrefix(e.Name(), ".") {
				n++
			}
		}
		return n
	}
	if binCount(entries1) != 1 {
		t.Fatalf("expected 1 cached binary after cold miss, got %d", binCount(entries1))
	}

	// 2. Second identical run hits cache without adding entries, and concurrent runs succeed.
	var wg sync.WaitGroup
	for i := 0; i < 4; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var o, e bytes.Buffer
			c, d := RunWithOptions(irePath, RunOptions{}, &o, &e)
			if len(d) > 0 || c != 0 || strings.TrimSpace(o.String()) != "cache-v1" {
				t.Errorf("concurrent cache-hit run failed: code=%d ds=%+v out=%q err=%q", c, d, o.String(), e.String())
			}
		}()
	}
	wg.Wait()
	entries2, _ := os.ReadDir(cacheDir)
	if binCount(entries2) != 1 {
		t.Fatalf("expected still 1 cached binary after hits, got %d", binCount(entries2))
	}

	// 3. Editing .ire invalidates cache key and produces updated output.
	src2 := `
entry flow main() -> Result<Unit, Error> {
	print("cache-v2")
	return Ok(unit())
}
`
	if err := os.WriteFile(irePath, []byte(src2), 0o644); err != nil {
		t.Fatal(err)
	}
	var out2, err2 bytes.Buffer
	code, ds = RunWithOptions(irePath, RunOptions{}, &out2, &err2)
	if len(ds) > 0 || code != 0 || strings.TrimSpace(out2.String()) != "cache-v2" {
		t.Fatalf("updated run failed: code=%d ds=%+v out=%q err=%q", code, ds, out2.String(), err2.String())
	}
	entries3, _ := os.ReadDir(cacheDir)
	if binCount(entries3) != 2 {
		t.Fatalf("expected 2 cached binaries after edit, got %d", binCount(entries3))
	}

	// 4. Env var change invalidates cache key.
	files, ds := EmitModuleWithOptions(irePath, CompileOptions{})
	if len(ds) > 0 {
		t.Fatalf("EmitModuleWithOptions failed: %+v", ds)
	}
	k1, _, err := computeBinaryCacheKey(files)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOFLAGS", "-trimpath")
	k2, _, err := computeBinaryCacheKey(files)
	if err != nil {
		t.Fatal(err)
	}
	if k1 == k2 {
		t.Fatalf("expected GOFLAGS change to alter cache key, both were %s", k1)
	}

	// 5. PROBATIO_IRE_NO_CACHE=1 disables cache cleanly.
	t.Setenv("PROBATIO_IRE_NO_CACHE", "1")
	if _, enabled := resolveBinaryCacheDir(); enabled {
		t.Fatalf("expected PROBATIO_IRE_NO_CACHE=1 to disable cache")
	}

	// 6. copyBinaryAtomic produces matching content and leaves no temp files behind.
	copyDst := filepath.Join(workDir, "copied-bin")
	if err := copyBinaryAtomic(irePath, copyDst); err != nil {
		t.Fatalf("copyBinaryAtomic failed: %v", err)
	}
	wantBytes, _ := os.ReadFile(irePath)
	gotBytes, err := os.ReadFile(copyDst)
	if err != nil || !bytes.Equal(wantBytes, gotBytes) {
		t.Fatalf("copyBinaryAtomic content mismatch: err=%v", err)
	}
}

func TestCopyBinaryViaSubprocess(t *testing.T) {
	cpExe, err := exec.LookPath("cp")
	if err != nil && runtime.GOOS == "windows" {
		candidate := filepath.Join(os.Getenv("ProgramFiles"), "Git", "usr", "bin", "cp.exe")
		if _, statErr := os.Stat(candidate); statErr == nil {
			cpExe = candidate
			err = nil
		}
	}
	if err != nil {
		t.Skip("cp command not available")
	}

	dir := t.TempDir()
	src := filepath.Join(dir, "src-bin")
	dst := filepath.Join(dir, "dst-bin")
	payload := []byte("subprocess-copy-payload")
	if err := os.WriteFile(src, payload, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := copyBinaryViaSubprocess(cpExe, src, dst); err != nil {
		t.Fatalf("copyBinaryViaSubprocess failed: %v", err)
	}
	got, err := os.ReadFile(dst)
	if err != nil || !bytes.Equal(payload, got) {
		t.Fatalf("content mismatch: err=%v got=%q", err, got)
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), ".probatio-bin-") {
			t.Fatalf("stale temp file left behind: %s", e.Name())
		}
	}
}
