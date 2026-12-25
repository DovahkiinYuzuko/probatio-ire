package rt

import (
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
)

func TestRemoveFileForceRetriesTransientOpenHandle(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "transient.lock")
	if err := os.WriteFile(p, []byte("token=abc\n"), 0600); err != nil {
		t.Fatal(err)
	}

	f, err := os.Open(p)
	if err != nil {
		t.Fatal(err)
	}
	done := make(chan struct{})
	go func() {
		defer close(done)
		time.Sleep(40 * time.Millisecond)
		_ = f.Close()
	}()

	removeFileForce(p)
	<-done

	if _, err := os.Stat(p); !os.IsNotExist(err) {
		t.Fatalf("expected %s to be removed after transient open handle closed, stat err=%v", p, err)
	}
}

func TestAcquireFileLocksConcurrentContentionNoOrphan(t *testing.T) {
	dir := t.TempDir()
	target := filepath.Join(dir, "config.json")
	if err := os.WriteFile(target, []byte(`{"ok":true}`), 0644); err != nil {
		t.Fatal(err)
	}

	const workers = 6
	const iters = 10
	var wg sync.WaitGroup
	errs := make(chan error, workers*iters)

	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				locks, err := AcquireFileLocks([]string{target}, 20*time.Second)
				if err != nil {
					errs <- err
					return
				}
				time.Sleep(2 * time.Millisecond)
				locks.Release()
			}
		}()
	}
	wg.Wait()
	close(errs)

	for err := range errs {
		t.Fatalf("concurrent lock acquisition failed: %v", err)
	}

	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	for _, ent := range entries {
		if strings.HasSuffix(ent.Name(), ".lock") {
			t.Fatalf("orphaned lockfile remained after all releases: %s", ent.Name())
		}
	}
}
