//go:build windows

package main

import (
	"os/exec"
	"testing"
)

// makeDirReadOnly denies creating files or subdirectories in dir using the
// locale-independent Everyone SID (*S-1-1-0) so NTFS blocks os.CreateTemp on
// both localized Windows installations and elevated shells while preserving
// read access to existing files (matching POSIX chmod 0555 semantics).
func makeDirReadOnly(t *testing.T, dir string) {
	t.Helper()
	if out, err := exec.Command("icacls", dir, "/deny", "*S-1-1-0:(WD,AD)").CombinedOutput(); err != nil {
		t.Fatalf("icacls deny write on %s failed: %v\n%s", dir, err, out)
	}
	t.Cleanup(func() {
		if out, err := exec.Command("icacls", dir, "/remove:d", "*S-1-1-0").CombinedOutput(); err != nil {
			t.Errorf("icacls restore on %s failed: %v\n%s", dir, err, out)
		}
	})
}
