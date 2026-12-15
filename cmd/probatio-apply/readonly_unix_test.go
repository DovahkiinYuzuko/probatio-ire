//go:build unix

package main

import (
	"os"
	"testing"
)

func makeDirReadOnly(t *testing.T, dir string) {
	t.Helper()
	if os.Geteuid() == 0 {
		t.Skip("chmod 0555 does not block root; deterministic rollback is covered by PA-06")
	}
	if err := os.Chmod(dir, 0555); err != nil {
		t.Fatalf("chmod 0555 %s: %v", dir, err)
	}
	t.Cleanup(func() {
		_ = os.Chmod(dir, 0755)
	})
}
