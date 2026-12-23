package testutil

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

type fakeTB struct {
	testing.TB
	skipped  int
	skipMsg  string
	fataled  int
	fatalMsg string
}

func (f *fakeTB) Helper() {}

func (f *fakeTB) Skip(args ...any) {
	f.skipped++
	f.skipMsg = fmt.Sprint(args...)
}

func (f *fakeTB) Fatalf(format string, args ...any) {
	f.fataled++
	f.fatalMsg = fmt.Sprintf(format, args...)
}

func TestIsZ3Required(t *testing.T) {
	cases := []struct {
		val  string
		want bool
	}{
		{"", false},
		{"0", false},
		{"false", false},
		{"no", false},
		{"1", true},
		{"true", true},
		{"TRUE", true},
		{" yes ", true},
	}
	for _, tc := range cases {
		t.Run("val="+tc.val, func(t *testing.T) {
			t.Setenv(EnvRequireZ3, tc.val)
			if got := IsZ3Required(); got != tc.want {
				t.Fatalf("IsZ3Required() with %q = %v, want %v", tc.val, got, tc.want)
			}
		})
	}
}

func TestRequireAndOptionalZ3(t *testing.T) {
	origFallback := unixFallbackZ3Path
	unixFallbackZ3Path = filepath.Join(t.TempDir(), "nonexistent-z3")
	t.Cleanup(func() { unixFallbackZ3Path = origFallback })

	t.Run("missing_optional_mode", func(t *testing.T) {
		t.Setenv("PATH", t.TempDir())
		t.Setenv(EnvRequireZ3, "")

		tbReq := &fakeTB{TB: t}
		if got := RequireZ3(tbReq); got != "" {
			t.Fatalf("RequireZ3() = %q, want empty", got)
		}
		if tbReq.skipped != 1 || tbReq.fataled != 0 {
			t.Fatalf("RequireZ3() skipped=%d fataled=%d, want 1/0", tbReq.skipped, tbReq.fataled)
		}

		tbOpt := &fakeTB{TB: t}
		if got := OptionalZ3(tbOpt); got != "" {
			t.Fatalf("OptionalZ3() = %q, want empty", got)
		}
		if tbOpt.skipped != 0 || tbOpt.fataled != 0 {
			t.Fatalf("OptionalZ3() skipped=%d fataled=%d, want 0/0", tbOpt.skipped, tbOpt.fataled)
		}
	})

	t.Run("missing_required_mode", func(t *testing.T) {
		t.Setenv("PATH", t.TempDir())
		t.Setenv(EnvRequireZ3, "1")

		tbReq := &fakeTB{TB: t}
		if got := RequireZ3(tbReq); got != "" {
			t.Fatalf("RequireZ3() = %q, want empty", got)
		}
		if tbReq.fataled != 1 || tbReq.skipped != 0 || !strings.Contains(tbReq.fatalMsg, EnvRequireZ3) {
			t.Fatalf("RequireZ3() fataled=%d skipped=%d msg=%q", tbReq.fataled, tbReq.skipped, tbReq.fatalMsg)
		}

		tbOpt := &fakeTB{TB: t}
		if got := OptionalZ3(tbOpt); got != "" {
			t.Fatalf("OptionalZ3() = %q, want empty", got)
		}
		if tbOpt.fataled != 1 || tbOpt.skipped != 0 || !strings.Contains(tbOpt.fatalMsg, EnvRequireZ3) {
			t.Fatalf("OptionalZ3() fataled=%d skipped=%d msg=%q", tbOpt.fataled, tbOpt.skipped, tbOpt.fatalMsg)
		}
	})

	t.Run("present_on_path", func(t *testing.T) {
		binDir := t.TempDir()
		z3Name := "z3"
		if runtime.GOOS == "windows" {
			z3Name = "z3.exe"
		}
		fakeZ3 := filepath.Join(binDir, z3Name)
		if err := os.WriteFile(fakeZ3, []byte("#!/bin/sh\n"), 0755); err != nil {
			t.Fatal(err)
		}
		t.Setenv("PATH", binDir)
		t.Setenv(EnvRequireZ3, "1")

		tbReq := &fakeTB{TB: t}
		gotReq := RequireZ3(tbReq)
		if tbReq.fataled != 0 || tbReq.skipped != 0 || !strings.EqualFold(gotReq, fakeZ3) {
			t.Fatalf("RequireZ3() got=%q fataled=%d skipped=%d, want %q", gotReq, tbReq.fataled, tbReq.skipped, fakeZ3)
		}

		tbOpt := &fakeTB{TB: t}
		gotOpt := OptionalZ3(tbOpt)
		if tbOpt.fataled != 0 || tbOpt.skipped != 0 || !strings.EqualFold(gotOpt, fakeZ3) {
			t.Fatalf("OptionalZ3() got=%q fataled=%d skipped=%d, want %q", gotOpt, tbOpt.fataled, tbOpt.skipped, fakeZ3)
		}
	})
}
