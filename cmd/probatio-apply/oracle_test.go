package main

import (
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func makeSimplePlan(t *testing.T, files []map[string]string, schemas map[string]any, ops []map[string]any) string {
	t.Helper()
	payload := map[string]any{
		"version": 2,
		"dry_run": true,
		"count":   len(ops),
		"files":   files,
		"schemas": schemas,
		"plan":    ops,
	}
	b, err := json.Marshal(payload)
	if err != nil {
		t.Fatal(err)
	}
	p := filepath.Join(t.TempDir(), "plan.json")
	if err := os.WriteFile(p, b, 0644); err != nil {
		t.Fatal(err)
	}
	return p
}

func assertNoTempFiles(t *testing.T, dirs ...string) {
	t.Helper()
	for _, dir := range dirs {
		entries, err := os.ReadDir(dir)
		if err != nil {
			t.Fatalf("read dir %s: %v", dir, err)
		}
		for _, entry := range entries {
			if strings.HasPrefix(entry.Name(), ".probatio-apply-") && strings.HasSuffix(entry.Name(), ".tmp") {
				t.Fatalf("unexpected leftover temp file in %s: %s", dir, entry.Name())
			}
		}
	}
}

func mustSymlinkOrSkipOnWindows(t *testing.T, target, link string) {
	t.Helper()
	if err := os.Symlink(target, link); err != nil {
		if runtime.GOOS == "windows" {
			t.Skipf("symlink creation unavailable on this Windows environment (enable Developer Mode or SeCreateSymbolicLinkPrivilege): %v", err)
		}
		t.Fatalf("os.Symlink(%q, %q): %v", target, link, err)
	}
}

func TestOracleApplyContainmentAndRollback(t *testing.T) {
	orig := []byte(`{"name":"ok"}` + "\n")
	digest := shaHex(orig)
	schemaObj := func(file string) map[string]any {
		return map[string]any{
			"file":   file,
			"fields": []map[string]any{{"path": "name", "base": "string", "optional": false}},
		}
	}

	makeTwoFileFixture := func(t *testing.T) (work, dirA, dirB, fileA, fileB, plan string) {
		t.Helper()
		work = t.TempDir()
		dirA = filepath.Join(work, "dirA")
		dirB = filepath.Join(work, "dirB")
		if err := os.MkdirAll(dirA, 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(dirB, 0755); err != nil {
			t.Fatal(err)
		}
		fileA = filepath.Join(dirA, "a.json")
		fileB = filepath.Join(dirB, "b.json")
		if err := os.WriteFile(fileA, orig, 0644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(fileB, orig, 0644); err != nil {
			t.Fatal(err)
		}
		relA := "dirA/a.json"
		relB := "dirB/b.json"
		plan = makeSimplePlan(t,
			[]map[string]string{
				{"schema": "A", "file": relA, "sha256": digest},
				{"schema": "B", "file": relB, "sha256": digest},
			},
			map[string]any{"A": schemaObj(relA), "B": schemaObj(relB)},
			[]map[string]any{
				{"flow": "f", "op": "set", "schema": "A", "file": relA, "key": "name", "new": `"newA"`, "origin": "t:1", "allow": []string{"name"}},
				{"flow": "f", "op": "set", "schema": "B", "file": relB, "key": "name", "new": `"newB"`, "origin": "t:2", "allow": []string{"name"}},
			},
		)
		return work, dirA, dirB, fileA, fileB, plan
	}

	t.Run("PA-02_rejects_symlinks_and_sibling_prefix_traversal", func(t *testing.T) {
		parent := t.TempDir()
		work := filepath.Join(parent, "work")
		evil := filepath.Join(parent, "work-evil")
		if err := os.MkdirAll(work, 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(evil, 0755); err != nil {
			t.Fatal(err)
		}
		evilFile := filepath.Join(evil, "cfg.json")
		if err := os.WriteFile(evilFile, orig, 0644); err != nil {
			t.Fatal(err)
		}
		realFile := filepath.Join(work, "real.json")
		if err := os.WriteFile(realFile, orig, 0644); err != nil {
			t.Fatal(err)
		}

		for _, tc := range []struct {
			name       string
			file       string
			linkTarget string
			linkPath   string
			wantErrSub string
		}{
			{"leaf_symlink", "leaf_link.json", evilFile, filepath.Join(work, "leaf_link.json"), "symlink"},
			{"parent_symlink", "sub_link/cfg.json", evil, filepath.Join(work, "sub_link"), "symlink"},
			{"sibling_prefix_traversal", "../work-evil/cfg.json", "", "", "escapes"},
			{"intra_dir_symlink_alias", "alias.json", realFile, filepath.Join(work, "alias.json"), "symlink"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				if tc.linkPath != "" {
					mustSymlinkOrSkipOnWindows(t, tc.linkTarget, tc.linkPath)
				}
				plan := makeSimplePlan(t,
					[]map[string]string{{"schema": "S", "file": tc.file, "sha256": digest}},
					map[string]any{"S": schemaObj(tc.file)},
					[]map[string]any{{"flow": "f", "op": "set", "schema": "S", "file": tc.file, "key": "name", "new": `"pwn"`, "origin": "t:1", "allow": []string{"name"}}},
				)
				_, err := applyPlanFile(plan, work, "", false)
				if err == nil {
					t.Fatalf("expected %s (%s) to be rejected", tc.name, tc.file)
				}
				if !strings.Contains(err.Error(), tc.wantErrSub) {
					t.Fatalf("expected %s rejection error containing %q, got %v", tc.name, tc.wantErrSub, err)
				}
			})
		}
		if got, _ := os.ReadFile(evilFile); string(got) != string(orig) {
			t.Fatalf("external file modified!")
		}
		if got, _ := os.ReadFile(realFile); string(got) != string(orig) {
			t.Fatalf("aliased real file modified!")
		}
	})

	t.Run("PA-05_rolls_back_first_file_when_second_dir_readonly", func(t *testing.T) {
		work, dirA, dirB, fileA, fileB, plan := makeTwoFileFixture(t)
		makeDirReadOnly(t, dirB)

		_, err := applyPlanFile(plan, work, "", false)
		if err == nil {
			t.Fatalf("expected apply to fail when dirB is read-only")
		}
		if !strings.Contains(err.Error(), "rolled back 1 file(s)") {
			t.Fatalf("expected rollback report in error, got %v", err)
		}
		gotA, err := os.ReadFile(fileA)
		if err != nil {
			t.Fatal(err)
		}
		if string(gotA) != string(orig) {
			t.Fatalf("expected dirA/a.json to be rolled back verbatim, got %q", gotA)
		}
		gotB, err := os.ReadFile(fileB)
		if err != nil {
			t.Fatal(err)
		}
		if string(gotB) != string(orig) {
			t.Fatalf("expected dirB/b.json to remain unchanged, got %q", gotB)
		}
		assertNoTempFiles(t, dirA, dirB)
	})

	t.Run("PA-06_deterministic_rollback_on_second_file_io_error", func(t *testing.T) {
		t.Run("rename_fails_on_second_file", func(t *testing.T) {
			work, dirA, dirB, fileA, fileB, plan := makeTwoFileFixture(t)
			canonFileA, err := canonicalPath(fileA)
			if err != nil {
				t.Fatal(err)
			}
			canonFileB, err := canonicalPath(fileB)
			if err != nil {
				t.Fatal(err)
			}
			wantDstKey := canonMapKey(filepath.Clean(canonFileB))
			injected := false
			sawFirstCommitted := false
			origRename := renameFileFn
			t.Cleanup(func() { renameFileFn = origRename })
			renameFileFn = func(oldpath, newpath string) error {
				if !injected && canonMapKey(filepath.Clean(newpath)) == wantDstKey {
					injected = true
					midA, readErr := os.ReadFile(canonFileA)
					if readErr == nil && string(midA) != string(orig) && strings.Contains(string(midA), `"newA"`) {
						sawFirstCommitted = true
					}
					return errors.New("injected rename failure")
				}
				return origRename(oldpath, newpath)
			}

			_, err = applyPlanFile(plan, work, "", false)
			if err == nil {
				t.Fatalf("expected apply to fail on injected rename failure")
			}
			if !injected || !sawFirstCommitted {
				t.Fatalf("expected first file to be committed before injected failure (injected=%v sawFirstCommitted=%v)", injected, sawFirstCommitted)
			}
			if !strings.Contains(err.Error(), "injected rename failure") || !strings.Contains(err.Error(), "rolled back 1 file(s)") {
				t.Fatalf("expected injected error and rollback report, got %v", err)
			}
			if gotA, _ := os.ReadFile(fileA); string(gotA) != string(orig) {
				t.Fatalf("expected dirA/a.json to be rolled back verbatim, got %q", gotA)
			}
			if gotB, _ := os.ReadFile(fileB); string(gotB) != string(orig) {
				t.Fatalf("expected dirB/b.json to remain unchanged, got %q", gotB)
			}
			assertNoTempFiles(t, dirA, dirB)
		})

		t.Run("create_temp_fails_on_second_file", func(t *testing.T) {
			work, dirA, dirB, fileA, fileB, plan := makeTwoFileFixture(t)
			canonFileA, err := canonicalPath(fileA)
			if err != nil {
				t.Fatal(err)
			}
			canonDirB, err := canonicalPath(dirB)
			if err != nil {
				t.Fatal(err)
			}
			wantDirKey := canonMapKey(filepath.Clean(canonDirB))
			injected := false
			sawFirstCommitted := false
			origCreateTemp := createTempFn
			t.Cleanup(func() { createTempFn = origCreateTemp })
			createTempFn = func(dir, pattern string) (*os.File, error) {
				if !injected && canonMapKey(filepath.Clean(dir)) == wantDirKey {
					injected = true
					midA, readErr := os.ReadFile(canonFileA)
					if readErr == nil && string(midA) != string(orig) && strings.Contains(string(midA), `"newA"`) {
						sawFirstCommitted = true
					}
					return nil, errors.New("injected create temp failure")
				}
				return origCreateTemp(dir, pattern)
			}

			_, err = applyPlanFile(plan, work, "", false)
			if err == nil {
				t.Fatalf("expected apply to fail on injected createTemp failure")
			}
			if !injected || !sawFirstCommitted {
				t.Fatalf("expected first file to be committed before injected failure (injected=%v sawFirstCommitted=%v)", injected, sawFirstCommitted)
			}
			if !strings.Contains(err.Error(), "injected create temp failure") || !strings.Contains(err.Error(), "rolled back 1 file(s)") {
				t.Fatalf("expected injected error and rollback report, got %v", err)
			}
			if gotA, _ := os.ReadFile(fileA); string(gotA) != string(orig) {
				t.Fatalf("expected dirA/a.json to be rolled back verbatim, got %q", gotA)
			}
			if gotB, _ := os.ReadFile(fileB); string(gotB) != string(orig) {
				t.Fatalf("expected dirB/b.json to remain unchanged, got %q", gotB)
			}
			assertNoTempFiles(t, dirA, dirB)
		})
	})
}
