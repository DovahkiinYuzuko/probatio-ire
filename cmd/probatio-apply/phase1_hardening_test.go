package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestWriteAtomicSyncRejectsIntermediateAndLeafSymlinks(t *testing.T) {
	base, err := canonicalPath(t.TempDir())
	if err != nil {
		t.Fatalf("canonicalPath(TempDir): %v", err)
	}
	sentinel := []byte("{\"secret\":\"untouched\"}\n")
	payload := []byte("{\"secret\":\"pwned\"}\n")

	t.Run("intermediate_symlink_dir", func(t *testing.T) {
		caseDir := filepath.Join(base, "intermediate")
		outsideDir := filepath.Join(caseDir, "outside")
		if err := os.MkdirAll(outsideDir, 0755); err != nil {
			t.Fatal(err)
		}
		outsideFile := filepath.Join(outsideDir, "target.json")
		if err := os.WriteFile(outsideFile, sentinel, 0644); err != nil {
			t.Fatal(err)
		}
		linkDir := filepath.Join(caseDir, "linkdir")
		mustSymlinkOrSkipOnWindows(t, outsideDir, linkDir)

		err := writeAtomicSync(filepath.Join(linkDir, "target.json"), payload, 0644)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "symlink") {
			t.Fatalf("expected symlink rejection error, got %v", err)
		}
		got, err := os.ReadFile(outsideFile)
		if err != nil {
			t.Fatal(err)
		}
		if string(got) != string(sentinel) {
			t.Fatalf("symlink target modified: got %q, want %q", got, sentinel)
		}
		assertNoTempFiles(t, outsideDir)
	})

	t.Run("leaf_symlink_target", func(t *testing.T) {
		caseDir := filepath.Join(base, "leaf")
		workDir := filepath.Join(caseDir, "work")
		outsideDir := filepath.Join(caseDir, "outside")
		if err := os.MkdirAll(workDir, 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(outsideDir, 0755); err != nil {
			t.Fatal(err)
		}
		outsideFile := filepath.Join(outsideDir, "target.json")
		if err := os.WriteFile(outsideFile, sentinel, 0644); err != nil {
			t.Fatal(err)
		}
		leafLink := filepath.Join(workDir, "leaf.json")
		mustSymlinkOrSkipOnWindows(t, outsideFile, leafLink)

		err := writeAtomicSync(leafLink, payload, 0644)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "symlink") {
			t.Fatalf("expected symlink rejection error, got %v", err)
		}
		fi, err := os.Lstat(leafLink)
		if err != nil {
			t.Fatalf("lstat leaf link: %v", err)
		}
		if fi.Mode()&os.ModeSymlink == 0 {
			t.Fatalf("leaf symlink was unexpectedly replaced with mode %v", fi.Mode())
		}
		got, err := os.ReadFile(outsideFile)
		if err != nil {
			t.Fatal(err)
		}
		if string(got) != string(sentinel) {
			t.Fatalf("symlink target modified: got %q, want %q", got, sentinel)
		}
		assertNoTempFiles(t, workDir, outsideDir)
	})

	t.Run("dangling_leaf_symlink", func(t *testing.T) {
		caseDir := filepath.Join(base, "dangling")
		workDir := filepath.Join(caseDir, "work")
		outsideDir := filepath.Join(caseDir, "outside")
		if err := os.MkdirAll(workDir, 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(outsideDir, 0755); err != nil {
			t.Fatal(err)
		}
		missingTarget := filepath.Join(outsideDir, "missing.json")
		leafLink := filepath.Join(workDir, "dangling.json")
		mustSymlinkOrSkipOnWindows(t, missingTarget, leafLink)

		err := writeAtomicSync(leafLink, payload, 0644)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "symlink") {
			t.Fatalf("expected symlink rejection error for dangling link, got %v", err)
		}
		if _, err := os.Lstat(missingTarget); !os.IsNotExist(err) {
			t.Fatalf("expected dangling symlink target not to be created, stat err=%v", err)
		}
		assertNoTempFiles(t, workDir, outsideDir)
	})

	t.Run("intra_dir_relative_symlink_subdir", func(t *testing.T) {
		caseDir := filepath.Join(base, "intradir")
		realSub := filepath.Join(caseDir, "real_sub")
		if err := os.MkdirAll(realSub, 0755); err != nil {
			t.Fatal(err)
		}
		realFile := filepath.Join(realSub, "target.json")
		if err := os.WriteFile(realFile, sentinel, 0644); err != nil {
			t.Fatal(err)
		}
		linkSub := filepath.Join(caseDir, "link_sub")
		mustSymlinkOrSkipOnWindows(t, "real_sub", linkSub)

		err := writeAtomicSync(filepath.Join(linkSub, "target.json"), payload, 0644)
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), "symlink") {
			t.Fatalf("expected symlink rejection error for intra-dir symlink, got %v", err)
		}
		got, err := os.ReadFile(realFile)
		if err != nil {
			t.Fatal(err)
		}
		if string(got) != string(sentinel) {
			t.Fatalf("intra-dir symlink target modified: got %q, want %q", got, sentinel)
		}
		assertNoTempFiles(t, realSub)
	})
}

func TestWriteAtomicSyncUpdatesPreservesModeAndLeavesNoTempFiles(t *testing.T) {
	dir, err := canonicalPath(t.TempDir())
	if err != nil {
		t.Fatalf("canonicalPath(TempDir): %v", err)
	}
	target := filepath.Join(dir, "config.json")
	if err := os.WriteFile(target, []byte("{\"theme\":\"light\"}\n"), 0644); err != nil {
		t.Fatal(err)
	}
	want := []byte("{\"theme\":\"dark\"}\n")
	wantMode := os.FileMode(0600)
	if err := writeAtomicSync(target, want, wantMode); err != nil {
		t.Fatalf("writeAtomicSync update failed: %v", err)
	}
	got, err := os.ReadFile(target)
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != string(want) {
		t.Fatalf("content mismatch: got %q, want %q", got, want)
	}
	if runtime.GOOS != "windows" {
		fi, err := os.Stat(target)
		if err != nil {
			t.Fatal(err)
		}
		if fi.Mode().Perm() != wantMode {
			t.Fatalf("mode mismatch: got %04o, want %04o", fi.Mode().Perm(), wantMode)
		}
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 1 || entries[0].Name() != "config.json" {
		names := make([]string, len(entries))
		for i, e := range entries {
			names[i] = e.Name()
		}
		t.Fatalf("unexpected files in parent directory: %v", names)
	}

	created := filepath.Join(dir, "rollback.json")
	createdMode := os.FileMode(0640)
	createdData := []byte("{\"version\":2}\n")
	if err := writeAtomicSync(created, createdData, createdMode); err != nil {
		t.Fatalf("writeAtomicSync create failed: %v", err)
	}
	gotCreated, err := os.ReadFile(created)
	if err != nil {
		t.Fatal(err)
	}
	if string(gotCreated) != string(createdData) {
		t.Fatalf("created content mismatch: got %q, want %q", gotCreated, createdData)
	}
	if runtime.GOOS != "windows" {
		fi, err := os.Stat(created)
		if err != nil {
			t.Fatal(err)
		}
		if fi.Mode().Perm() != createdMode {
			t.Fatalf("created mode mismatch: got %04o, want %04o", fi.Mode().Perm(), createdMode)
		}
	}
	entries, err = os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 2 {
		names := make([]string, len(entries))
		for i, e := range entries {
			names[i] = e.Name()
		}
		t.Fatalf("expected exactly 2 files in parent directory, got %v", names)
	}
}

func TestVerifyReplayPlanScrubsParentEnvAndSetsUTC(t *testing.T) {
	tmp := t.TempDir()
	srcPath := filepath.Join(tmp, "replay_helper.go")
	helperSrc := `package main

import (
	"encoding/json"
	"fmt"
	"os"
)

func main() {
	var planOut, envOut string
	args := os.Args[1:]
	for i := 0; i < len(args); i++ {
		switch args[i] {
		case "--plan-out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "missing --plan-out value")
				os.Exit(2)
			}
			i++
			planOut = args[i]
		case "--":
			if i+1 < len(args) {
				envOut = args[i+1]
			}
			i = len(args)
		}
	}
	if planOut == "" || envOut == "" {
		fmt.Fprintf(os.Stderr, "unexpected args: %v\n", os.Args)
		os.Exit(2)
	}
	envBytes, err := json.Marshal(os.Environ())
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if err := os.WriteFile(envOut, envBytes, 0600); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	plan := "{\"version\":2,\"dry_run\":true,\"count\":0,\"files\":[],\"schemas\":{},\"plan\":[]}\n"
	if err := os.WriteFile(planOut, []byte(plan), 0600); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
`
	if err := os.WriteFile(srcPath, []byte(helperSrc), 0644); err != nil {
		t.Fatal(err)
	}
	ext := ""
	if runtime.GOOS == "windows" {
		ext = ".exe"
	}
	binPath := filepath.Join(tmp, "replay_helper"+ext)
	if out, err := exec.Command("go", "build", "-o", binPath, srcPath).CombinedOutput(); err != nil {
		t.Fatalf("build replay helper: %v\n%s", err, out)
	}

	envDump := filepath.Join(tmp, "child_env.json")
	workDir := filepath.Join(tmp, "work")
	if err := os.MkdirAll(workDir, 0755); err != nil {
		t.Fatal(err)
	}

	t.Setenv("PROBATIO_APPLY_SECRET", "top-secret")
	t.Setenv("TZ", "Asia/Tokyo")
	parentHome := filepath.Join(tmp, "parent-home")
	if runtime.GOOS != "windows" {
		t.Setenv("HOME", parentHome)
	}

	expected := &planDocument{
		Version: 2,
		DryRun:  true,
		Count:   0,
		Args:    []string{envDump},
		Files:   []planFile{},
		Schemas: map[string]schemaRule{},
		Plan:    []planOp{},
	}
	if err := verifyReplayPlan(binPath, workDir, expected); err != nil {
		t.Fatalf("verifyReplayPlan failed: %v", err)
	}

	rawEnv, err := os.ReadFile(envDump)
	if err != nil {
		t.Fatalf("read child env dump: %v", err)
	}
	var pairs []string
	if err := json.Unmarshal(rawEnv, &pairs); err != nil {
		t.Fatalf("unmarshal child env: %v", err)
	}
	gotEnv := make(map[string]string, len(pairs))
	for _, entry := range pairs {
		k, v, ok := strings.Cut(entry, "=")
		if !ok {
			t.Fatalf("malformed env entry %q", entry)
		}
		if runtime.GOOS == "windows" {
			k = strings.ToUpper(k)
		}
		gotEnv[k] = v
	}

	if v, leaked := gotEnv["PROBATIO_APPLY_SECRET"]; leaked {
		t.Fatalf("secret env var leaked to replay child: PROBATIO_APPLY_SECRET=%q", v)
	}
	if got := gotEnv["TZ"]; got != "UTC" {
		t.Fatalf("expected TZ=UTC in replay child, got %q", got)
	}

	var allowed map[string]bool
	if runtime.GOOS == "windows" {
		allowed = map[string]bool{
			"PATH":       true,
			"SYSTEMROOT": true,
			"WINDIR":     true,
			"COMSPEC":    true,
			"PATHEXT":    true,
			"TEMP":       true,
			"TMP":        true,
			"TZ":         true,
		}
		if gotEnv["TEMP"] == "" || gotEnv["TMP"] == "" || gotEnv["TEMP"] != gotEnv["TMP"] {
			t.Fatalf("expected matching non-empty TEMP/TMP in replay child, got TEMP=%q TMP=%q", gotEnv["TEMP"], gotEnv["TMP"])
		}
	} else {
		allowed = map[string]bool{
			"PATH":   true,
			"TMPDIR": true,
			"HOME":   true,
			"TZ":     true,
			"LC_ALL": true,
		}
		if gotEnv["LC_ALL"] != "C" {
			t.Fatalf("expected LC_ALL=C in replay child, got %q", gotEnv["LC_ALL"])
		}
		if gotEnv["HOME"] == "" || gotEnv["HOME"] == parentHome {
			t.Fatalf("expected isolated HOME in replay child, got %q (parent %q)", gotEnv["HOME"], parentHome)
		}
		if gotEnv["TMPDIR"] == "" || gotEnv["TMPDIR"] != gotEnv["HOME"] {
			t.Fatalf("expected TMPDIR matching isolated HOME, got TMPDIR=%q HOME=%q", gotEnv["TMPDIR"], gotEnv["HOME"])
		}
	}
	for k, v := range gotEnv {
		if !allowed[k] {
			t.Fatalf("unexpected inherited env var in replay child: %s=%q", k, v)
		}
	}
}
