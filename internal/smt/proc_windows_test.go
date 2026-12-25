//go:build windows

package smt

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"testing"
	"time"
)

func TestWindowsManagedProcessHelper(t *testing.T) {
	switch os.Getenv("PROBATIO_JOB_TEST_ROLE") {
	case "grandchild":
		time.Sleep(30 * time.Second)
	case "parent":
		exe, err := os.Executable()
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		cmd := exec.Command(exe, "-test.run=^TestWindowsManagedProcessHelper$")
		cmd.Env = append(os.Environ(), "PROBATIO_JOB_TEST_ROLE=grandchild")
		if err := cmd.Start(); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(3)
		}
		fmt.Printf("GRANDCHILD_PID=%d\n", cmd.Process.Pid)
		_ = os.Stdout.Sync()
		_ = cmd.Wait()
	}
}

func TestWindowsAtomicJobKillsGrandchildOnCancel(t *testing.T) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	t.Setenv("PROBATIO_JOB_TEST_ROLE", "parent")

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	stdout := &lockedCapBuffer{max: 64 * 1024}
	stderr := &lockedCapBuffer{max: 64 * 1024}
	done := make(chan error, 1)
	go func() {
		done <- runManagedProcess(ctx, exe, []string{"-test.run=^TestWindowsManagedProcessHelper$"}, "", strings.NewReader(""), stdout, stderr)
	}()

	var grandchildPID int
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		for _, line := range strings.Split(stdout.String(), "\n") {
			if strings.HasPrefix(line, "GRANDCHILD_PID=") {
				pidStr := strings.TrimSpace(strings.TrimPrefix(line, "GRANDCHILD_PID="))
				pid, perr := strconv.Atoi(pidStr)
				if perr != nil || pid <= 0 {
					t.Fatalf("invalid GRANDCHILD_PID %q: %v", pidStr, perr)
				}
				grandchildPID = pid
				break
			}
		}
		if grandchildPID > 0 {
			break
		}
		select {
		case err := <-done:
			t.Fatalf("parent exited early before spawning grandchild: err=%v stdout=%q stderr=%q", err, stdout.String(), stderr.String())
		default:
		}
		time.Sleep(25 * time.Millisecond)
	}
	if grandchildPID == 0 {
		cancel()
		t.Fatalf("timed out waiting for GRANDCHILD_PID; stdout=%q stderr=%q", stdout.String(), stderr.String())
	}

	cancel()
	select {
	case err := <-done:
		if err == nil {
			t.Fatalf("expected cancel error from runManagedProcess, got nil")
		}
	case <-time.After(5 * time.Second):
		t.Fatalf("runManagedProcess did not terminate promptly after cancel")
	}

	// Allow kernel a brief window to finish reaping terminated job members.
	reapDeadline := time.Now().Add(2 * time.Second)
	var goneErr error
	for time.Now().Before(reapDeadline) {
		goneErr = solverProcessGone(grandchildPID)
		if goneErr == nil {
			return
		}
		time.Sleep(25 * time.Millisecond)
	}
	t.Fatalf("grandchild process %d survived Job Object termination: %v", grandchildPID, goneErr)
}
