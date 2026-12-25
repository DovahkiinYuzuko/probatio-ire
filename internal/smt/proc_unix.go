//go:build unix

package smt

import (
	"context"
	"fmt"
	"io"
	"os/exec"
	"syscall"
	"time"
)

type managedPipeProc struct {
	PID    int
	Stdin  io.WriteCloser
	Stdout io.ReadCloser
	Wait   func() error
	Kill   func()
}

func setSolverProcAttr(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
}

func killProcessTree(cmd *exec.Cmd) {
	if cmd == nil || cmd.Process == nil {
		return
	}
	pid := cmd.Process.Pid
	if pid > 0 {
		_ = syscall.Kill(-pid, syscall.SIGKILL)
	}
	_ = cmd.Process.Kill()
}

func startManagedPipeProcess(bin string, args []string, dir string, stderr io.Writer) (*managedPipeProc, error) {
	cmd := exec.Command(bin, args...)
	cmd.Dir = dir
	cmd.WaitDelay = time.Second
	setSolverProcAttr(cmd)
	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		_ = stdinPipe.Close()
		return nil, err
	}
	cmd.Stderr = stderr
	if err := cmd.Start(); err != nil {
		_ = stdinPipe.Close()
		_ = stdoutPipe.Close()
		return nil, err
	}
	return &managedPipeProc{
		PID:    cmd.Process.Pid,
		Stdin:  stdinPipe,
		Stdout: stdoutPipe,
		Wait:   cmd.Wait,
		Kill:   func() { killProcessTree(cmd) },
	}, nil
}

func runManagedProcess(ctx context.Context, bin string, args []string, dir string, stdin io.Reader, stdout, stderr io.Writer) error {
	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Dir = dir
	cmd.Stdin = stdin
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	cmd.WaitDelay = 2 * time.Second
	setSolverProcAttr(cmd)
	cmd.Cancel = func() error {
		killProcessTree(cmd)
		return nil
	}
	return cmd.Run()
}

func solverProcessGone(pid int) error {
	err := syscall.Kill(pid, 0)
	if err == syscall.ESRCH {
		return nil
	}
	if err == nil {
		return fmt.Errorf("process %d is still alive", pid)
	}
	return err
}
