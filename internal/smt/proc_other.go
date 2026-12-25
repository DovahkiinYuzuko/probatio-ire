//go:build !unix && !windows

package smt

import (
	"context"
	"io"
	"os/exec"
	"time"
)

type managedPipeProc struct {
	PID    int
	Stdin  io.WriteCloser
	Stdout io.ReadCloser
	Wait   func() error
	Kill   func()
}

func killProcessTree(cmd *exec.Cmd) {
	if cmd == nil || cmd.Process == nil {
		return
	}
	_ = cmd.Process.Kill()
}

func startManagedPipeProcess(bin string, args []string, dir string, stderr io.Writer) (*managedPipeProc, error) {
	cmd := exec.Command(bin, args...)
	cmd.Dir = dir
	cmd.WaitDelay = time.Second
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
	cmd.Cancel = func() error {
		killProcessTree(cmd)
		return nil
	}
	return cmd.Run()
}

func solverProcessGone(_ int) error {
	return nil
}
