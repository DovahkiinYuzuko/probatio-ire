//go:build !unix && !windows

package smt

import "os/exec"

func setSolverProcAttr(_ *exec.Cmd) {}

func attachSolverJob(_ *exec.Cmd) func() {
	return func() {}
}

func killProcessTree(cmd *exec.Cmd) {
	if cmd == nil || cmd.Process == nil {
		return
	}
	_ = cmd.Process.Kill()
}

func solverProcessGone(_ int) error {
	return nil
}
