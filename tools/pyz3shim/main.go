package main

import (
	_ "embed"
	"errors"
	"fmt"
	"os"
	"os/exec"
)

//go:embed z3_shim.py
var shimScript string

func main() {
	args := append([]string{"-u", "-c", shimScript}, os.Args[1:]...)
	cmd := exec.Command("python", args...)
	cmd.Stdin = os.Stdin
	cmd.Stdout = os.Stdout
	cmd.Stderr = os.Stderr
	if err := cmd.Run(); err != nil {
		var ee *exec.ExitError
		if errors.As(err, &ee) {
			os.Exit(ee.ExitCode())
		}
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
