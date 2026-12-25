package smt

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"probatio-ire/internal/testutil"
)

var (
	sharedZ3Mu   sync.Mutex
	sharedZ3Path string
	sharedZ3Pool *SolverPool
)

func TestMain(m *testing.M) {
	maybeRunMockSolverMain()
	code := m.Run()
	sharedZ3Mu.Lock()
	pool := sharedZ3Pool
	sharedZ3Pool = nil
	sharedZ3Mu.Unlock()
	if pool != nil {
		pool.Close()
	}
	os.Exit(code)
}

// testZ3Context returns a context carrying a package-shared SolverPool for the
// real z3 binary so tests reuse warm solver sessions via (reset) instead of
// spawning and tearing down a fresh z3 process per call. Do NOT use this for
// mock solvers, intentional crash tests, or timeout/cancel tests.
func testZ3Context(t testing.TB) context.Context {
	t.Helper()
	z3, err := testutil.FindZ3()
	if err != nil || z3 == "" {
		return context.Background()
	}
	sharedZ3Mu.Lock()
	if sharedZ3Pool == nil || sharedZ3Path != z3 {
		if sharedZ3Pool != nil {
			sharedZ3Pool.Close()
		}
		maxSize := runtime.GOMAXPROCS(0)
		if maxSize < 2 {
			maxSize = 2
		}
		sharedZ3Path = z3
		sharedZ3Pool = NewSolverPool(z3, maxSize)
	}
	pool := sharedZ3Pool
	sharedZ3Mu.Unlock()
	return WithSolverPool(context.Background(), pool)
}

const mockRoleDirPrefix = "smtmock-"

type mockSolverConfig struct {
	Role string            `json:"role"`
	Args map[string]string `json:"args,omitempty"`
}

// installLinkedMockSolver creates a hard link to the current test executable
// inside a uniquely named role directory and writes mock_config.json beside it.
// This eliminates repeated `go build` calls and multi-MB executable copies on Windows
// while remaining completely thread-safe (no process env mutation).
func installLinkedMockSolver(t testing.TB, parentDir, role, baseName string, args map[string]string) string {
	t.Helper()
	if parentDir == "" {
		parentDir = t.TempDir()
	}
	roleDir := filepath.Join(parentDir, mockRoleDirPrefix+role)
	if err := os.MkdirAll(roleDir, 0o755); err != nil {
		t.Fatalf("mkdir mock dir %s: %v", roleDir, err)
	}
	cfgBytes, err := json.Marshal(mockSolverConfig{Role: role, Args: args})
	if err != nil {
		t.Fatalf("marshal mock config: %v", err)
	}
	if err := os.WriteFile(filepath.Join(roleDir, "mock_config.json"), cfgBytes, 0o600); err != nil {
		t.Fatalf("write mock config: %v", err)
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	name := baseName
	if runtime.GOOS == "windows" && !strings.HasSuffix(strings.ToLower(name), ".exe") {
		name += ".exe"
	}
	binPath := filepath.Join(roleDir, name)
	_ = os.Remove(binPath)
	if err := os.Link(exe, binPath); err != nil {
		data, rerr := os.ReadFile(exe)
		if rerr != nil {
			t.Fatalf("read test executable: %v", rerr)
		}
		if werr := os.WriteFile(binPath, data, 0o755); werr != nil {
			t.Fatalf("copy mock executable: %v", werr)
		}
	}
	return binPath
}

func loadMockSolverConfig() (*mockSolverConfig, bool) {
	candidates := []string{os.Args[0]}
	if exe, err := os.Executable(); err == nil && exe != os.Args[0] {
		candidates = append(candidates, exe)
	}
	for _, c := range candidates {
		dir := filepath.Dir(c)
		if !strings.HasPrefix(filepath.Base(dir), mockRoleDirPrefix) {
			continue
		}
		raw, err := os.ReadFile(filepath.Join(dir, "mock_config.json"))
		if err != nil {
			continue
		}
		var cfg mockSolverConfig
		if err := json.Unmarshal(raw, &cfg); err != nil {
			continue
		}
		return &cfg, true
	}
	return nil, false
}

func maybeRunMockSolverMain() {
	cfg, ok := loadMockSolverConfig()
	if !ok {
		return
	}
	a := cfg.Args
	isVersion := len(os.Args) > 1 && (os.Args[1] == "--version" || os.Args[1] == "-version")

	switch cfg.Role {
	case "sample-mock":
		if isVersion {
			os.Exit(0)
		}
		inBytes, _ := io.ReadAll(os.Stdin)
		in := string(inBytes)
		if f, err := os.OpenFile(a["log"], os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644); err == nil {
			_, _ = f.WriteString("CALL\n")
			_ = f.Close()
		}
		if strings.Contains(in, "(get-value") {
			optIdx := strings.Index(in, "(set-option :produce-models true)")
			logicIdx := strings.Index(in, "(set-logic ")
			if optIdx < 0 || logicIdx < 0 || optIdx > logicIdx {
				fmt.Println(`(error "set-option must precede set-logic")`)
				os.Exit(0)
			}
			fmt.Println("sat")
			fmt.Println(`((v "\u{d800}"))`)
			os.Exit(0)
		}
		fmt.Println("sat")
		os.Exit(0)

	case "inc-gv-err":
		if isVersion {
			fmt.Println("Z3 mock 9.9.9")
			os.Exit(0)
		}
		sc := bufio.NewScanner(os.Stdin)
		for sc.Scan() {
			ln := strings.TrimSpace(sc.Text())
			switch {
			case ln == "(check-sat)":
				fmt.Println("sat")
			case strings.HasPrefix(ln, "(get-value"):
				fmt.Println(`(error "model is not available")`)
			case ln == "(exit)":
				os.Exit(0)
			}
		}
		os.Exit(0)

	case "oneshot-err":
		if isVersion {
			os.Exit(0)
		}
		b, _ := io.ReadAll(os.Stdin)
		if strings.Contains(string(b), "(get-value") {
			fmt.Println("sat")
			fmt.Println(`(error "no model")`)
			os.Exit(0)
		}
		fmt.Println("sat")
		os.Exit(0)

	case "oneshot-wrapper":
		cmd := exec.Command(a["z3"], os.Args[1:]...)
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
		os.Exit(0)

	case "crash-z3":
		if isVersion {
			fmt.Println("Z3 fake crash")
			os.Exit(0)
		}
		countFile := a["log"]
		f, err := os.OpenFile(countFile, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
		if err != nil {
			os.Exit(2)
		}
		_, _ = f.WriteString("spawn\n")
		_ = f.Close()
		raw, err := os.ReadFile(countFile)
		if err != nil {
			os.Exit(2)
		}
		n := len(strings.Split(strings.TrimSpace(string(raw)), "\n"))
		checks := 0
		sc := bufio.NewScanner(os.Stdin)
		for sc.Scan() {
			line := sc.Text()
			if line == "(check-sat)" {
				checks++
				if n == 1 && checks == 1 {
					fmt.Println("unsat")
				} else if n == 1 && checks == 2 {
					os.Exit(1)
				} else {
					fmt.Println("unsat")
				}
			} else if line == "(exit)" {
				os.Exit(0)
			}
		}
		os.Exit(0)

	case "mock-oneshot":
		if isVersion {
			os.Exit(0)
		}
		_, _ = io.Copy(io.Discard, os.Stdin)
		fmt.Println("unsat")
		os.Exit(0)

	case "hang-z3":
		if isVersion {
			fmt.Println("Z3 fake hang")
			os.Exit(0)
		}
		pidFile := a["pid"]
		tmpFile := pidFile + ".tmp"
		_ = os.WriteFile(tmpFile, []byte(strconv.Itoa(os.Getpid())+"\n"), 0o644)
		_ = os.Rename(tmpFile, pidFile)
		time.Sleep(30 * time.Second)
		os.Exit(0)

	case "slow-mock":
		if isVersion {
			os.Exit(0)
		}
		_, _ = io.Copy(io.Discard, os.Stdin)
		activeDir := a["active"]
		maxFile := a["max"]
		lockDir := a["lock"]
		me := filepath.Join(activeDir, strconv.Itoa(os.Getpid()))
		_ = os.WriteFile(me, nil, 0o644)
		for os.Mkdir(lockDir, 0o755) != nil {
			time.Sleep(time.Millisecond)
		}
		entries, _ := os.ReadDir(activeDir)
		cur := len(entries)
		prevRaw, _ := os.ReadFile(maxFile)
		prev, _ := strconv.Atoi(strings.TrimSpace(string(prevRaw)))
		if cur > prev {
			_ = os.WriteFile(maxFile, []byte(strconv.Itoa(cur)+"\n"), 0o644)
		}
		_ = os.Remove(lockDir)
		time.Sleep(80 * time.Millisecond)
		_ = os.Remove(me)
		fmt.Println("unsat")
		os.Exit(0)

	case "reset-counting-z3":
		if isVersion {
			_, _ = os.Stdout.WriteString("Z3 version 4.13.0 - fake\n")
			os.Exit(0)
		}
		logPath := a["log"]
		appendLog := func(line string) {
			f, err := os.OpenFile(logPath, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o600)
			if err != nil {
				return
			}
			_, _ = f.WriteString(line + "\n")
			_ = f.Close()
		}
		appendLog("SPAWN")
		sc := bufio.NewScanner(os.Stdin)
		for sc.Scan() {
			line := strings.TrimSpace(sc.Text())
			switch {
			case line == "(reset)":
				appendLog("RESET")
			case strings.HasPrefix(line, "(echo"):
				appendLog("FORBIDDEN_ECHO")
				_, _ = os.Stdout.WriteString("(error \"echo forbidden\")\n")
			case line == "(check-sat)":
				_, _ = os.Stdout.WriteString("unsat\n")
			case line == "(exit)":
				os.Exit(0)
			}
		}
		os.Exit(0)
	}
}
