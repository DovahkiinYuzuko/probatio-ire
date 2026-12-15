package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

func captureCLI(t *testing.T, args ...string) (int, string, string) {
	t.Helper()
	oldOut, oldErr := os.Stdout, os.Stderr
	rOut, wOut, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	rErr, wErr, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	os.Stdout, os.Stderr = wOut, wErr
	var bOut, bErr bytes.Buffer
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		_, _ = io.Copy(&bOut, rOut)
	}()
	go func() {
		defer wg.Done()
		_, _ = io.Copy(&bErr, rErr)
	}()
	code := runCLI(args)
	_ = wOut.Close()
	_ = wErr.Close()
	os.Stdout, os.Stderr = oldOut, oldErr
	wg.Wait()
	_ = rOut.Close()
	_ = rErr.Close()
	return code, bOut.String(), bErr.String()
}

func TestCLIAgentToolsAndCheckCall(t *testing.T) {
	exampleDir := filepath.Join("..", "..", "examples", "release_gate")

	code, out, stderr := captureCLI(t, "agent-tools", "--json", exampleDir)
	if code != 0 {
		t.Fatalf("agent-tools failed (%d): %s", code, stderr)
	}
	var proj struct {
		AvailableTools []struct {
			Name string `json:"name"`
		} `json:"available_tools"`
		BlockedTools []struct {
			Name         string `json:"name"`
			Reachable    bool   `json:"reachable"`
			ShortestPath []struct {
				Flow string `json:"flow"`
			} `json:"shortest_path"`
		} `json:"blocked_tools"`
	}
	if err := json.Unmarshal([]byte(out), &proj); err != nil {
		t.Fatalf("invalid json: %v\n%s", err, out)
	}
	if len(proj.AvailableTools) == 0 || len(proj.BlockedTools) == 0 {
		t.Fatalf("expected both available and blocked tools, got %+v", proj)
	}

	blockedFlow := proj.BlockedTools[0].Name
	code, out, _ = captureCLI(t, "agent-tools", "--check-call", blockedFlow, "--json", exampleDir)
	if code != 1 {
		t.Fatalf("expected blocked flow %s to exit 1, got %d (%s)", blockedFlow, code, out)
	}
	if !strings.Contains(out, `"allowed": false`) {
		t.Fatalf("expected allowed=false, got: %s", out)
	}
}

func TestCLIAuditGapsJSON(t *testing.T) {
	exampleDir := filepath.Join("..", "..", "examples", "release_gate")
	code, out, stderr := captureCLI(t, "audit-gaps", "--json", exampleDir)
	if code != 0 {
		t.Fatalf("audit-gaps failed (%d): %s", code, stderr)
	}
	if !strings.Contains(out, `"boundaries"`) || !strings.Contains(out, `"summary"`) {
		t.Fatalf("unexpected audit-gaps output: %s", out)
	}
}

func TestCLIWitnessLifecycle(t *testing.T) {
	dir := t.TempDir()
	cfg := filepath.Join(dir, "flags.env")
	if err := os.WriteFile(cfg, []byte("# comment\r\nFREEZE=false\r\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	priv := filepath.Join(dir, "signer.priv.json")
	pub := filepath.Join(dir, "signer.pub.json")
	ticket := filepath.Join(dir, "approval.witness.json")
	ledger := filepath.Join(dir, "used.ledger.json")

	code, _, stderr := captureCLI(t, "witness", "keygen", "--priv-out", priv, "--pub-out", pub)
	if code != 0 {
		t.Fatalf("keygen failed (%d): %s", code, stderr)
	}

	code, _, stderr = captureCLI(t, "witness", "mint",
		"--key", priv,
		"--tag", "GateChecked",
		"--issuer", "alice",
		"--ttl", "1h",
		"--consumes",
		"--dir", dir,
		"--file", "flags.env",
		"--read-file", "Flags=flags.env",
		"--read", "Flags.FREEZE=false",
		"--proves", "Flags.FREEZE == false",
		"--out", ticket,
	)
	if code != 0 {
		t.Fatalf("mint failed (%d): %s", code, stderr)
	}

	code, out, stderr := captureCLI(t, "witness", "verify",
		"--pub", pub,
		"--dir", dir,
		"--ledger", ledger,
		"--consume",
		"--expect-tag", "GateChecked",
		"--json",
		ticket,
	)
	if code != 0 || !strings.Contains(out, `"consumed_now": true`) {
		t.Fatalf("first verify failed (%d): out=%s err=%s", code, out, stderr)
	}

	// Second consume attempt must be rejected as already used.
	code, out, _ = captureCLI(t, "witness", "verify",
		"--pub", pub,
		"--dir", dir,
		"--ledger", ledger,
		"--consume",
		ticket,
	)
	if code != 1 {
		t.Fatalf("expected replay verify to fail with 1, got %d: %s", code, out)
	}
}

func TestCLIValidateNonJSONFormats(t *testing.T) {
	dir := t.TempDir()
	src := `
schema EnvCfg @ "app.env" {
  PORT: int
  DEBUG: bool
}
schema TomlCfg @ "app.toml" {
  server.host: string
  server.port: int
}
schema YamlCfg @ "app.yaml" {
  service.name: string
  service.replicas: int
}
entry flow main() -> Result<Unit, Error> {
  return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.ire"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "app.env"), []byte("PORT=8080\r\nDEBUG=false\r\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "app.toml"), []byte("[server]\nhost = \"localhost\"\nport = 8080\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "app.yaml"), []byte("service:\n  name: demo\n  replicas: 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Chdir(dir); err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chdir(wd) }()

	code, out, stderr := captureCLI(t, "validate", ".")
	if code != 0 {
		t.Fatalf("validate non-json failed (%d): out=%s err=%s", code, out, stderr)
	}
}
