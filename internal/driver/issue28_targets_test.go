package driver_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/codegen"
	"probatio-ire/internal/driver"
)

func TestIssue28_GoLibraryExternalImport(t *testing.T) {
	tmp := t.TempDir()
	ireSrc := `
type Theme = "light" | "dark"
type Port  = int where 1..65535

struct Endpoint {
  host: string
  port: Port
}

schema Config @ "config.json" {
  ui.theme: Theme
  server.port: Port
}

fn formatPort(p: Port) -> string {
  return "port=${p}"
}

fn describeEndpoint(ep: Endpoint) -> string {
  return "${ep.host}:${ep.port}"
}

fn safeDivide(a: int, b: int) -> Result<int, Error> {
  if b == 0 {
    return Err(error("zero divisor"))
  }
  return Ok(a / b)
}

entry flow main() -> Result<Unit, Error>
  read Config.ui.theme, Config.server.port
  write Config.ui.theme
{
  let p = Config.server.port.get()?
  print(formatPort(p))
  emit Config.ui.theme.set("dark")
  return Ok(unit())
}
`
	irePath := filepath.Join(tmp, "app.ire")
	if err := os.WriteFile(irePath, []byte(ireSrc), 0644); err != nil {
		t.Fatal(err)
	}

	libDir := filepath.Join(tmp, "corelib")
	ds := driver.EmitGoDirWithOptions(irePath, libDir, driver.CompileOptions{
		PackageName: "corelib",
		ModulePath:  "example.com/corelib",
	})
	if len(ds) > 0 {
		t.Fatalf("EmitGoDirWithOptions failed: %+v", ds)
	}

	// Verify generated module layout has corelib.go and facade.go (and no main.go).
	if _, err := os.Stat(filepath.Join(libDir, "main.go")); !os.IsNotExist(err) {
		t.Fatalf("expected no main.go in library output, got err=%v", err)
	}
	for _, want := range []string{"go.mod", "corelib.go", "facade.go"} {
		if _, err := os.Stat(filepath.Join(libDir, want)); err != nil {
			t.Fatalf("missing generated library file %s: %v", want, err)
		}
	}

	// Build and run an external consumer Go module importing example.com/corelib.
	consumerDir := filepath.Join(tmp, "consumer")
	if err := os.MkdirAll(consumerDir, 0755); err != nil {
		t.Fatal(err)
	}
	consumerGoMod := "module example.com/consumer\n\ngo 1.27\n\nrequire example.com/corelib v0.0.0\n\nreplace example.com/corelib => " + filepath.ToSlash(libDir) + "\n"
	if err := os.WriteFile(filepath.Join(consumerDir, "go.mod"), []byte(consumerGoMod), 0644); err != nil {
		t.Fatal(err)
	}
	consumerTest := `package consumer

import (
	"encoding/json"
	"os"
	"strings"
	"testing"

	"example.com/corelib"
)

func TestConsumer(t *testing.T) {
	got, err := corelib.FormatPort(8080)
	if err != nil {
		t.Fatalf("FormatPort(8080) unexpected error: %v", err)
	}
	if got != "port=8080" {
		t.Fatalf("FormatPort(8080) = %q, want port=8080", got)
	}
	if _, err := corelib.FormatPort(0); err == nil {
		t.Fatalf("FormatPort(0) expected range error, got nil")
	}
	if _, err := corelib.FormatPort(70000); err == nil {
		t.Fatalf("FormatPort(70000) expected range error, got nil")
	}

	epStr, err := corelib.DescribeEndpoint(corelib.Endpoint{Host: "localhost", Port: 443})
	if err != nil || epStr != "localhost:443" {
		t.Fatalf("DescribeEndpoint got (%q, %v)", epStr, err)
	}
	if _, err := corelib.DescribeEndpoint(corelib.Endpoint{Host: "localhost", Port: -5}); err == nil {
		t.Fatalf("DescribeEndpoint with invalid port expected error")
	}

	q, err := corelib.SafeDivide(42, 6)
	if err != nil || q != 7 {
		t.Fatalf("SafeDivide(42,6) = (%d, %v)", q, err)
	}
	if _, err := corelib.SafeDivide(10, 0); err == nil || !strings.Contains(err.Error(), "zero divisor") {
		t.Fatalf("SafeDivide(10,0) expected zero divisor error, got %v", err)
	}

	res, err := corelib.Run(corelib.RunOptions{
		Files: map[string][]byte{
			"config.json": []byte(` + "`" + `{"ui":{"theme":"light"},"server":{"port":8080}}` + "`" + `),
		},
		TraceEnabled: true,
	})
	if err != nil {
		t.Fatalf("Run() failed: %v", err)
	}
	if strings.TrimSpace(res.Stdout) != "port=8080" {
		t.Fatalf("Run() stdout = %q, want port=8080", res.Stdout)
	}
	var plan struct {
		DryRun bool ` + "`" + `json:"dry_run"` + "`" + `
		Count  int  ` + "`" + `json:"count"` + "`" + `
		Plan   []struct {
			Key     string ` + "`" + `json:"key"` + "`" + `
			OldJSON string ` + "`" + `json:"old"` + "`" + `
			NewJSON string ` + "`" + `json:"new"` + "`" + `
		} ` + "`" + `json:"plan"` + "`" + `
	}
	if err := json.Unmarshal(res.PlanJSON, &plan); err != nil {
		t.Fatalf("unmarshal plan JSON: %v\n%s", err, string(res.PlanJSON))
	}
	if !plan.DryRun || plan.Count != 1 || len(plan.Plan) != 1 || plan.Plan[0].Key != "ui.theme" || plan.Plan[0].OldJSON != "\"light\"" || plan.Plan[0].NewJSON != "\"dark\"" {
		t.Fatalf("unexpected plan: %+v", plan)
	}
	if len(res.TraceJSON) == 0 {
		t.Fatalf("expected non-empty TraceJSON")
	}
	if _, err := os.Stat("config.json"); !os.IsNotExist(err) {
		t.Fatalf("in-memory Run must not create config.json on disk")
	}
}
`
	if err := os.WriteFile(filepath.Join(consumerDir, "consumer_test.go"), []byte(consumerTest), 0644); err != nil {
		t.Fatal(err)
	}

	cmd := exec.Command("go", "test", "-v", "./...")
	cmd.Dir = consumerDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("external consumer go test failed: %v\n%s", err, string(out))
	}
}

func TestIssue28_WasmBuildAndNodeExecution(t *testing.T) {
	nodePath, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not installed; skipping Node.js WASM execution test")
	}

	tmp := t.TempDir()
	ireSrc := `
type Rate = int where 0..100
type Theme = "light" | "dark"

schema Config @ "config.json" {
  ui.theme: Theme
}

fn applyDiscount(price: int where 0..1000000, rate: Rate) -> int {
  return price - (price * rate) / 100
}

entry flow main() -> Result<Unit, Error>
  read Config.ui.theme
  write Config.ui.theme
{
  let cur = Config.ui.theme.get()?
  print("was:" + cur)
  emit Config.ui.theme.set("dark")
  return Ok(unit())
}
`
	irePath := filepath.Join(tmp, "wasm_app.ire")
	if err := os.WriteFile(irePath, []byte(ireSrc), 0644); err != nil {
		t.Fatal(err)
	}

	wasmDir := filepath.Join(tmp, "dist")
	outWasm := filepath.Join(wasmDir, "core.wasm")
	ds := driver.BuildWithOptions(irePath, outWasm, driver.CompileOptions{
		Target:      codegen.TargetWASM,
		JSNamespace: "MyProbatioCore",
	})
	if len(ds) > 0 {
		t.Fatalf("BuildWithOptions(wasm) failed: %+v", ds)
	}
	if _, err := os.Stat(outWasm); err != nil {
		t.Fatalf("missing core.wasm: %v", err)
	}
	if _, err := os.Stat(filepath.Join(wasmDir, "wasm_exec.js")); err != nil {
		t.Fatalf("missing wasm_exec.js: %v", err)
	}

	runnerJS := `
const fs = require('fs');
const path = require('path');
require(path.join(__dirname, 'wasm_exec.js'));

(async () => {
  const go = new Go();
  const wasmBytes = fs.readFileSync(path.join(__dirname, 'core.wasm'));
  const { instance } = await WebAssembly.instantiate(wasmBytes, go.importObject);
  go.run(instance); // runs until select{}

  const api = globalThis.MyProbatioCore;
  if (!api || !api.ready) {
    throw new Error('MyProbatioCore not ready');
  }
  const okRes = api.applyDiscount(1000, 15);
  const badRes = api.applyDiscount(1000, 150);
  const runRes = api.run({
    files: { 'config.json': JSON.stringify({ ui: { theme: 'light' } }) },
    traceEnabled: true
  });
  console.log(JSON.stringify({ okRes, badRes, runRes, functions: api.functions, hasMain: api.hasMain }));
  process.exit(0);
})().catch((e) => {
  console.error(e);
  process.exit(1);
});
`
	runnerPath := filepath.Join(wasmDir, "run.js")
	if err := os.WriteFile(runnerPath, []byte(runnerJS), 0644); err != nil {
		t.Fatal(err)
	}

	cmd := exec.Command(nodePath, runnerPath)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("node WASM execution failed: %v\n%s", err, string(out))
	}

	var parsed struct {
		OkRes struct {
			Ok    bool  `json:"ok"`
			Value int64 `json:"value"`
		} `json:"okRes"`
		BadRes struct {
			Ok    bool   `json:"ok"`
			Error string `json:"error"`
		} `json:"badRes"`
		RunRes struct {
			Ok     bool   `json:"ok"`
			Stdout string `json:"stdout"`
			Plan   struct {
				Count int `json:"count"`
			} `json:"plan"`
		} `json:"runRes"`
		Functions []string `json:"functions"`
		HasMain   bool     `json:"hasMain"`
	}
	if err := json.Unmarshal(out, &parsed); err != nil {
		t.Fatalf("failed to parse node JSON output: %v\nraw: %s", err, string(out))
	}
	if !parsed.OkRes.Ok || parsed.OkRes.Value != 850 {
		t.Fatalf("okRes = %+v, want {Ok:true Value:850}", parsed.OkRes)
	}
	if parsed.BadRes.Ok || parsed.BadRes.Error == "" {
		t.Fatalf("badRes = %+v, want error for out-of-range Rate", parsed.BadRes)
	}
	if !parsed.RunRes.Ok || strings.TrimSpace(parsed.RunRes.Stdout) != "was:light" || parsed.RunRes.Plan.Count != 1 {
		t.Fatalf("runRes = %+v, want Ok=true Stdout=was:light Plan.Count=1", parsed.RunRes)
	}
	if !parsed.HasMain || len(parsed.Functions) != 1 || parsed.Functions[0] != "applyDiscount" {
		t.Fatalf("metadata mismatch: hasMain=%v functions=%v", parsed.HasMain, parsed.Functions)
	}
}

func TestIssue28_WasmPureFnOnlyWithoutMainFlow(t *testing.T) {
	nodePath, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not installed; skipping Node.js WASM pure-fn execution test")
	}

	tmp := t.TempDir()
	ireSrc := `
type Percent = int where 0..100

fn computeFee(amount: int where 0..100000, pct: Percent) -> int {
  return (amount * pct) / 100
}
`
	irePath := filepath.Join(tmp, "pure.ire")
	if err := os.WriteFile(irePath, []byte(ireSrc), 0644); err != nil {
		t.Fatal(err)
	}

	wasmDir := filepath.Join(tmp, "dist_pure")
	outWasm := filepath.Join(wasmDir, "pure.wasm")
	ds := driver.BuildWithOptions(irePath, outWasm, driver.CompileOptions{
		Target: codegen.TargetWASM,
	})
	if len(ds) > 0 {
		t.Fatalf("BuildWithOptions(wasm pure-only) failed: %+v", ds)
	}

	runnerJS := `
const fs = require('fs');
const path = require('path');
require(path.join(__dirname, 'wasm_exec.js'));

(async () => {
  const go = new Go();
  const { instance } = await WebAssembly.instantiate(fs.readFileSync(path.join(__dirname, 'pure.wasm')), go.importObject);
  go.run(instance);
  const r = globalThis.ProbatioIre.computeFee(2500, 10);
  console.log(JSON.stringify({ r, hasMain: globalThis.ProbatioIre.hasMain }));
  process.exit(0);
})().catch((e) => {
  console.error(e);
  process.exit(1);
});
`
	runnerPath := filepath.Join(wasmDir, "run_pure.js")
	if err := os.WriteFile(runnerPath, []byte(runnerJS), 0644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(nodePath, runnerPath).CombinedOutput()
	if err != nil {
		t.Fatalf("node pure WASM execution failed: %v\n%s", err, string(out))
	}
	if !strings.Contains(string(out), `"value":250`) || !strings.Contains(string(out), `"hasMain":false`) {
		t.Fatalf("unexpected pure WASM output: %s", string(out))
	}
}
