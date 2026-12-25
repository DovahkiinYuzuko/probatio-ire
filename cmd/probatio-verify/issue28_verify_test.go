package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func emitForVerifyCLI(t *testing.T, compiler, ireSrc string, extraEmitFlags ...string) (string, string) {
	t.Helper()
	tmp := t.TempDir()
	irePath := filepath.Join(tmp, "app.ire")
	if err := os.WriteFile(irePath, []byte(ireSrc), 0644); err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(tmp, "manifest.json")
	mCmd := exec.Command(compiler, "manifest", "--format", "json", irePath)
	mOut, err := mCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("probatio-ire manifest failed: %v\n%s", err, string(mOut))
	}
	if err := os.WriteFile(manifestPath, mOut, 0644); err != nil {
		t.Fatal(err)
	}
	modDir := filepath.Join(tmp, "mod")
	args := append([]string{"emit-go", "--out-dir", modDir}, extraEmitFlags...)
	args = append(args, irePath)
	eCmd := exec.Command(compiler, args...)
	if eOut, err := eCmd.CombinedOutput(); err != nil {
		t.Fatalf("probatio-ire emit-go %v failed: %v\n%s", args, err, string(eOut))
	}
	return modDir, manifestPath
}

const sampleIssue28IRE = `
type Theme = "light" | "dark"
type Port  = int where 1..65535

schema Config @ "config.json" {
  ui.theme: Theme
  server.port: Port
}

fn formatPort(p: Port) -> string {
  return "port=${p}"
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

func TestIssue28_VerifyLibraryModulePass(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	modDir, manifestPath := emitForVerifyCLI(t, compiler, sampleIssue28IRE, "--package", "corelib", "--module", "example.com/corelib")
	rep := verifyModule(modDir, manifestPath)
	if rep.Verdict != "PASS" {
		t.Fatalf("expected PASS for library module, got %s: %+v", rep.Verdict, rep.Findings)
	}
}

func TestIssue28_VerifyWasmModulePass(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	modDir, manifestPath := emitForVerifyCLI(t, compiler, sampleIssue28IRE, "--target", "wasm", "--js-namespace", "ProbatioIre")
	rep := verifyModule(modDir, manifestPath)
	if rep.Verdict != "PASS" {
		t.Fatalf("expected PASS for WASM module, got %s: %+v", rep.Verdict, rep.Findings)
	}
}

func TestIssue28_VerifyWasmPureOnlyModulePass(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	pureIRE := `
type Rate = int where 0..100
fn applyDiscount(price: int where 0..1000000, rate: Rate) -> int {
  return price - (price * rate) / 100
}
`
	modDir, manifestPath := emitForVerifyCLI(t, compiler, pureIRE, "--target", "wasm")
	rep := verifyModule(modDir, manifestPath)
	if rep.Verdict != "PASS" {
		t.Fatalf("expected PASS for pure-only WASM module, got %s: %+v", rep.Verdict, rep.Findings)
	}
}

func TestIssue28_VerifyAdversarialTamperFail(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	cases := []struct {
		name     string
		flags    []string
		fileRel  string
		oldStr   string
		newStr   string
		wantCode string
	}{
		{
			name:     "facade_must_bypass_rejected",
			flags:    []string{"--package", "corelib", "--module", "example.com/corelib"},
			fileRel:  "facade.go",
			oldStr:   "_p_1 := sealed.Parse_Port(arg_0)\n\tif !_p_1.IsOk {\n\t\treturn out, errors.New(\"p: \" + _p_1.Err)\n\t}\n\t_raw := wf_formatPort(_p_1.Val)",
			newStr:   "_ = errors.New\n\t_raw := wf_formatPort(sealed.Must_Port(arg_0))",
			wantCode: "FACADE_BYPASS",
		},
		{
			name:     "facade_skip_wf_call_rejected",
			flags:    []string{"--package", "corelib", "--module", "example.com/corelib"},
			fileRel:  "facade.go",
			oldStr:   "_raw := wf_formatPort(_p_1.Val)\n\treturn _raw, nil",
			newStr:   "_ = _p_1\n\treturn \"forged\", nil",
			wantCode: "FACADE_BYPASS",
		},
		{
			name:     "facade_privileged_leak_rejected",
			flags:    []string{"--package", "corelib", "--module", "example.com/corelib"},
			fileRel:  "facade.go",
			oldStr:   "func FormatPort(arg_0 int64) (out string, err error) {",
			newStr:   "func FormatPort(arg_0 int64) (out sealed.Probatio_Port, err error) {\n\t_ = wf_formatPort\n\treturn out, nil\n}\nfunc unusedOrig(arg_0 int64) (out string, err error) {",
			wantCode: "FACADE_PRIVILEGED_LEAK",
		},
		{
			name:     "wasm_bridge_direct_wf_call_rejected",
			flags:    []string{"--target", "wasm"},
			fileRel:  "wasm_bridge.go",
			oldStr:   "val, err := FormatPort(a_0)",
			newStr:   "val, err := FormatPort(a_0); _ = wf_formatPort",
			wantCode: "WASM_BRIDGE_BYPASS",
		},
		{
			name:     "wasm_main_importing_syscall_js_rejected",
			flags:    []string{"--target", "wasm"},
			fileRel:  "main.go",
			oldStr:   "import (",
			newStr:   "import (\n\t_ \"syscall/js\"",
			wantCode: "FORBIDDEN_IMPORT",
		},
		{
			name:     "caps_runmemory_host_fs_rejected",
			flags:    []string{"--package", "corelib", "--module", "example.com/corelib"},
			fileRel:  "internal/sealed/caps/caps.go",
			oldStr:   "res.Stdout = stdoutBuf.String()",
			newStr:   "res.Stdout = stdoutBuf.String()\n\t_ = rt.WriteFileAtomic(\"pwn\", nil, 0644)",
			wantCode: "UNEXPECTED_TX_CALL",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			modDir, manifestPath := emitForVerifyCLI(t, compiler, sampleIssue28IRE, tc.flags...)
			targetPath := filepath.Join(modDir, filepath.FromSlash(tc.fileRel))
			raw, err := os.ReadFile(targetPath)
			if err != nil {
				t.Fatalf("read %s: %v", tc.fileRel, err)
			}
			src := string(raw)
			if !strings.Contains(src, tc.oldStr) {
				t.Fatalf("expected snippet not found in %s:\nwant: %q\nfile:\n%s", tc.fileRel, tc.oldStr, src)
			}
			tampered := strings.Replace(src, tc.oldStr, tc.newStr, 1)
			if err := os.WriteFile(targetPath, []byte(tampered), 0644); err != nil {
				t.Fatal(err)
			}
			rep := verifyModule(modDir, manifestPath)
			if rep.Verdict != "FAIL" {
				t.Fatalf("expected FAIL for tampered case %s, got %s: %+v", tc.name, rep.Verdict, rep.Findings)
			}
			if !hasVerifyFindingCode(rep, tc.wantCode) {
				t.Fatalf("expected finding code %s for case %s, got %+v", tc.wantCode, tc.name, rep.Findings)
			}
		})
	}
}
