package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
)

func repoRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	return filepath.Clean(filepath.Join(wd, "..", ".."))
}

func exeName(base string) string {
	if runtime.GOOS == "windows" {
		return base + ".exe"
	}
	return base
}

var (
	sharedBinDir        string
	compilerOnce        sync.Once
	cachedCompilerBin   string
	cachedCompilerErr   error
	verifierOnce        sync.Once
	cachedVerifierBin   string
	cachedVerifierErr   error
	exampleCacheMu      sync.Mutex
	exampleCache        = make(map[string]*cachedExample)
	exampleCacheSeq     int
	purityLockCacheMu   sync.Mutex
	purityLockCache     = make(map[string]*cachedPurityLock)
	verifySubprocSem    = make(chan struct{}, 4)
)

type cachedPurityLock struct {
	once sync.Once
	data []byte
	err  error
}

func cachedScanPurity(t *testing.T, compiler, pkg string) string {
	t.Helper()
	key := compiler + "\x00" + pkg
	purityLockCacheMu.Lock()
	entry, ok := purityLockCache[key]
	if !ok {
		entry = &cachedPurityLock{}
		purityLockCache[key] = entry
	}
	purityLockCacheMu.Unlock()

	entry.once.Do(func() {
		verifySubprocSem <- struct{}{}
		defer func() { <-verifySubprocSem }()
		base := sharedBinDir
		if base == "" {
			var err error
			base, err = os.MkdirTemp("", "probatio-verify-purity-*")
			if err != nil {
				entry.err = err
				return
			}
		}
		safeName := strings.NewReplacer("/", "_", "\\", "_", ":", "_").Replace(pkg)
		outPath := filepath.Join(base, "purity-"+safeName+".lock.json")
		cmd := exec.Command(compiler, "scan-purity", "--pkg", pkg, "--out", outPath)
		if out, err := cmd.CombinedOutput(); err != nil {
			entry.err = fmt.Errorf("scan-purity %s: %v\n%s", pkg, err, out)
			return
		}
		raw, err := os.ReadFile(outPath)
		if err != nil {
			entry.err = fmt.Errorf("read cached purity lock %s: %v", pkg, err)
			return
		}
		entry.data = raw
	})
	if entry.err != nil {
		t.Fatal(entry.err)
	}
	dst := filepath.Join(t.TempDir(), strings.NewReplacer("/", "_", "\\", "_").Replace(pkg)+".lock.json")
	if err := os.WriteFile(dst, entry.data, 0o644); err != nil {
		t.Fatalf("write copied purity lock %s: %v", pkg, err)
	}
	return dst
}

type cachedExample struct {
	once          sync.Once
	modDir        string
	manifestBytes []byte
	err           error
}

func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "probatio-verify-bins-*")
	if err != nil {
		fmt.Fprintf(os.Stderr, "mkdtemp: %v\n", err)
		os.Exit(1)
	}
	sharedBinDir = dir
	code := m.Run()
	_ = os.RemoveAll(dir)
	os.Exit(code)
}

func buildCompiler(t *testing.T) string {
	t.Helper()
	compilerOnce.Do(func() {
		base := sharedBinDir
		if base == "" {
			var err error
			base, err = os.MkdirTemp("", "probatio-verify-compiler-*")
			if err != nil {
				cachedCompilerErr = err
				return
			}
		}
		bin := filepath.Join(base, exeName("probatio-ire"))
		cmd := exec.Command("go", "build", "-o", bin, "./cmd/probatio-ire")
		cmd.Dir = repoRoot(t)
		if out, err := cmd.CombinedOutput(); err != nil {
			cachedCompilerErr = fmt.Errorf("build probatio-ire: %v\n%s", err, out)
			return
		}
		cachedCompilerBin = bin
	})
	if cachedCompilerErr != nil {
		t.Fatal(cachedCompilerErr)
	}
	return cachedCompilerBin
}

func buildVerifier(t *testing.T) string {
	t.Helper()
	verifierOnce.Do(func() {
		base := sharedBinDir
		if base == "" {
			var err error
			base, err = os.MkdirTemp("", "probatio-verify-verifier-*")
			if err != nil {
				cachedVerifierErr = err
				return
			}
		}
		bin := filepath.Join(base, exeName("probatio-verify"))
		cmd := exec.Command("go", "build", "-o", bin, "./cmd/probatio-verify")
		cmd.Dir = repoRoot(t)
		if out, err := cmd.CombinedOutput(); err != nil {
			cachedVerifierErr = fmt.Errorf("build probatio-verify: %v\n%s", err, out)
			return
		}
		cachedVerifierBin = bin
	})
	if cachedVerifierErr != nil {
		t.Fatal(cachedVerifierErr)
	}
	return cachedVerifierBin
}

func copyDirTree(src, dst string) error {
	return filepath.WalkDir(src, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, p)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if d.IsDir() {
			return os.MkdirAll(target, 0755)
		}
		data, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		return os.WriteFile(target, data, 0644)
	})
}

func runEmitAndManifest(repo, compilerBin, target, modDir string) ([]byte, error) {
	verifySubprocSem <- struct{}{}
	defer func() { <-verifySubprocSem }()
	var (
		wg        sync.WaitGroup
		emitErr   error
		emitOut   []byte
		manifErr  error
		manifOut  []byte
	)
	wg.Add(2)
	go func() {
		defer wg.Done()
		cmd := exec.Command(compilerBin, "emit-go", target, "--out-dir", modDir)
		cmd.Dir = repo
		emitOut, emitErr = cmd.CombinedOutput()
	}()
	go func() {
		defer wg.Done()
		mcmd := exec.Command(compilerBin, "manifest", target, "--json")
		mcmd.Dir = repo
		manifOut, manifErr = mcmd.Output()
	}()
	wg.Wait()
	if emitErr != nil {
		return nil, fmt.Errorf("emit-go %s: %v\n%s", target, emitErr, emitOut)
	}
	if manifErr != nil {
		return nil, fmt.Errorf("manifest %s: %v", target, manifErr)
	}
	return manifOut, nil
}

func emitExample(t *testing.T, compilerBin, target string) (string, string) {
	t.Helper()
	tmp := t.TempDir()
	modDir := filepath.Join(tmp, "mod")
	manifestPath := filepath.Join(tmp, "manifest.json")
	repo := repoRoot(t)

	// Cache immutable repo-relative targets (e.g. examples/release_gate) across
	// tests and hand each test an independent writable copy.
	if !filepath.IsAbs(target) && sharedBinDir != "" {
		cacheKey := compilerBin + "\x00" + filepath.Clean(target)
		exampleCacheMu.Lock()
		ce, ok := exampleCache[cacheKey]
		if !ok {
			exampleCacheSeq++
			ce = &cachedExample{
				modDir: filepath.Join(sharedBinDir, fmt.Sprintf("example-%d", exampleCacheSeq)),
			}
			exampleCache[cacheKey] = ce
		}
		exampleCacheMu.Unlock()

		ce.once.Do(func() {
			ce.manifestBytes, ce.err = runEmitAndManifest(repo, compilerBin, target, ce.modDir)
		})
		if ce.err != nil {
			t.Fatal(ce.err)
		}
		if err := copyDirTree(ce.modDir, modDir); err != nil {
			t.Fatalf("copy cached example %s: %v", target, err)
		}
		if err := os.WriteFile(manifestPath, ce.manifestBytes, 0644); err != nil {
			t.Fatalf("write manifest: %v", err)
		}
		return modDir, manifestPath
	}

	mout, err := runEmitAndManifest(repo, compilerBin, target, modDir)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(manifestPath, mout, 0644); err != nil {
		t.Fatalf("write manifest: %v", err)
	}
	return modDir, manifestPath
}

func runVerifyJSON(t *testing.T, modDir, manifestPath string) (int, report) {
	t.Helper()
	verifySubprocSem <- struct{}{}
	defer func() { <-verifySubprocSem }()
	var stdout, stderr bytes.Buffer
	code := run([]string{"--json", modDir, manifestPath}, &stdout, &stderr)
	var rep report
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("decode verifier JSON (exit=%d, stderr=%q): %v\nstdout=%s", code, stderr.String(), err, stdout.String())
	}
	return code, rep
}

func hasFinding(rep report, severity, code string) bool {
	for _, f := range rep.Findings {
		if f.Severity == severity && f.Code == code {
			return true
		}
	}
	return false
}

func TestNoInternalImports(t *testing.T) {
	t.Parallel()
	cmd := exec.Command("go", "list", "-f", "{{range .Deps}}{{.}}\n{{end}}", "./cmd/probatio-verify")
	cmd.Dir = repoRoot(t)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list deps: %v\n%s", err, out)
	}
	for _, line := range strings.Split(string(out), "\n") {
		if strings.HasPrefix(strings.TrimSpace(line), "probatio-ire/internal/") {
			t.Fatalf("probatio-verify must not import internal packages, found %q", line)
		}
	}
}

func TestVerifyExamplesPassAndPolicyFormat(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	for _, ex := range []string{"examples/theme_app", "examples/release_gate"} {
		t.Run(ex, func(t *testing.T) {
			modDir, manifestPath := emitExample(t, compiler, ex)
			code, rep := runVerifyJSON(t, modDir, manifestPath)
			if code != exitPass || rep.Verdict != "PASS" {
				t.Fatalf("expected PASS (0), got verdict=%s exit=%d findings=%+v", rep.Verdict, code, rep.Findings)
			}
		})
	}

	pcmd := exec.Command(compiler, "manifest", "examples/release_gate", "--format", "policy")
	pcmd.Dir = repoRoot(t)
	pout, err := pcmd.CombinedOutput()
	if err != nil {
		t.Fatalf("manifest --format policy: %v\n%s", err, pout)
	}
	var pol struct {
		PolicyVersion         int                 `json:"policy_version"`
		AllowedFiles          []string            `json:"allowed_files"`
		AllowedExternPackages []string            `json:"allowed_extern_packages"`
		AllowedWrites         map[string][]string `json:"allowed_writes"`
	}
	if err := json.Unmarshal(pout, &pol); err != nil {
		t.Fatalf("decode policy: %v\n%s", err, pout)
	}
	if pol.PolicyVersion != 2 || len(pol.AllowedFiles) != 2 || len(pol.AllowedWrites["Service"]) == 0 {
		t.Fatalf("unexpected policy payload: %+v", pol)
	}
}

func TestVerifyRejectsTampering(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	t.Run("forged_sealed_literal", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		mainPath := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainPath)
		if err != nil {
			t.Fatal(err)
		}
		target := "func wf_writeAudit("
		idx := strings.Index(string(raw), target)
		if idx < 0 {
			t.Fatalf("missing %s", target)
		}
		brace := strings.Index(string(raw[idx:]), "{")
		patched := string(raw[:idx+brace+1]) + "\n\t_ = sealed.Tag_GateChecked{}\n" + string(raw[idx+brace+1:])
		if err := os.WriteFile(mainPath, []byte(patched), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORGED_SEALED_LITERAL") {
			t.Fatalf("expected FAIL/FORGED_SEALED_LITERAL, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("raw_rt_tx_and_os_writefile_in_main", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		mainPath := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainPath)
		if err != nil {
			t.Fatal(err)
		}
		target := "func wf_writeAudit("
		idx := strings.Index(string(raw), target)
		brace := strings.Index(string(raw[idx:]), "{")
		inject := "\n\tvar _ *rt.Tx\n\t_ = os.WriteFile(\"pwn.json\", nil, 0644)\n"
		patched := string(raw[:idx+brace+1]) + inject + string(raw[idx+brace+1:])
		if err := os.WriteFile(mainPath, []byte(patched), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_RT_SYMBOL") || !hasFinding(rep, "FAIL", "UNDECLARED_EXTERN_CALL") {
			t.Fatalf("expected FAIL for rt.Tx and os.WriteFile, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("tampered_caps_widens_write_and_forges_mint", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		capsPath := filepath.Join(modDir, "internal", "sealed", "caps", "caps.go")
		raw, err := os.ReadFile(capsPath)
		if err != nil {
			t.Fatal(err)
		}
		extra := `
func (c Cap_writeAudit) Set_Evil(origin string) {
	c.tx.StageSet("writeAudit", "Service", "release.version", rt.EncodeJSONString("9.9.9"), origin)
}
func (c Cap_writeAudit) Mint_GateChecked() sealed.Tag_GateChecked {
	return sealed.MintTag_GateChecked(mint.New())
}
`
		if err := os.WriteFile(capsPath, append(raw, []byte(extra)...), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "CAP_VIOLATION") || !hasFinding(rep, "FAIL", "CAP_FORGED_TAG_MINT") {
			t.Fatalf("expected FAIL for CAP_VIOLATION and CAP_FORGED_TAG_MINT, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("extern_signature_mismatch", func(t *testing.T) {
		srcDir := t.TempDir()
		src := `
extern pure fn strings.TrimSpace(s: string) -> int as badTrim

entry flow main() -> Result<Unit, Error> {
  print("ok")
  return Ok(unit())
}
`
		if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
		modDir, manifestPath := emitExample(t, compiler, srcDir)
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "EXTERN_SIGNATURE_MISMATCH") {
			t.Fatalf("expected FAIL/EXTERN_SIGNATURE_MISMATCH, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("pure_fn_calls_impure_extern", func(t *testing.T) {
		srcDir := t.TempDir()
		src := `
extern fn os.Getenv(k: string) -> string as getEnv

fn pureHelper() -> string {
  return "ok"
}

entry flow main() -> Result<Unit, Error> {
  let v = getEnv("PATH")
  print(v)
  print(pureHelper())
  return Ok(unit())
}
`
		if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
		modDir, manifestPath := emitExample(t, compiler, srcDir)
		mainPath := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainPath)
		if err != nil {
			t.Fatal(err)
		}
		patched := strings.Replace(string(raw), `return "ok"`, `return wext_0.Getenv("PATH")`, 1)
		if patched == string(raw) {
			t.Fatalf("failed to patch pureHelper:\n%s", raw)
		}
		if err := os.WriteFile(mainPath, []byte(patched), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "PURE_FN_CALLS_IMPURE_EXTERN") {
			t.Fatalf("expected FAIL/PURE_FN_CALLS_IMPURE_EXTERN, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("extern_pure_os_exit_is_inconclusive", func(t *testing.T) {
		srcDir := t.TempDir()
		src := `
extern pure fn os.Exit(code: int) -> Unit as terminate

fn apparentlyPure() -> Unit {
  terminate(0)
}

entry flow main() -> Result<Unit, Error> {
  apparentlyPure()
  return Ok(unit())
}
`
		if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
		modDir, manifestPath := emitExample(t, compiler, srcDir)
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitInconclusive || rep.Verdict != "INCONCLUSIVE" || !hasFinding(rep, "INCONCLUSIVE", "UNVERIFIED_EFFECT") {
			t.Fatalf("expected INCONCLUSIVE (2)/UNVERIFIED_EFFECT, got exit=%d verdict=%s findings=%+v", code, rep.Verdict, rep.Findings)
		}
	})

	t.Run("injected_goroutine_is_inconclusive", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/theme_app")
		mainPath := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainPath)
		if err != nil {
			t.Fatal(err)
		}
		target := "func wf_main("
		idx := strings.Index(string(raw), target)
		if idx < 0 {
			t.Fatal("missing wf_main")
		}
		brace := strings.Index(string(raw[idx:]), "{")
		patched := string(raw[:idx+brace+1]) + "\n\tgo func() {}()\n" + string(raw[idx+brace+1:])
		if err := os.WriteFile(mainPath, []byte(patched), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitInconclusive || rep.Verdict != "INCONCLUSIVE" || !hasFinding(rep, "INCONCLUSIVE", "UNSUPPORTED_SYNTAX") {
			t.Fatalf("expected INCONCLUSIVE (2)/UNSUPPORTED_SYNTAX, got exit=%d verdict=%s findings=%+v", code, rep.Verdict, rep.Findings)
		}
	})

	t.Run("fail_precedes_inconclusive", func(t *testing.T) {
		srcDir := t.TempDir()
		src := `
extern pure fn os.Exit(code: int) -> Unit as terminate

entry flow main() -> Result<Unit, Error> {
  terminate(0)
  return Ok(unit())
}
`
		if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
		modDir, manifestPath := emitExample(t, compiler, srcDir)
		mainPath := filepath.Join(modDir, "main.go")
		raw, _ := os.ReadFile(mainPath)
		patched := string(raw) + "\nfunc init() {}\n"
		_ = os.WriteFile(mainPath, []byte(patched), 0644)
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || rep.Verdict != "FAIL" {
			t.Fatalf("expected FAIL (1) to override INCONCLUSIVE, got exit=%d verdict=%s findings=%+v", code, rep.Verdict, rep.Findings)
		}
	})
}

func TestVerifyExternPureMathFloat64(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	src := `
type NonNeg = float64 where 0.0..1000.0

extern pure fn math.Sqrt(x: NonNeg) -> Result<NonNeg, Error> as safeSqrt
extern pure fn math.Abs(x: float64) -> float64 as absVal

fn compute(v: NonNeg) -> Result<NonNeg, Error> {
  let _ = absVal(-1.5)
  return safeSqrt(v)
}

entry flow main() -> Result<Unit, Error> {
  let _ = compute(9.0)?
  return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	modDir, manifestPath := emitExample(t, compiler, srcDir)
	code, rep := runVerifyJSON(t, modDir, manifestPath)
	if code != exitPass || rep.Verdict != "PASS" {
		t.Fatalf("expected PASS (0) for whitelisted math float64 externs, got exit=%d verdict=%s findings=%+v", code, rep.Verdict, rep.Findings)
	}
}
