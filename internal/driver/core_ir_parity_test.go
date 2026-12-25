package driver_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/testutil"
)

func runCoreIRParityCase(t *testing.T, name string, ireSrc string, extraFiles map[string]string, wantOut string, checkMainGo func(t *testing.T, mainGo string)) {
	t.Helper()
	root := repoRoot(t)
	work := t.TempDir()
	srcDir := filepath.Join(work, "src")
	modDir := filepath.Join(work, "mod")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		t.Fatal(err)
	}
	irePath := filepath.Join(srcDir, name+".ire")
	if err := os.WriteFile(irePath, []byte(ireSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	for rel, body := range extraFiles {
		p := filepath.Join(srcDir, rel)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	// 1. Checker + Core IR structural validation (driver.Check runs checker, prove, smt).
	cp, ds := driver.Check(irePath)
	if len(ds) > 0 {
		t.Fatalf("%s: driver.Check failed: %v", name, ds)
	}
	if cp == nil || cp.Core == nil {
		t.Fatalf("%s: expected non-nil cp.Core", name)
	}
	if errs := checker.ValidateCoreProgram(cp, cp.Core); len(errs) > 0 {
		t.Fatalf("%s: ValidateCoreProgram errors: %v", name, errs)
	}

	// 2. Emit Go module from cp.Core.
	if eds := driver.EmitGoDir(irePath, modDir); len(eds) > 0 {
		t.Fatalf("%s: EmitGoDir failed: %v", name, eds)
	}
	mainBytes, err := os.ReadFile(filepath.Join(modDir, "main.go"))
	if err != nil {
		t.Fatal(err)
	}
	if checkMainGo != nil {
		checkMainGo(t, string(mainBytes))
	}

	// 3. Generate manifest.json and run probatio-verify against emitted module.
	mBytes, err := manifest.FormatJSON(manifest.Build(cp))
	if err != nil {
		t.Fatalf("%s: manifest.FormatJSON failed: %v", name, err)
	}
	manifestPath := filepath.Join(work, "manifest.json")
	if err := os.WriteFile(manifestPath, mBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	verifyBin := testutil.ToolBinary(t, "probatio-verify")
	verifyCmd := exec.Command(verifyBin, modDir, manifestPath)
	verifyCmd.Dir = root
	if vout, err := verifyCmd.CombinedOutput(); err != nil {
		t.Fatalf("%s: probatio-verify failed: %v\n%s", name, err, string(vout))
	}

	// 4. Build and run generated binary.
	binPath := filepath.Join(work, exeName(name))
	if bds := driver.Build(irePath, binPath); len(bds) > 0 {
		t.Fatalf("%s: Build failed: %v", name, bds)
	}
	runCmd := exec.Command(binPath)
	runCmd.Dir = srcDir
	out, err := runCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%s: binary execution failed: %v\n%s", name, err, string(out))
	}
	got := strings.TrimSpace(strings.ReplaceAll(string(out), "\r\n", "\n"))
	if got != wantOut {
		t.Fatalf("%s: output mismatch:\ngot:  %q\nwant: %q", name, got, wantOut)
	}
}

func TestCoreIRParityAcrossCheckerProveSMTCodegenAndVerify(t *testing.T) {
	t.Parallel()
	t.Run("short_circuit_guarded_div_and_tag", func(t *testing.T) {
		t.Parallel()
		src := `
tag Ready

flow markReady() produces Ready {
  print("marked")
}

flow useReady() consumes Ready {
  print("used")
}

fn safeDiv(d: int) -> bool {
  return d != 0 && (100 / d) > 5
}

fn shortOr(d: int) -> bool {
  return d == 0 || (100 / d) > 5
}

entry flow main() -> Unit {
  let a = safeDiv(0)
  let b = safeDiv(10)
  let c = shortOr(0)
  if a == false && b == true && c == true {
    markReady()
    useReady()
  }
  print(toString(a) + "," + toString(b) + "," + toString(c))
}
`
		runCoreIRParityCase(t, "short_circuit", src, nil, "marked\nused\nfalse,true,true", nil)
	})

	t.Run("local_method_calls", func(t *testing.T) {
		t.Parallel()
		src := `
entry flow main() -> Unit {
  let xs: List<int> = [1, 2]
  let xs2 = xs.append(3)
  let mp: Map<string, int> = {"a": 10}
  let mp2 = mp.set("b", 20)
  print(toString(xs2.len()) + ":" + toString(mp2.has("b")))
}
`
		runCoreIRParityCase(t, "local_methods", src, nil, "3:true", nil)
	})

	t.Run("deferred_tag_match_try_emit_invalidation", func(t *testing.T) {
		t.Parallel()
		src := `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Bare
tag Tok(id: string)

flow prodBare() -> Result<Unit, Error>
  read Cfg.b
  produces Bare
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useBare() requires Bare {
  print("bare")
}

flow prodA(id: string) -> Result<Unit, Error>
  read Cfg.a
  produces Tok(id)
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow prodB(id: string) -> Result<Unit, Error>
  read Cfg.b
  produces Tok(id)
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useTok(id: string) requires Tok(id) {
  print("tok:" + id)
}

entry flow main() -> Result<Unit, Error>
  read Cfg.a, Cfg.b
  write Cfg.a
{
  let rBare = prodBare()
  let rKeep = prodB("keep")
  prodA("drop")?
  emit Cfg.a.set("next")
  match rBare {
    Ok(_) => { useBare() }
    Err(e) => { return Err(e) }
  }
  rKeep?
  useTok("keep")
  return Ok(Unit)
}
`
		runCoreIRParityCase(t, "deferred_emit", src, map[string]string{
			"cfg.json": `{"a":"v1","b":"b1"}`,
		}, "bare\ntok:keep", nil)
	})

	t.Run("loop_dbm_proved_safe_elision", func(t *testing.T) {
		t.Parallel()
		src := `
fn sumDiff(n: int where 0..1000) -> int {
  var i = 0
  var acc = 0
  while i < n {
    let rem = n - i
    acc = acc + rem
    i = i + 1
  }
  return acc
}

entry flow main() -> Unit {
  print(toString(sumDiff(4)))
}
`
		runCoreIRParityCase(t, "loop_dbm", src, nil, "10", func(t *testing.T, mainGo string) {
			t.Helper()
			if strings.Contains(mainGo, "rt.SafeSub(") {
				t.Fatalf("expected DBM-proved safe subtraction (n - i) to elide rt.SafeSub in main.go:\n%s", mainGo)
			}
		})
	})
}
