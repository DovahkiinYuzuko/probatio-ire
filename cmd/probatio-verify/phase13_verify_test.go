package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func emitInlineSource(t *testing.T, compilerBin, src string) (string, string) {
	t.Helper()
	srcDir := t.TempDir()
	irePath := filepath.Join(srcDir, "app.ire")
	if err := os.WriteFile(irePath, []byte(src), 0644); err != nil {
		t.Fatalf("write app.ire: %v", err)
	}
	return emitExample(t, compilerBin, srcDir)
}

func replaceInFile(t *testing.T, path, oldStr, newStr string) {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	s := string(raw)
	if !strings.Contains(s, oldStr) {
		t.Fatalf("%s does not contain expected snippet %q\n--- contents ---\n%s", path, oldStr, s)
	}
	if err := os.WriteFile(path, []byte(strings.Replace(s, oldStr, newStr, 1)), 0644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func TestPhase13VerifierHardening(t *testing.T) {
	t.Parallel()
	compilerBin := buildCompiler(t)

	const sampleIRE = `
type Percent = int where 0..100

schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Checked

const LIMIT: int = 10

fn addUnbounded(x: int, y: int) -> int {
  return x + y
}

fn addBounded(p: Percent) -> int {
  return p + 1
}

flow checkA() -> Result<Unit, Error>
  read Cfg.a
  produces Checked
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow useChecked() -> Result<Unit, Error>
  read Cfg.a
  write Cfg.b
  requires Checked
{
  emit Cfg.b.set("ok")
  return Ok(Unit)
}

entry flow main() -> Result<Unit, Error>
  read Cfg.a
  write Cfg.b
{
  let _ = addUnbounded(LIMIT, 2)
  checkA()?
  useChecked()?
  return Ok(Unit)
}
`

	t.Run("BaselinePasses", func(t *testing.T) {
		modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitPass {
			t.Fatalf("expected PASS, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("RejectsGlobalConstMutationAndAddress", func(t *testing.T) {
		for _, tc := range []struct {
			name   string
			inject string
		}{
			{"assign", "wc_LIMIT = 99\n"},
			{"addr", "_ = &wc_LIMIT\n"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
				mainGo := filepath.Join(modDir, "main.go")
				replaceInFile(t, mainGo, "_wt_c_1 := rt.SafeAdd(", tc.inject+"\t_wt_c_1 := rt.SafeAdd(")
				code, rep := runVerifyJSON(t, modDir, manifestPath)
				if code != exitFail || !hasFinding(rep, "FAIL", "MUTATED_GLOBAL_CONST") {
					t.Fatalf("expected MUTATED_GLOBAL_CONST, got exit=%d findings=%+v", code, rep.Findings)
				}
			})
		}
	})

	t.Run("RejectsForbiddenGlobalTagTypeAndUninitialized", func(t *testing.T) {
		modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
		mainGo := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainGo)
		if err != nil {
			t.Fatal(err)
		}
		extra := "\nvar wc_stolen sealed.Tag_Checked\n"
		if err := os.WriteFile(mainGo, append(raw, []byte(extra)...), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_GLOBAL_TYPE") || !hasFinding(rep, "FAIL", "UNINITIALIZED_GLOBAL_CONST") {
			t.Fatalf("expected FORBIDDEN_GLOBAL_TYPE and UNINITIALIZED_GLOBAL_CONST, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("RejectsUncheckedRawInt64Arith", func(t *testing.T) {
		modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
		mainGo := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainGo)
		if err != nil {
			t.Fatal(err)
		}
		s := string(raw)
		idx := strings.Index(s, "_wt_c_1 := rt.SafeAdd(")
		if idx < 0 {
			t.Fatalf("expected _wt_c_1 := rt.SafeAdd in generated main.go:\n%s", s)
		}
		end := strings.IndexByte(s[idx:], ')')
		args := s[idx+len("_wt_c_1 := rt.SafeAdd(") : idx+end]
		parts := strings.Split(args, ",")
		if len(parts) != 2 {
			t.Fatalf("unexpected SafeAdd args %q", args)
		}
		tampered := s[:idx] + "_wt_c_1 := (" + strings.TrimSpace(parts[0]) + " + " + strings.TrimSpace(parts[1]) + ")" + s[idx+end+1:]
		if err := os.WriteFile(mainGo, []byte(tampered), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNCHECKED_INT_ARITH") {
			t.Fatalf("expected UNCHECKED_INT_ARITH, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("RejectsParenthesizedNewSealedTag", func(t *testing.T) {
		modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
		mainGo := filepath.Join(modDir, "main.go")
		replaceInFile(t, mainGo, "_wt_c_1 := rt.SafeAdd(", "_ = (new)(sealed.Tag_Checked)\n\t_wt_c_1 := rt.SafeAdd(")
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORGED_SEALED_LITERAL") {
			t.Fatalf("expected FORGED_SEALED_LITERAL for (new)(sealed.Tag_Checked), got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("RejectsBuildDirectives", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			dir  string
		}{
			{"go_build", "//go:build linux\n\n"},
			{"legacy_plus_build", "// +build linux\n\n"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
				mainGo := filepath.Join(modDir, "main.go")
				raw, err := os.ReadFile(mainGo)
				if err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(mainGo, append([]byte(tc.dir), raw...), 0644); err != nil {
					t.Fatal(err)
				}
				code, rep := runVerifyJSON(t, modDir, manifestPath)
				if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_DIRECTIVE") {
					t.Fatalf("expected FORBIDDEN_DIRECTIVE, got exit=%d findings=%+v", code, rep.Findings)
				}
			})
		}
	})

	t.Run("RejectsGenericFunction", func(t *testing.T) {
		modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
		mainGo := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainGo)
		if err != nil {
			t.Fatal(err)
		}
		extra := "\nfunc wf_generic[T any](x T) T { return x }\n"
		if err := os.WriteFile(mainGo, append(raw, []byte(extra)...), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_GENERIC_DECL") {
			t.Fatalf("expected FORBIDDEN_GENERIC_DECL, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("RejectsStrippedAssertFreshAndTagScope", func(t *testing.T) {
		modDir, manifestPath := emitInlineSource(t, compilerBin, sampleIRE)
		mainGo := filepath.Join(modDir, "main.go")
		replaceInFile(t, mainGo, "wreq_Checked.AssertFresh(wcap.CheckFresh)", "")
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FLOW_UNCHECKED_WITNESS_FRESHNESS") {
			t.Fatalf("expected FLOW_UNCHECKED_WITNESS_FRESHNESS, got exit=%d findings=%+v", code, rep.Findings)
		}

		modDir2, manifestPath2 := emitInlineSource(t, compilerBin, sampleIRE)
		capsGo := filepath.Join(modDir2, "internal", "sealed", "caps", "caps.go")
		replaceInFile(t, capsGo, `return sealed.MintTag_Checked(mint.New(), c.tx.TagScope("Cfg.a"), _wid)`, "_ = _wid\n\treturn sealed.MintTag_Checked(mint.New())")
		code2, rep2 := runVerifyJSON(t, modDir2, manifestPath2)
		if code2 != exitFail || !hasFinding(rep2, "FAIL", "CAP_UNSCOPED_TAG_MINT") {
			t.Fatalf("expected CAP_UNSCOPED_TAG_MINT, got exit=%d findings=%+v", code2, rep2.Findings)
		}
	})

	t.Run("RuntimePanicsOnStaleWitnessAfterOverlappingWrite", func(t *testing.T) {
		const freshIRE = `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag CheckedA

flow checkA() -> Result<Unit, Error>
  read Cfg.a
  produces CheckedA
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow mutateA() -> Result<Unit, Error>
  write Cfg.a
{
  emit Cfg.a.set("changed")
  return Ok(Unit)
}

flow mutateB() -> Result<Unit, Error>
  write Cfg.b
{
  emit Cfg.b.set("other")
  return Ok(Unit)
}

flow useA() -> Result<Unit, Error>
  write Cfg.b
  requires CheckedA
{
  emit Cfg.b.set("applied")
  return Ok(Unit)
}

entry flow main() -> Result<Unit, Error>
  read Cfg.a
  write Cfg.a, Cfg.b
{
  checkA()?
  mutateB()?
  useA()?
  mutateA()?
  return Ok(Unit)
}
`
		modDir, manifestPath := emitInlineSource(t, compilerBin, freshIRE)
		if code, rep := runVerifyJSON(t, modDir, manifestPath); code != exitPass {
			t.Fatalf("freshIRE should verify cleanly, got exit=%d findings=%+v", code, rep.Findings)
		}
		cfgDir := t.TempDir()
		cfgPath := filepath.Join(cfgDir, "cfg.json")
		if err := os.WriteFile(cfgPath, []byte(`{"a":"init","b":"init"}`), 0644); err != nil {
			t.Fatal(err)
		}
		okBin := filepath.Join(t.TempDir(), exeName("okapp"))
		build := exec.Command("go", "build", "-o", okBin, ".")
		build.Dir = modDir
		if out, err := build.CombinedOutput(); err != nil {
			t.Fatalf("build okapp: %v\n%s", err, out)
		}
		runOK := exec.Command(okBin, "--dry-run")
		runOK.Dir = cfgDir
		if out, err := runOK.CombinedOutput(); err != nil {
			t.Fatalf("disjoint write should keep CheckedA fresh, got %v\n%s", err, out)
		}

		// Simulate bypassed static check calling wf_mutateA before wf_useA with saved tag.
		mainGo := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainGo)
		if err != nil {
			t.Fatal(err)
		}
		s := string(raw)
		if !strings.Contains(s, "wf_mutateB(wcap.For_mutateB())") {
			t.Fatalf("unexpected generated main.go:\n%s", s)
		}
		s = strings.Replace(s, "wf_mutateB(wcap.For_mutateB())", "wf_mutateA(wcap.For_mutateA())", 1)
		if err := os.WriteFile(mainGo, []byte(s), 0644); err != nil {
			t.Fatal(err)
		}
		staleBin := filepath.Join(t.TempDir(), exeName("staleapp"))
		build2 := exec.Command("go", "build", "-o", staleBin, ".")
		build2.Dir = modDir
		if out, err := build2.CombinedOutput(); err != nil {
			t.Fatalf("build staleapp: %v\n%s", err, out)
		}
		runStale := exec.Command(staleBin, "--dry-run")
		runStale.Dir = cfgDir
		out, err := runStale.CombinedOutput()
		if err == nil || !strings.Contains(string(out), "stale proof witness for CheckedA") {
			t.Fatalf("expected runtime stale witness panic, got err=%v output=%s", err, out)
		}
	})
}

func TestIsRTCopyCallStrictAllowlist(t *testing.T) {
	t.Parallel()
	fset := token.NewFileSet()
	rtSrc := `package rt
func CopyBytes(b []byte) []byte { return b }
func CopySlice[T any](s []T) []T { return s }
func CopyEvil(b []byte) []byte { return b }
`
	rtFile, err := parser.ParseFile(fset, "rt.go", rtSrc, 0)
	if err != nil {
		t.Fatal(err)
	}
	rtPkg, err := (&types.Config{}).Check("example.com/app/rt", fset, []*ast.File{rtFile}, nil)
	if err != nil {
		t.Fatal(err)
	}
	mainSrc := `package main
import "example.com/app/rt"
func f(b []byte) {
	_ = rt.CopyBytes(b)
	_ = (rt.CopySlice[byte])(b)
	_ = rt.CopyEvil(b)
}
`
	mainFile, err := parser.ParseFile(fset, "main.go", mainSrc, 0)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Uses: make(map[*ast.Ident]types.Object)}
	cfg := &types.Config{Importer: stubImporter{"example.com/app/rt": rtPkg}}
	if _, err := cfg.Check("main", fset, []*ast.File{mainFile}, info); err != nil {
		t.Fatal(err)
	}
	fn := mainFile.Decls[1].(*ast.FuncDecl)
	got := []bool{
		isRTCopyCall(fn.Body.List[0].(*ast.AssignStmt).Rhs[0], info, "example.com/app/rt"),
		isRTCopyCall(fn.Body.List[1].(*ast.AssignStmt).Rhs[0], info, "example.com/app/rt"),
		isRTCopyCall(fn.Body.List[2].(*ast.AssignStmt).Rhs[0], info, "example.com/app/rt"),
	}
	want := []bool{true, true, false}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("case %d: got %v, want %v", i, got[i], want[i])
		}
	}
}

type stubImporter map[string]*types.Package

func (s stubImporter) Import(path string) (*types.Package, error) {
	return s[path], nil
}
