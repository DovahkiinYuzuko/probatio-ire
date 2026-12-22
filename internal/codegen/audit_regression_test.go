package codegen

import (
	"go/ast"
	goparser "go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	ireast "probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
)

func emitAuditModule(t *testing.T, filename, src string) map[string][]byte {
	t.Helper()
	f, pdiags := parser.ParseSource(filename, src)
	if len(pdiags) > 0 {
		t.Fatalf("unexpected parse diags: %+v", pdiags)
	}
	cp, cdiags := checker.Check(&ireast.Program{Files: []*ireast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("unexpected check diags: %+v", cdiags)
	}
	files, err := EmitModule(cp, "example.com/auditapp")
	if err != nil {
		t.Fatalf("EmitModule failed: %v", err)
	}
	return files
}

var codegenGoRunSem = make(chan struct{}, 3)

func buildAndRunModule(t *testing.T, files map[string][]byte, extraFiles map[string]string, args ...string) string {
	t.Helper()
	codegenGoRunSem <- struct{}{}
	defer func() { <-codegenGoRunSem }()
	tmpDir := t.TempDir()

	for rel, data := range files {
		dst := filepath.Join(tmpDir, rel)
		if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
			t.Fatalf("mkdir %s: %v", dst, err)
		}
		if err := os.WriteFile(dst, data, 0644); err != nil {
			t.Fatalf("write %s: %v", dst, err)
		}
	}
	rtSrcDir, err := filepath.Abs(filepath.Join("..", "..", "runtime", "rt"))
	if err != nil {
		t.Fatalf("abs runtime/rt: %v", err)
	}
	rtEntries, err := os.ReadDir(rtSrcDir)
	if err != nil {
		t.Fatalf("readdir runtime/rt: %v", err)
	}
	rtDstDir := filepath.Join(tmpDir, "rt")
	if err := os.MkdirAll(rtDstDir, 0755); err != nil {
		t.Fatalf("mkdir rt: %v", err)
	}
	for _, ent := range rtEntries {
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".go") || strings.HasSuffix(ent.Name(), "_test.go") {
			continue
		}
		b, err := os.ReadFile(filepath.Join(rtSrcDir, ent.Name()))
		if err != nil {
			t.Fatalf("read rt/%s: %v", ent.Name(), err)
		}
		if err := os.WriteFile(filepath.Join(rtDstDir, ent.Name()), b, 0644); err != nil {
			t.Fatalf("write rt/%s: %v", ent.Name(), err)
		}
	}
	for rel, content := range extraFiles {
		dst := filepath.Join(tmpDir, rel)
		if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
			t.Fatalf("mkdir %s: %v", dst, err)
		}
		if err := os.WriteFile(dst, []byte(content), 0644); err != nil {
			t.Fatalf("write %s: %v", dst, err)
		}
	}
	goMod := "module example.com/auditapp\n\ngo 1.27\n"
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0644); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	cmdArgs := append([]string{"run", "."}, args...)
	cmd := exec.Command("go", cmdArgs...)
	cmd.Dir = tmpDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go run failed: %v\noutput:\n%s\nmain.go:\n%s", err, string(out), string(files["main.go"]))
	}
	return string(out)
}

func TestAuditG1HoistingHelpersAndSites(t *testing.T) {
	t.Parallel()
	if got := coreTempName("_t12"); got != "_wt_c_12" {
		t.Fatalf("coreTempName(_t12) = %q, want _wt_c_12", got)
	}

	files := emitAuditModule(t, "hoist.ire", `
struct Pair {
  a: int
  b: int
}

tag Tok

extern pure fn strings.Repeat(s: string, count: int) -> string as repInt

fn bump(x: int) -> int {
  return x + 1
}

flow step(label: string, val: int) -> Result<int, Error> {
  print(label)
  return Ok(val)
}

flow produce() produces Tok {
  print("produce")
}

flow consume(v: int) consumes Tok {
  print("consume:" + toString(v))
}

flow logInt(label: string, v: int) -> int {
  print(label)
  return v
}

flow runAll() -> Result<Unit, Error> {
  let x = 10
  let s = bump(x) + step("rhs", 20)?
  print("sum=" + toString(s))
  let p = Pair { b: logInt("field_b", 2), a: logInt("field_a", 1) }
  print("pair=" + toString(p.a) + "," + toString(p.b))
  let xs = [logInt("list_0", 1), step("list_1", 2)?]
  print("len=" + toString(xs.len()))
  let mp = {"k1": logInt("map_v0", 1), "k2": step("map_v1", 2)?}
  print("mlen=" + toString(mp.len()))
  let interp = "${logInt("i0", 1)}-${step("i1", 2)?}"
  print(interp)
  let eq = bytesEqual(bytesFromString("a"), match step("be", 1)? { 1 => bytesFromString("a"), _ => bytesFromString("b") })
  print("eq=" + toString(eq))
  let xs2 = [1]
  let xs3 = xs2.append(step("meth", 2)?)
  print("xs3=" + toString(xs3.len()))
  let rep = repInt("x", 2)
  print(rep)
  produce()
  consume(logInt("cons_arg", 7))
  let sc = false && (step("never", 0)? == 0)
  print("sc=" + toString(sc))
  return Ok(Unit)
}

flow main() -> Result<Unit, Error> {
  runAll()?
  return Ok(Unit)
}
`)
	mainGo := string(files["main.go"])
	// Consumed-tag call must hoist its argument before moving _wtag_Tok.
	idxArg := strings.Index(mainGo, `wf_logInt(wcap.For_logInt(), "cons_arg", int64(7))`)
	idxMove := strings.Index(mainGo, `:= _wtag_Tok`)
	if idxArg < 0 || idxMove < 0 || idxArg > idxMove {
		t.Fatalf("expected consumed-tag call arg to be hoisted before _wtag_Tok move:\n%s", mainGo)
	}

	// StructLit reordered fields, binary expr, list/map/interp/short-circuit runtime order.
	out := buildAndRunModule(t, files, nil)
	if strings.Contains(out, "never") {
		t.Fatalf("short-circuit && evaluated RHS:\n%s", out)
	}
	if strings.Index(out, "field_b") > strings.Index(out, "field_a") {
		t.Fatalf("expected StructLit field_b before field_a:\n%s", out)
	}
	if strings.Index(out, "list_0") > strings.Index(out, "list_1") {
		t.Fatalf("expected list_0 before list_1:\n%s", out)
	}
	if strings.Index(out, "map_v0") > strings.Index(out, "map_v1") {
		t.Fatalf("expected map_v0 before map_v1:\n%s", out)
	}
	if strings.Index(out, "i0") > strings.Index(out, "i1") {
		t.Fatalf("expected i0 before i1:\n%s", out)
	}
}

func TestAuditG1ExternCallHoistsBeforeMarshalNarrow(t *testing.T) {
	t.Parallel()
	files := emitAuditModule(t, "ext_hoist.ire", `
extern pure fn strings.Repeat(s: string, count: int32) -> string as rep32

flow makeStr() -> string {
  return "ab"
}

flow f(n: int) -> string {
  return rep32(makeStr(), n)
}
`)
	mainGo := string(files["main.go"])
	idxCall := strings.Index(mainGo, "wf_makeStr(wcap.For_makeStr())")
	idxNarrow := strings.Index(mainGo, "_wt_narrow_")
	if idxCall < 0 || idxNarrow < 0 || idxCall > idxNarrow {
		t.Fatalf("expected arg 0 to be hoisted before arg 1 narrow guard:\n%s", mainGo)
	}
}

func TestAuditG2DeferredSlotsAndSelectivePruning(t *testing.T) {
	t.Parallel()
	files := emitAuditModule(t, "deferred.ire", `
schema Cfg @ "cfg.json" {
  a: string
  b: string
}

tag Bare
tag Param(id: string)

flow prodBareA() -> Result<Unit, Error>
  read Cfg.a
  produces Bare
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow prodBareB() -> Result<Unit, Error>
  read Cfg.b
  produces Bare
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useBare() requires Bare {
  print("bare_ok")
}

flow prodParamA(id: string) -> Result<Unit, Error>
  read Cfg.a
  produces Param(id)
{
  let _ = Cfg.a.get()?
  return Ok(Unit)
}

flow prodParamB(id: string) -> Result<Unit, Error>
  read Cfg.b
  produces Param(id)
{
  let _ = Cfg.b.get()?
  return Ok(Unit)
}

flow useParam(id: string) requires Param(id) {
  print("param_ok:" + id)
}

flow main() -> Result<Unit, Error>
  read Cfg.a
  read Cfg.b
  write Cfg.a
{
  let _ = prodBareA()
  prodBareB()?
  let rBare = prodBareA()
  let _ = rBare
  emit Cfg.a.set("v2")
  useBare()

  var rUnwrap: Result<Unit, Error> = Ok(Unit)
  rUnwrap = prodBareB()
  match rUnwrap {
    Ok(_) => { useBare() }
    Err(e) => { return Err(e) }
  }

  let rTry = prodParamB("keep-try")
  prodParamA("drop-a")?
  prodParamB("keep-b")?
  emit Cfg.a.set("v3")
  useParam("keep-b")
  rTry?
  useParam("keep-try")
  return Ok(Unit)
}
`)
	mainGo := string(files["main.go"])
	if !strings.Contains(mainGo, "_wtag_def_") {
		t.Fatalf("expected _wtag_def_ slot in main.go:\n%s", mainGo)
	}
	if !strings.Contains(mainGo, "_wtags_def_") {
		t.Fatalf("expected _wtags_def_ slot in main.go:\n%s", mainGo)
	}
	if !strings.Contains(mainGo, "_wdeps_Param") || !strings.Contains(mainGo, "_wdeps_def_") {
		t.Fatalf("expected _wdeps_Param and _wdeps_def_ maps for selective live pruning:\n%s", mainGo)
	}

	out := buildAndRunModule(t, files, map[string]string{
		"cfg.json": `{"a": "v1", "b": "b1"}`,
	}, "--dry-run")
	for _, want := range []string{"bare_ok", "param_ok:keep-b", "param_ok:keep-try"} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected output to contain %q, got:\n%s", want, out)
		}
	}

	// Single-producer parameterized flow must NOT emit _wdeps_.
	single := emitAuditModule(t, "single.ire", `
schema Cfg @ "cfg.json" { a: string }
tag V(id: string)
flow check(id: string) -> Result<Unit, Error> read Cfg.a produces V(id) {
  let _ = Cfg.a.get()?
  return Ok(Unit)
}
flow run(id: string) -> Result<Unit, Error> read Cfg.a write Cfg.a {
  check(id)?
  emit Cfg.a.set("x")
  return Ok(Unit)
}
`)
	if strings.Contains(string(single["main.go"]), "_wdeps_") {
		t.Fatalf("did not expect _wdeps_ map for single-producer parameterized tag:\n%s", string(single["main.go"]))
	}

	// Cross-agent contract: sealed.Tag_* has only ID, AssertValid, AssertBound, AssertFresh.
	fset := token.NewFileSet()
	sf, err := goparser.ParseFile(fset, "sealed.go", files["internal/sealed/sealed.go"], 0)
	if err != nil {
		t.Fatalf("parse sealed.go: %v", err)
	}
	allowedMethods := map[string]bool{"ID": true, "AssertValid": true, "AssertBound": true, "AssertFresh": true}
	for _, decl := range sf.Decls {
		fd, ok := decl.(*ast.FuncDecl)
		if !ok || fd.Recv == nil || len(fd.Recv.List) == 0 {
			continue
		}
		if id, ok := fd.Recv.List[0].Type.(*ast.Ident); ok && strings.HasPrefix(id.Name, "Tag_") {
			if !allowedMethods[fd.Name.Name] {
				t.Fatalf("unexpected method %s on %s", fd.Name.Name, id.Name)
			}
		}
	}
}

func TestAuditG6ScannerImportDetection(t *testing.T) {
	t.Parallel()
	files := emitAuditModule(t, "sealed.caps.rt.ire", `
fn pureMsg() -> string {
  return "sealed.Foo caps.Bar rt.Baz"
}
`)
	mainGo := string(files["main.go"])
	fset := token.NewFileSet()
	parsed, err := goparser.ParseFile(fset, "main.go", mainGo, goparser.ImportsOnly)
	if err != nil {
		t.Fatalf("parse main.go: %v\n%s", err, mainGo)
	}
	for _, imp := range parsed.Imports {
		if strings.HasSuffix(imp.Path.Value, `/sealed"`) || strings.HasSuffix(imp.Path.Value, `/caps"`) {
			t.Fatalf("unexpected unused import %s in main.go:\n%s", imp.Path.Value, mainGo)
		}
	}
	sel := scanPkgSelectors([]byte(`
// sealed.Fake caps.Fake rt.Fake
//line sealed.caps.rt.ire:1
var s = "sealed.Str caps.Str rt.Str"
var c = 'r'
var x = foo.rt.bar
var y = okPkg.Call()
` + "var r = `sealed.Raw caps.Raw rt.Raw`\n"))
	for _, forbidden := range []string{"sealed", "caps", "rt"} {
		if sel[forbidden] {
			t.Fatalf("scanPkgSelectors falsely matched %q: %+v", forbidden, sel)
		}
	}
	if !sel["foo"] || !sel["okPkg"] {
		t.Fatalf("scanPkgSelectors missed real selector packages: %+v", sel)
	}
}

func TestAuditP6FloatParseFinitenessGuard(t *testing.T) {
	t.Parallel()
	files := emitAuditModule(t, "float_finite.ire", `
type Metric = float64

extern pure fn math.Inf(sign: int) -> float64 as goInf
extern pure fn math.NaN() -> float64 as goNaN

flow main() -> Result<Unit, Error> {
  match Metric.parse(goNaN()) {
    Ok(_) => { print("nan_ok") }
    Err(_) => { print("nan_err") }
  }
  match Metric.parse(goInf(1)) {
    Ok(_) => { print("posinf_ok") }
    Err(_) => { print("posinf_err") }
  }
  match Metric.parse(goInf(-1)) {
    Ok(_) => { print("neginf_ok") }
    Err(_) => { print("neginf_err") }
  }
  match Metric.parse(3.25) {
    Ok(_) => { print("finite_ok") }
    Err(_) => { print("finite_err") }
  }
  return Ok(Unit)
}
`)
	sealedGo := string(files["internal/sealed/sealed.go"])
	if !strings.Contains(sealedGo, "math.IsNaN(v) || math.IsNaN(v-v)") {
		t.Fatalf("expected math.IsNaN(v) || math.IsNaN(v-v) guard in sealed.go:\n%s", sealedGo)
	}
	if strings.Contains(sealedGo, "math.IsInf") {
		t.Fatalf("sealed.go must not call math.IsInf:\n%s", sealedGo)
	}
	out := buildAndRunModule(t, files, nil)
	for _, want := range []string{"nan_err", "posinf_err", "neginf_err", "finite_ok"} {
		if !strings.Contains(out, want) {
			t.Fatalf("expected %q in output, got:\n%s", want, out)
		}
	}
}

func TestIssue4OptionalNoneEnvTomlDeleteAndToSlash(t *testing.T) {
	t.Parallel()
	files := emitAuditModule(t, "opt_none_env_toml.ire", `
schema EnvCfg @ "cfg\\.env.local" {
  HOST: string
  PORT: int?
}

schema TomlCfg @ "cfg\\settings.toml" {
  title: string
  note: string?
}

flow main() -> Result<Unit, Error>
  read EnvCfg
  write EnvCfg
  read TomlCfg
  write TomlCfg
{
  emit EnvCfg.PORT.set(None)
  emit TomlCfg.note.set(None)
  match EnvCfg.PORT.get()? {
    Some(_) => { print("env_some") }
    None => { print("env_none") }
  }
  match TomlCfg.note.get()? {
    Some(_) => { print("toml_some") }
    None => { print("toml_none") }
  }
  return Ok(Unit)
}
`)
	capsGo := string(files["internal/sealed/caps/caps.go"])
	if !strings.Contains(capsGo, `c.tx.StageDeleteWithWitnesses("main", "EnvCfg", "PORT", origin, wrefs)`) {
		t.Fatalf("expected StageDeleteWithWitnesses for optional .env field:\n%s", capsGo)
	}
	if !strings.Contains(capsGo, `c.tx.StageDeleteWithWitnesses("main", "TomlCfg", "note", origin, wrefs)`) {
		t.Fatalf("expected StageDeleteWithWitnesses for optional .toml field:\n%s", capsGo)
	}
	if !strings.Contains(capsGo, `"cfg/.env.local"`) || !strings.Contains(capsGo, `"cfg/settings.toml"`) {
		t.Fatalf("expected ToSlash normalized paths in caps.go:\n%s", capsGo)
	}

	out := buildAndRunModule(t, files, map[string]string{
		"cfg/.env.local":    "HOST=localhost\nPORT=8080\n",
		"cfg/settings.toml": "title = \"demo\"\nnote = \"remove-me\"\n",
	}, "--dry-run")
	if !strings.Contains(out, "env_none") || !strings.Contains(out, "toml_none") {
		t.Fatalf("expected RYOW None after StageDelete, got:\n%s", out)
	}
	if !strings.Contains(out, `"op": "delete"`) {
		t.Fatalf("expected dry-run plan to contain delete op, got:\n%s", out)
	}
}

func TestIssue4OpaqueTagKeyNoPointerLeak(t *testing.T) {
	t.Parallel()
	files := emitAuditModule(t, "opaque_tagkey.ire", `
opaque type Re = *"regexp".Regexp
opaque type BF = *"math/big".Float

extern pure fn regexp.Compile(expr: string) -> Result<Re, Error> from error as compileRe
extern pure fn math/big.NewFloat(v: float64) -> BF as newBigFloat

tag CheckedRe(r: Re)
tag CheckedBF(f: BF)

flow prepRe(r: Re) produces CheckedRe(r) {
  print("prep_re")
}

flow useRe(r: Re) requires CheckedRe(r) {
  print("use_re")
}

flow prepBF(f: BF) produces CheckedBF(f) {
  print("prep_bf")
}

flow useBF(f: BF) requires CheckedBF(f) {
  print("use_bf")
}

flow main() -> Result<Unit, Error> {
  let r1 = compileRe("^abc$")?
  prepRe(r1)
  useRe(r1)

  let f1 = newBigFloat(1.25)
  prepBF(f1)
  useBF(f1)
  return Ok(Unit)
}
`)
	sealedGo := string(files["internal/sealed/sealed.go"])
	if strings.Contains(sealedGo, "%#v") {
		t.Fatalf("sealed.go still uses pointer-leaking %%#v for *regexp.Regexp or *math/big.Float:\n%s", sealedGo)
	}
	if !strings.Contains(sealedGo, "w.v.String()") || !strings.Contains(sealedGo, "v.Text('p', 0)") {
		t.Fatalf("sealed.go missing value-based TagKey() for *regexp.Regexp / *math/big.Float:\n%s", sealedGo)
	}
	out := buildAndRunModule(t, files, nil)
	if !strings.Contains(out, "use_re") || !strings.Contains(out, "use_bf") {
		t.Fatalf("expected generated module to run with CheckedRe/CheckedBF, got:\n%s", out)
	}

	// Verify two distinct allocations with identical value produce identical TagKey() with no 0x pointer leak,
	// while distinct values/precisions/nil produce distinct TagKey() values.
	files["sealed_tagkey_test.go"] = []byte(`package main
import (
	"math/big"
	"regexp"
	"strings"
	"testing"
	"example.com/auditapp/internal/sealed"
)
func TestTagKeyValues(t *testing.T) {
	t.Parallel()
	re1 := sealed.Wrap_Re(regexp.MustCompile("^abc$"))
	re2 := sealed.Wrap_Re(regexp.MustCompile("^abc$"))
	re3 := sealed.Wrap_Re(regexp.MustCompile("^xyz$"))
	reNil := sealed.Wrap_Re(nil)
	if re1.TagKey() != re2.TagKey() {
		t.Fatalf("distinct *regexp.Regexp allocations with same pattern differ: %q vs %q", re1.TagKey(), re2.TagKey())
	}
	if strings.Contains(re1.TagKey(), "0x") || re1.TagKey() == re3.TagKey() || re1.TagKey() == reNil.TagKey() {
		t.Fatalf("unexpected regexp TagKey: %q vs %q vs %q", re1.TagKey(), re3.TagKey(), reNil.TagKey())
	}
	bf1 := sealed.Wrap_BF(new(big.Float).SetPrec(64).SetFloat64(1.25))
	bf2 := sealed.Wrap_BF(new(big.Float).SetPrec(64).SetFloat64(1.25))
	bfDiffPrec := sealed.Wrap_BF(new(big.Float).SetPrec(128).SetFloat64(1.25))
	bfDiffVal := sealed.Wrap_BF(new(big.Float).SetPrec(64).SetFloat64(2.5))
	if bf1.TagKey() != bf2.TagKey() {
		t.Fatalf("distinct *big.Float allocations with same value/prec differ: %q vs %q", bf1.TagKey(), bf2.TagKey())
	}
	if bf1.TagKey() == bfDiffPrec.TagKey() || bf1.TagKey() == bfDiffVal.TagKey() {
		t.Fatalf("unexpected big.Float TagKey collision: %q vs prec=%q vs val=%q", bf1.TagKey(), bfDiffPrec.TagKey(), bfDiffVal.TagKey())
	}
}
`)
	tmpDir := t.TempDir()
	for rel, data := range files {
		dst := filepath.Join(tmpDir, rel)
		if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(dst, data, 0644); err != nil {
			t.Fatal(err)
		}
	}
	rtSrcDir, err := filepath.Abs(filepath.Join("..", "..", "runtime", "rt"))
	if err != nil {
		t.Fatal(err)
	}
	rtEntries, err := os.ReadDir(rtSrcDir)
	if err != nil {
		t.Fatal(err)
	}
	rtDstDir := filepath.Join(tmpDir, "rt")
	if err := os.MkdirAll(rtDstDir, 0755); err != nil {
		t.Fatal(err)
	}
	for _, ent := range rtEntries {
		if ent.IsDir() || !strings.HasSuffix(ent.Name(), ".go") || strings.HasSuffix(ent.Name(), "_test.go") {
			continue
		}
		b, err := os.ReadFile(filepath.Join(rtSrcDir, ent.Name()))
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(rtDstDir, ent.Name()), b, 0644); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte("module example.com/auditapp\n\ngo 1.22\n"), 0644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "test", "-v", ".")
	cmd.Dir = tmpDir
	if testOut, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go test TagKeyValues failed: %v\n%s", err, string(testOut))
	}
}
