package driver_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"probatio-ire/internal/diag"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
)

func TestRegressionsSoundnessAndCodegen(t *testing.T) {
	t.Parallel()
	t.Run("quoted_union_literal_no_injection", func(t *testing.T) {
		t.Parallel()
		work := t.TempDir()
		rceSrc := `
type Inject = "\", v) + func() string { fmt.Println(\"PWNED\"); return \"x\" }()) //"
fn pureFn() -> string {
  return match Inject.parse("trigger") {
    Ok(v) => v.raw,
    Err(e) => toString(e),
  }
}
entry flow main() {
  print(pureFn())
}
`
		rceFile := filepath.Join(work, "rce.ire")
		rceBin := filepath.Join(work, exeName("rce"))
		_ = os.WriteFile(rceFile, []byte(rceSrc), 0644)
		if ds := driver.Build(rceFile, rceBin); len(ds) > 0 {
			t.Fatalf("quoted literal failed to build: %v", ds)
		}
		out, err := exec.Command(rceBin).CombinedOutput()
		if err != nil {
			t.Fatalf("rce repro exited non-zero: %v\n%s", err, out)
		}
		if strings.Contains(string(out), "PWNED\n") || !strings.Contains(string(out), "is not a valid Inject") {
			t.Fatalf("unexpected output (possible quoting failure):\n%s", out)
		}
	})

	t.Run("float64_nan_rejected", func(t *testing.T) {
		t.Parallel()
		work := t.TempDir()
		nanSrc := `
type Ratio = float64 where 0.0..1.0
fn zero() -> float64 { return 0.0 }
entry flow main() {
  match Ratio.parse(zero() / zero()) {
    Ok(r) => print("ACCEPTED:${r}"),
    Err(e) => print("REJECTED:${e}"),
  }
}
`
		nanFile := filepath.Join(work, "nan.ire")
		nanBin := filepath.Join(work, exeName("nan"))
		_ = os.WriteFile(nanFile, []byte(nanSrc), 0644)
		if ds := driver.Build(nanFile, nanBin); len(ds) > 0 {
			t.Fatalf("nan build failed: %v", ds)
		}
		out, err := exec.Command(nanBin).CombinedOutput()
		if err != nil || !strings.Contains(string(out), "REJECTED:") {
			t.Fatalf("expected REJECTED for NaN, err=%v out=%s", err, out)
		}
	})

	t.Run("break_inside_match_exits_loop", func(t *testing.T) {
		t.Parallel()
		work := t.TempDir()
		brkSrc := `
type Theme = "light" | "dark"
fn dynTrue() -> bool { return true }
entry flow main() {
  var hits = 0
  while hits < 3 {
    hits = hits + 1
    let t: Theme = match dynTrue() {
      true => { break },
      false => "light",
    }
    print(t)
  }
  print("hits=${hits}")
}
`
		brkFile := filepath.Join(work, "brk.ire")
		brkBin := filepath.Join(work, exeName("brk"))
		_ = os.WriteFile(brkFile, []byte(brkSrc), 0644)
		if ds := driver.Build(brkFile, brkBin); len(ds) > 0 {
			t.Fatalf("break-in-match build failed: %v", ds)
		}
		out, err := exec.Command(brkBin).CombinedOutput()
		if err != nil || strings.TrimSpace(string(out)) != "hits=1" {
			t.Fatalf("expected hits=1, err=%v out=%q", err, string(out))
		}
	})

	comboSrc := `
type Env = "dev" | "prod"
type NonEmpty = string where nonempty
type Ratio = float64 where 0.0..1.0
struct Box { env: Env, count: int }
const X = "FROM_CONST"
const N = 10
schema S @ "s.json" {
  a.b: int?
  a__b: int?
}
tag Verified
extern pure fn strings.TrimSpace(s: string) -> string as unusedTrim

fn pick(b: bool) -> int {
  match b {
    true => { return 1 },
    false => { return 2 },
  }
}

flow verify() -> Result<string, Error> produces Verified {
  return Ok("ok")
}

flow afterVerify() -> string requires Verified {
  return "verified"
}

entry flow main() -> Result<Unit, Error> {
  let N = N + 1
  let N = N + 1
  let fromMatch = match Some("FROM_MATCH") {
    Some(X) => X,
    None => "none",
  }
  let v = match verify() {
    Ok(s) => s,
    Err(e) => { return Err(e) },
  }
  let tagOut = afterVerify()
  var branch = "init"
  if false {
    branch = "a"
  } else if true && pick(true) == 1 {
    branch = "bc"
  }
  let opt: string? = Some("hi")
  var optInfo = ""
  if opt != None && opt == "hi" {
    optInfo = "${opt}:${len(opt)}"
  }
  let optNum: int? = Some(41)
  var sum = 0
  if optNum != None {
    sum = optNum + 1
  }
  let e: Env = "dev"
  let neOpt: NonEmpty? = e
  let noneEnv: Env? = None
  if toString(Some("x")) != "Some(x)" { return Err(error("bad Some String")) }
  let m: Map<string, int> = match true {
    true => {},
    false => {"k": 1},
  }
  let bx = Box { env: "dev", count: 7 }
  print("${X}|${fromMatch}|${N}|${v}|${tagOut}|${branch}|${optInfo}|${sum}|${neOpt}|${noneEnv}|${m.len()}|${bx}")
  return Ok(unit())
}
`
	t.Run("shadowing_narrowing_tags_and_structs", func(t *testing.T) {
		t.Parallel()
		work := t.TempDir()
		comboFile := filepath.Join(work, "combo.ire")
		comboBin := filepath.Join(work, exeName("combo"))
		_ = os.WriteFile(comboFile, []byte(comboSrc), 0644)
		if ds := driver.Build(comboFile, comboBin); len(ds) > 0 {
			t.Fatalf("combo build failed: %v", ds)
		}
		out, err := exec.Command(comboBin).CombinedOutput()
		want := "FROM_CONST|FROM_MATCH|12|ok|verified|bc|hi:2|42|dev|None|0|Box{env: dev, count: 7}"
		if err != nil || strings.TrimSpace(string(out)) != want {
			t.Fatalf("combo mismatch:\n err: %v\n got: %q\nwant: %q", err, strings.TrimSpace(string(out)), want)
		}
	})

	t.Run("manifest_json_zero_bound_and_no_html_escape", func(t *testing.T) {
		work := t.TempDir()
		comboFile := filepath.Join(work, "combo.ire")
		_ = os.WriteFile(comboFile, []byte(comboSrc), 0644)
		cp, ds := driver.Check(comboFile)
		if len(ds) > 0 {
			t.Fatal(ds)
		}
		mb, err := manifest.FormatJSON(manifest.Build(cp))
		if err != nil {
			t.Fatal(err)
		}
		ms := string(mb)
		if !strings.Contains(ms, `"min_flt": 0`) {
			t.Fatalf("expected explicit min_flt: 0 in manifest JSON:\n%s", ms)
		}
		if strings.Contains(ms, `\u003c`) || strings.Contains(ms, `\u003e`) {
			t.Fatalf("manifest JSON should not HTML-escape angle brackets:\n%s", ms)
		}
	})

	t.Run("optional_read_broken_json_returns_err", func(t *testing.T) {
		t.Parallel()
		work := t.TempDir()
		badFile := filepath.Join(work, "missing required field.json")
		_ = os.WriteFile(badFile, []byte("{BROKEN"), 0644)
		optSrc := `
schema C @ "missing required field.json" {
  a: string?
}
entry flow main() read C.a {
  match C.a.get() {
    Ok(_) => { print("Ok") }
    Err(e) => { print("Err(${e})") }
  }
}
`
		optFile := filepath.Join(work, "opt.ire")
		optBin := filepath.Join(work, exeName("opt"))
		_ = os.WriteFile(optFile, []byte(optSrc), 0644)
		if ds := driver.Build(optFile, optBin); len(ds) > 0 {
			t.Fatalf("opt build failed: %v", ds)
		}
		cmd := exec.Command(optBin)
		cmd.Dir = work
		out, err := cmd.CombinedOutput()
		if err != nil || !strings.HasPrefix(strings.TrimSpace(string(out)), "Err(") {
			t.Fatalf("expected Err(...) for broken JSON file, err=%v out=%q", err, string(out))
		}
	})

	t.Run("strict_trace_rejects_dup_keys_and_bad_path", func(t *testing.T) {
		work := t.TempDir()
		comboFile := filepath.Join(work, "combo.ire")
		_ = os.WriteFile(comboFile, []byte(comboSrc), 0644)
		cp, ds := driver.Check(comboFile)
		if len(ds) > 0 {
			t.Fatal(ds)
		}
		dupTrace := filepath.Join(work, "dup_trace.json")
		_ = os.WriteFile(dupTrace, []byte(`{"events":[],"events":[]}`), 0644)
		if _, err := manifest.CheckTrace(cp, dupTrace); err == nil {
			t.Fatalf("expected CheckTrace to reject duplicate JSON keys")
		}
		badKeyTrace := filepath.Join(work, "bad_key_trace.json")
		_ = os.WriteFile(badKeyTrace, []byte(`{"events":[{"sequence":1,"flow":"main","operation":"read","schema":"S","key":"a..b","origin":"x:1","result":"success"}]}`), 0644)
		if _, err := manifest.CheckTrace(cp, badKeyTrace); err == nil {
			t.Fatalf("expected CheckTrace to reject invalid dotted key path")
		}
	})
}

func TestRegressionsCheckerRejections(t *testing.T) {
	t.Parallel()
	cases := map[string]struct {
		src  string
		code string
		cat  diag.Category
	}{
		"shadow_const_param": {
			src: `
type Theme = "light" | "dark"
const X = "dark"
fn forge(X: string) -> Theme { return X }
`,
			code: "E_UNVERIFIED",
			cat:  diag.CatCodeFix,
		},
		"if_constval_bypass": {
			src: `
type Theme = "light" | "dark"
fn b() -> bool { return true }
flow main() {
  var s = "light"
  if b() { s = "BAD" }
  let t: Theme = s
  print(t)
}
`,
			code: "E_UNVERIFIED",
			cat:  diag.CatCodeFix,
		},
		"block_option_mutation": {
			src: `
flow main() {
  var x: string? = Some("hi")
  { x = None }
  let y: string = x
  print(y)
}
`,
			code: "E_NULL_SAFETY",
			cat:  diag.CatCodeFix,
		},
		"shadow_if_option_leak": {
			src: `
fn b() -> bool { return true }
flow main() {
  let x: string? = None
  if b() { let x: string? = Some("a") } else { let x: string? = Some("b") }
  let y: string = x
  print(y)
}
`,
			code: "E_NULL_SAFETY",
			cat:  diag.CatCodeFix,
		},
		"tag_order_in_args": {
			src: `
tag Auth
flow secret() -> int requires Auth { return 1 }
flow auth(x: int) -> int produces Auth { return x }
flow main() { let _ = auth(secret()) }
`,
			code: "E_FLOW_ORDER",
			cat:  diag.CatCodeFix,
		},
		"main_requires_tag": {
			src: `
tag Auth
flow main() requires Auth {}
`,
			code: "E_MAIN_SIG",
			cat:  diag.CatContractChange,
		},
		"loop_mutated_in_match_expr": {
			src: `
flow main() {
  var x: string? = Some("ok")
  for i in [1, 2] {
    let s: string = x
    print(s)
    let _ = match i { 1 => { x = None; continue }, _ => 0 }
  }
}
`,
			code: "E_NULL_SAFETY",
			cat:  diag.CatCodeFix,
		},
		"int_float_range": {
			src:  `type P = int where 1.0..5.0`,
			code: "E_CONSTRAINT_TYPE",
			cat:  diag.CatCodeFix,
		},
		"string_float_len": {
			src:  `type S = string where len(1.5..5.5)`,
			code: "E_CONSTRAINT_TYPE",
			cat:  diag.CatCodeFix,
		},
		"eq_list": {
			src:  `fn f() -> bool { return [1, 2] == [1, 2] }`,
			code: "E_OP_TYPE",
			cat:  diag.CatCodeFix,
		},
		"recursive_struct_result": {
			src:  `struct Node { next: Result<Node, Error> }`,
			code: "E_RECURSIVE_STRUCT",
			cat:  diag.CatCodeFix,
		},
		"extern_empty_pkg": {
			src:  `extern pure fn "".Foo() -> string as foo`,
			code: "E_FFI_PKG",
			cat:  diag.CatContractChange,
		},
		"schema_prefix_overlap": {
			src: `
schema C @ "c.json" {
  a: int
  a.b: string
}
`,
			code: "E_SCHEMA_OVERLAP",
			cat:  diag.CatCodeFix,
		},
		"unclosed_block_comment": {
			src: `
flow main() {}
/* unclosed
`,
			code: "E_LEX",
			cat:  diag.CatCodeFix,
		},
		"if_as_expr": {
			src: `
fn f(b: bool) -> int {
  let x = if b { 1 } else { 2 }
  return x
}
`,
			code: "E_PARSE",
			cat:  diag.CatCodeFix,
		},
	}
	work := t.TempDir()
	for name, tc := range cases {
		t.Run(name, func(t *testing.T) {
			p := filepath.Join(work, name+".ire")
			_ = os.WriteFile(p, []byte(tc.src), 0644)
			_, ds := driver.Check(p)
			assertDiagCode(t, ds, tc.code, tc.cat)
		})
	}
}
