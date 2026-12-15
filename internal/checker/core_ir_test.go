package checker

import (
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/parser"
)

func mustParseForCore(t *testing.T, src string) (*CheckedProgram, []string) {
	t.Helper()
	f, pdiags := parser.ParseSource("core_ir_test.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("unexpected parse diags: %+v", pdiags)
	}
	cp, cdiags := Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("unexpected check diags: %+v", cdiags)
	}
	if cp.Core == nil {
		t.Fatalf("expected cp.Core to be non-nil")
	}
	verrs := ValidateCoreProgram(cp, cp.Core)
	if len(verrs) > 0 {
		t.Fatalf("ValidateCoreProgram failed: %v", verrs)
	}
	return cp, verrs
}

func TestCoreIRShortCircuitIsolation(t *testing.T) {
	src := `
tag Tok

flow step() -> Result<bool, Error> produces Tok {
  return Ok(true)
}

flow check(flag: bool, denom: int) -> Result<bool, Error> {
  let a = flag && step()?
  let b = flag || (100 / denom) > 1
  return Ok(a && b)
}
`
	cp, _ := mustParseForCore(t, src)
	cf := cp.Core.Funcs["check"]
	if cf == nil {
		t.Fatalf("missing CoreFunc for check")
	}

	var scCount int
	for _, st := range cf.Body {
		if st.Op == CoreOpCall && st.Text == "step" {
			t.Fatalf("step() must be isolated inside RHSPrep of CoreOpShortCircuit, not top-level")
		}
		if st.Op == CoreOpBinary && st.Text == "/" {
			t.Fatalf("division in RHS of || must be isolated inside RHSPrep of CoreOpShortCircuit, not top-level")
		}
		if st.Op == CoreOpShortCircuit {
			scCount++
			if st.Dest == "" || len(st.Args) != 2 {
				t.Fatalf("invalid CoreOpShortCircuit shape: %+v", st)
			}
			if len(st.RHSPrep) == 0 && scCount <= 2 {
				t.Fatalf("expected non-empty RHSPrep for short-circuit #%d", scCount)
			}
		}
	}
	if scCount != 3 {
		t.Fatalf("expected 3 CoreOpShortCircuit ops, got %d", scCount)
	}

	// Verify step() is inside first short-circuit's RHSPrep with DirectLive = true.
	var firstSC *CoreStmt
	for i := range cf.Body {
		if cf.Body[i].Op == CoreOpShortCircuit {
			firstSC = &cf.Body[i]
			break
		}
	}
	foundStep := false
	for _, rs := range firstSC.RHSPrep {
		if rs.Op == CoreOpCall && rs.Text == "step" && rs.CallKind == CoreCallFlow && rs.DirectLive {
			foundStep = true
		}
	}
	if !foundStep {
		t.Fatalf("expected step() in first CoreOpShortCircuit.RHSPrep with CoreCallFlow and DirectLive=true, got %+v", firstSC.RHSPrep)
	}
}

func TestCoreIRLocalMethodCallsPreserveReceiver(t *testing.T) {
	src := `
struct Box {
  items: List<string>
}

schema Cfg @ "cfg.json" {
  name: string
}

fn useMethods(xs: List<string>, m: Map<string, int>, b: Box) -> int {
  let n1 = xs.len()
  let n2 = b.items.len()
  let m2 = m.set("k", 42)
  let has = m2.has("k")
  if has {
    return n1 + n2
  }
  return 0
}

flow useView() -> Result<bool, Error> read Cfg.name {
  let v = Cfg.view("name")?
  return Ok(v.has("name"))
}
`
	cp, _ := mustParseForCore(t, src)

	cf := cp.Core.Funcs["useMethods"]
	methodCount := 0
	for _, st := range cf.Body {
		if st.Op == CoreOpCall && st.CallKind == CoreCallMethod {
			methodCount++
			if len(st.Args) < 1 {
				t.Fatalf("method %q missing receiver arg: %+v", st.Text, st)
			}
			if st.Text == "len" && st.Args[0].Kind != CoreAtomSym && st.Args[0].Kind != CoreAtomTemp {
				t.Fatalf("expected Sym or Temp receiver for .len(), got %+v", st.Args[0])
			}
			if st.Text == "set" && len(st.Args) != 3 {
				t.Fatalf("expected 3 args (recv, key, val) for Map.set, got %d", len(st.Args))
			}
		}
	}
	if methodCount != 4 {
		t.Fatalf("expected 4 CoreCallMethod ops in useMethods, got %d", methodCount)
	}

	vf := cp.Core.Funcs["useView"]
	sawView := false
	sawHas := false
	for _, st := range vf.Body {
		if st.Op == CoreOpCall {
			if st.CallKind == CoreCallSchemaView && st.Schema == "Cfg" && len(st.Allow) == 1 && st.Allow[0] == "name" {
				sawView = true
			}
			if st.CallKind == CoreCallMethod && st.Text == "has" && len(st.Args) == 2 && st.Args[0].Kind == CoreAtomSym {
				sawHas = true
			}
		}
	}
	if !sawView || !sawHas {
		t.Fatalf("expected SchemaView (%v) and JsonView.has (%v)", sawView, sawHas)
	}
}

func TestCoreIRTagTransitionsEmitMatchLoopsAndTry(t *testing.T) {
	src := `
type Pct = int where 0..100

schema Flags @ "flags.json" {
  pct: int
}

tag Verified

flow verify() -> Result<Unit, Error> read Flags.pct produces Verified {
  let p = Flags.pct.get()?
  if p < 0 {
    return Err(error("neg"))
  }
  return Ok(Unit)
}

flow apply(items: List<string>, n: Pct) -> Result<Unit, Error> read Flags.pct write Flags {
  let r = verify()
  match r {
    Ok(_) => {
      var i = 0
      while i < 2 {
        i = i + 1
        if i == 1 {
          continue
        }
        break
      }
      for item in items {
        emit Flags.setDynamic(item, jsonStr("ok"))
      }
      emit Flags.pct.set(n)
    }
    Err(e) => {
      let _ = e
    }
  }
  return Ok(Unit)
}
`
	cp, _ := mustParseForCore(t, src)

	vf := cp.Core.Funcs["verify"]
	sawSchemaRead := false
	sawTry := false
	for _, st := range vf.Body {
		if st.Op == CoreOpSchemaRead && st.Schema == "Flags" && st.Key == "pct" {
			sawSchemaRead = true
		}
		if st.Op == CoreOpTry && st.Origin == "" && len(st.Args) == 1 {
			sawTry = true
		}
	}
	if !sawSchemaRead || !sawTry {
		t.Fatalf("expected CoreOpSchemaRead (%v) and CoreOpTry (%v)", sawSchemaRead, sawTry)
	}

	af := cp.Core.Funcs["apply"]
	sawDeferred := false
	sawMatchTransfer := false
	sawWhile := false
	sawForIn := false
	sawEmitSet := false
	sawEmitDyn := false
	for _, st := range af.Body {
		if st.Op == CoreOpCall && st.Text == "verify" && len(st.DeferredTarget) > 0 {
			sawDeferred = true
		}
		if st.Op == CoreOpMatch && len(st.TransferredTags) > 0 {
			sawMatchTransfer = true
			for _, arm := range st.Arms {
				for _, bst := range arm.Body {
					if bst.Op == CoreOpWhile {
						sawWhile = true
					}
					if bst.Op == CoreOpForIn {
						sawForIn = true
						for _, fst := range bst.Body {
							if fst.Op == CoreOpEmit && fst.EmitKind == ast.EmitSetDynamic {
								sawEmitDyn = true
							}
						}
					}
					if bst.Op == CoreOpEmit && bst.EmitKind == ast.EmitSet && bst.Schema == "Flags" && bst.Key == "pct" {
						sawEmitSet = true
					}
				}
			}
		}
	}
	if !sawDeferred || !sawMatchTransfer || !sawWhile || !sawForIn || !sawEmitSet || !sawEmitDyn {
		t.Fatalf("missing expected Core IR nodes: deferred=%v matchTransfer=%v while=%v forIn=%v emitSet=%v emitDyn=%v",
			sawDeferred, sawMatchTransfer, sawWhile, sawForIn, sawEmitSet, sawEmitDyn)
	}
}

func TestCoreIRBuiltEvenOnCheckErrors(t *testing.T) {
	src := `
tag Tok

flow spend() consumes Tok {}

flow bad() {
  spend()
}
`
	f, pdiags := parser.ParseSource("err_core.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("unexpected parse diags: %+v", pdiags)
	}
	cp, cdiags := Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) == 0 {
		t.Fatalf("expected E_FLOW_ORDER diagnostic")
	}
	if cp.Core == nil || cp.Core.Funcs["bad"] == nil {
		t.Fatalf("expected CoreProgram to be built even when diagnostics are present")
	}
	if verrs := ValidateCoreProgram(cp, cp.Core); len(verrs) > 0 {
		t.Fatalf("ValidateCoreProgram failed on error program: %v", verrs)
	}
}

func TestValidateCoreProgramRejectsCorruptIR(t *testing.T) {
	// 1. Short-circuit operator inside CoreOpBinary
	badBin := &CoreProgram{
		FuncOrder: []string{"f"},
		Funcs: map[string]*CoreFunc{
			"f": {
				Name: "f",
				Body: []CoreStmt{{
					Op:   CoreOpBinary,
					Dest: "$t1",
					Text: "&&",
					Args: []CoreAtom{{Kind: CoreAtomLit}, {Kind: CoreAtomLit}},
				}},
			},
		},
	}
	if errs := ValidateCoreProgram(nil, badBin); len(errs) == 0 || !strings.Contains(errs[0], "CoreOpBinary") {
		t.Fatalf("expected CoreOpBinary violation, got %v", errs)
	}

	// 2. Method call missing receiver
	badMethod := &CoreProgram{
		FuncOrder: []string{"f"},
		Funcs: map[string]*CoreFunc{
			"f": {
				Name: "f",
				Body: []CoreStmt{{
					Op:       CoreOpCall,
					Dest:     "$t1",
					Text:     "len",
					CallKind: CoreCallMethod,
				}},
			},
		},
	}
	if errs := ValidateCoreProgram(nil, badMethod); len(errs) == 0 || !strings.Contains(errs[0], "receiver") {
		t.Fatalf("expected method receiver violation, got %v", errs)
	}

	// 3. Use-before-def of temp
	badTemp := &CoreProgram{
		FuncOrder: []string{"f"},
		Funcs: map[string]*CoreFunc{
			"f": {
				Name: "f",
				Body: []CoreStmt{{
					Op:   CoreOpReturn,
					Args: []CoreAtom{{Kind: CoreAtomTemp, Name: "$t99"}},
				}},
			},
		},
	}
	if errs := ValidateCoreProgram(nil, badTemp); len(errs) == 0 || !strings.Contains(errs[0], "used before definition") {
		t.Fatalf("expected use-before-def violation, got %v", errs)
	}
}
