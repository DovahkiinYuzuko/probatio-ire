package checker

import (
	"fmt"
	"probatio-ire/internal/ast"
)

// ValidateCoreProgram checks structural invariants of prog and returns a list of
// human-readable violation messages (empty when valid).
func ValidateCoreProgram(cp *CheckedProgram, prog *CoreProgram) []string {
	var errs []string
	if prog == nil {
		return []string{"CoreProgram is nil"}
	}
	if len(prog.FuncOrder) != len(prog.Funcs) {
		errs = append(errs, fmt.Sprintf("FuncOrder length (%d) != Funcs length (%d)", len(prog.FuncOrder), len(prog.Funcs)))
	}
	seenOrder := make(map[string]bool, len(prog.FuncOrder))
	for _, fn := range prog.FuncOrder {
		if seenOrder[fn] {
			errs = append(errs, fmt.Sprintf("duplicate function %q in FuncOrder", fn))
			continue
		}
		seenOrder[fn] = true
		if prog.Funcs[fn] == nil {
			errs = append(errs, fmt.Sprintf("function %q in FuncOrder is missing from Funcs", fn))
		}
	}
	for fn := range prog.Funcs {
		if !seenOrder[fn] {
			errs = append(errs, fmt.Sprintf("function %q in Funcs is missing from FuncOrder", fn))
		}
	}
	_ = cp

	cloneTemps := func(src map[string]bool) map[string]bool {
		dst := make(map[string]bool, len(src))
		for k, v := range src {
			dst[k] = v
		}
		return dst
	}

	var validateStmts func(fnName string, stmts []CoreStmt, temps map[string]bool)
	checkAtom := func(fnName string, st CoreStmt, a CoreAtom, temps map[string]bool) {
		if a.Kind == CoreAtomTemp {
			if a.Name == "" || !temps[a.Name] {
				errs = append(errs, fmt.Sprintf("%s: temp %q used before definition in op %d", fnName, a.Name, st.Op))
			}
			if a.Coercion.Kind != CoerceNone {
				errs = append(errs, fmt.Sprintf("%s: CoreAtomTemp %q must not carry Coercion (belongs on defining CoreStmt)", fnName, a.Name))
			}
		}
	}

	validateStmts = func(fnName string, stmts []CoreStmt, temps map[string]bool) {
		for _, st := range stmts {
			switch st.Op {
			case CoreOpShortCircuit:
				if len(st.Args) >= 1 {
					checkAtom(fnName, st, st.Args[0], temps)
				}
			case CoreOpWhile:
				// Condition atom is evaluated after LoopPrep; checked inside the CoreOpWhile case below.
			default:
				for _, a := range st.Args {
					checkAtom(fnName, st, a, temps)
				}
			}
			switch st.Op {
			case CoreOpBinary:
				if st.Text == "&&" || st.Text == "||" {
					errs = append(errs, fmt.Sprintf("%s: CoreOpBinary must not contain short-circuit operator %q", fnName, st.Text))
				}
				if len(st.Args) != 2 {
					errs = append(errs, fmt.Sprintf("%s: CoreOpBinary %q expects 2 args, got %d", fnName, st.Text, len(st.Args)))
				}
			case CoreOpShortCircuit:
				if st.Text != "&&" && st.Text != "||" {
					errs = append(errs, fmt.Sprintf("%s: CoreOpShortCircuit has invalid operator %q", fnName, st.Text))
				}
				if len(st.Args) != 2 {
					errs = append(errs, fmt.Sprintf("%s: CoreOpShortCircuit expects 2 args, got %d", fnName, len(st.Args)))
				}
				rhsTemps := cloneTemps(temps)
				validateStmts(fnName, st.RHSPrep, rhsTemps)
				if len(st.Args) == 2 {
					checkAtom(fnName, st, st.Args[1], rhsTemps)
				}
			case CoreOpCall:
				if st.CallKind == CoreCallMethod {
					if len(st.Args) < 1 {
						errs = append(errs, fmt.Sprintf("%s: CoreCallMethod %q missing receiver arg", fnName, st.Text))
					} else if st.Args[0].Kind == CoreAtomUnit {
						errs = append(errs, fmt.Sprintf("%s: CoreCallMethod %q has Unit receiver", fnName, st.Text))
					}
				}
			case CoreOpSchemaRead:
				if st.Schema == "" || st.Key == "" {
					errs = append(errs, fmt.Sprintf("%s: CoreOpSchemaRead missing Schema or Key", fnName))
				}
			case CoreOpEmit:
				switch st.EmitKind {
				case ast.EmitSet:
					if len(st.Args) != 1 {
						errs = append(errs, fmt.Sprintf("%s: EmitSet expects 1 arg, got %d", fnName, len(st.Args)))
					}
				case ast.EmitSetDynamic:
					if len(st.Args) != 2 {
						errs = append(errs, fmt.Sprintf("%s: EmitSetDynamic expects 2 args, got %d", fnName, len(st.Args)))
					}
				case ast.EmitDeleteDynamic:
					if len(st.Args) != 1 {
						errs = append(errs, fmt.Sprintf("%s: EmitDeleteDynamic expects 1 arg, got %d", fnName, len(st.Args)))
					}
				}
			case CoreOpTry:
				if len(st.Args) != 1 {
					errs = append(errs, fmt.Sprintf("%s: CoreOpTry expects 1 arg, got %d", fnName, len(st.Args)))
				}
			case CoreOpBlock:
				validateStmts(fnName, st.Body, cloneTemps(temps))
			case CoreOpIf:
				for _, br := range st.Branches {
					brTemps := cloneTemps(temps)
					validateStmts(fnName, br.Prep, brTemps)
					checkAtom(fnName, st, br.Cond, brTemps)
					validateStmts(fnName, br.Body, cloneTemps(brTemps))
				}
				validateStmts(fnName, st.Else, cloneTemps(temps))
			case CoreOpWhile:
				loopTemps := cloneTemps(temps)
				validateStmts(fnName, st.LoopPrep, loopTemps)
				if len(st.Args) == 1 {
					checkAtom(fnName, st, st.Args[0], loopTemps)
				}
				validateStmts(fnName, st.Body, cloneTemps(loopTemps))
			case CoreOpForIn:
				validateStmts(fnName, st.Body, cloneTemps(temps))
			case CoreOpMatch:
				if st.ValueMode && st.Dest == "" {
					errs = append(errs, fmt.Sprintf("%s: value-mode CoreOpMatch missing Dest", fnName))
				}
				for _, arm := range st.Arms {
					armTemps := cloneTemps(temps)
					validateStmts(fnName, arm.Body, armTemps)
					if arm.Result != nil {
						checkAtom(fnName, st, *arm.Result, armTemps)
					}
				}
			}
			// Wait: for CoreOpShortCircuit, Args[1] is evaluated AFTER RHSPrep, so the initial
			// Args check above should skip Args[1] on CoreOpShortCircuit; instead we already checked
			// Args[1] against rhsTemps inside the CoreOpShortCircuit case.
			if st.Dest != "" && st.Op != CoreOpBind && st.Op != CoreOpAssign {
				temps[st.Dest] = true
			}
		}
	}

	for _, fnName := range prog.FuncOrder {
		cf := prog.Funcs[fnName]
		if cf == nil {
			continue
		}
		validateStmts(fnName, cf.Body, make(map[string]bool))
	}
	return errs
}
