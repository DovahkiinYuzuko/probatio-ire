// Package prove implements Quint-style finite-state BFS model checking over
// Probatio Ire flow proof-tag transition graphs, plus shortest counterexample
// trace extraction for intraprocedural gate-bypass and double-consume errors,
// interval arithmetic summary rollups, and optional external SMT solver checks.
package prove

import (
	"context"
	"fmt"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/query"
	"probatio-ire/internal/smt"
	"sort"
	"strings"
)

const (
	DefaultMaxSteps  = 64
	DefaultMaxStates = 10000
)

// Options configures `probatio-ire prove`.
type Options struct {
	MaxSteps  int
	MaxStates int
	Solver    string     // empty disables external SMT solver
	Forbid    [][]string // forbidden simultaneous proof-tag tuples
	Goal      string     // optional flow or tag name for reverse goal synthesis
}

// Finding represents a property failure or boundedness notice emitted by Prove.
type Finding struct {
	Severity string   `json:"severity"` // "FAIL" or "UNVERIFIED"
	Code     string   `json:"code"`     // GATE_BYPASS, DOUBLE_CONSUME, UNREACHABLE_TAG, UNREACHABLE_FLOW, DEADLOCK_STATE, SEARCH_BOUNDED, SMT_COUNTEREXAMPLE
	Subject  string   `json:"subject"`
	Message  string   `json:"message"`
	Hint     string   `json:"hint,omitempty"`
	Trace    []string `json:"trace,omitempty"`
}

// IntervalSummary aggregates static int64 overflow checking outcomes.
type IntervalSummary struct {
	Proved         int `json:"proved"`
	RuntimeChecked int `json:"runtime_checked"`
	Failed         int `json:"failed"`
}

// ModelCheckStats records state-space exploration metrics.
type ModelCheckStats struct {
	StatesExplored      int      `json:"states_explored"`
	MaxDepthReached     int      `json:"max_depth_reached"`
	Bounded             bool     `json:"bounded"`
	BoundTagsAbstracted bool     `json:"bound_tags_abstracted"`
	ReachableTags       []string `json:"reachable_tags"`
	UnreachableTags     []string `json:"unreachable_tags,omitempty"`
	ReachableFlows      []string `json:"reachable_flows"`
	UnreachableFlows    []string `json:"unreachable_flows,omitempty"`
	DeadlockStateCount  int      `json:"deadlock_state_count"`
}

// VerificationScope explicitly documents what `probatio-ire prove` verified
// in this run and what remains outside its verification boundary.
type VerificationScope struct {
	Checked    []string `json:"checked"`
	NotChecked []string `json:"not_checked"`
}

// Report is the full structured output of `probatio-ire prove`.
type Report struct {
	Target         string                     `json:"target"`
	Verdict        string                     `json:"verdict"` // "PASS", "FAIL", "UNVERIFIED"
	Scope          VerificationScope          `json:"scope"`
	ModelCheck     ModelCheckStats            `json:"model_check"`
	TerminalStates int                        `json:"terminal_states,omitempty"`
	Interval       IntervalSummary            `json:"interval"`
	ArithOps       []checker.ArithCheckRecord `json:"arith_ops,omitempty"`
	Solver         string                     `json:"solver,omitempty"`
	SMT            []smt.FuncResult           `json:"smt,omitempty"`
	SMTUnits       []*smt.FuncUnit            `json:"-"`
	TagProofs      []smt.TagProofResult       `json:"tag_proofs,omitempty"`
	GoalPlan       *SynthResult               `json:"goal_plan,omitempty"`
	Findings       []Finding                  `json:"findings"`
}

// Run executes finite-state tag transition model checking, per-flow intraprocedural
// path BFS, interval rollup, and optional SMT-LIB2 solver checking.
func Run(ctx context.Context, target string, cp *checker.CheckedProgram, opts Options) Report {
	if opts.MaxSteps <= 0 {
		opts.MaxSteps = DefaultMaxSteps
	}
	if opts.MaxStates <= 0 {
		opts.MaxStates = DefaultMaxStates
	}
	rep := Report{
		Target:   target,
		Findings: []Finding{},
		Solver:   opts.Solver,
		ArithOps: cp.CheckedOps,
	}

	// 1. Interval arithmetic summary
	for _, rec := range cp.CheckedOps {
		switch rec.Status {
		case "PROVED":
			rep.Interval.Proved++
		case "FAIL":
			rep.Interval.Failed++
			rep.Findings = append(rep.Findings, Finding{
				Severity: "FAIL",
				Code:     "ARITH_ALWAYS_TRAPS",
				Subject:  fmt.Sprintf("%s (%s:%d)", rec.Func, rec.File, rec.Line),
				Message:  fmt.Sprintf("integer operation %q always overflows or divides by zero", rec.Op),
			})
		default:
			rep.Interval.RuntimeChecked++
		}
	}

	// 2. Global Quint-style BFS over declared flow proof-tag protocol
	runGlobalTagBFS(cp, opts, &rep)

	// 2b. Optional reverse goal synthesis
	if strings.TrimSpace(opts.Goal) != "" {
		sp := Synthesize(cp, opts.Goal, nil, opts)
		rep.GoalPlan = &sp
		if !sp.Reachable {
			if sp.Bounded && sp.Error == "" {
				rep.Findings = append(rep.Findings, Finding{
					Severity: "UNVERIFIED",
					Code:     "GOAL_SEARCH_BOUNDED",
					Subject:  sp.Goal,
					Message:  fmt.Sprintf("goal %q not reached within search bound (max_steps=%d, max_states=%d)", sp.Goal, opts.MaxSteps, opts.MaxStates),
				})
			} else {
				msg := fmt.Sprintf("goal %s %q is unreachable from {}", sp.GoalKind, sp.Goal)
				if sp.Error != "" {
					msg = sp.Error
				}
				rep.Findings = append(rep.Findings, Finding{
					Severity: "FAIL",
					Code:     "GOAL_UNREACHABLE",
					Subject:  sp.Goal,
					Message:  msg,
				})
			}
		}
	}

	// 3. Per-flow intraprocedural BFS for shortest gate-bypass & double-consume traces
	runIntraproceduralBFS(cp, opts, &rep)

	// 3b. Predicate-carrying proof tags (`tag Name(...) proves (<expr>)`)
	if opts.Solver != "" && !smt.IsLeanBVSolver(opts.Solver) && !smt.HasSolverPool(ctx, opts.Solver) {
		pool := smt.NewSolverPool(opts.Solver, 0)
		defer pool.Close()
		ctx = smt.WithSolverPool(ctx, pool)
	}
	rep.TagProofs = query.FromContext(ctx).CheckTagProofs(ctx, cp, opts.Solver)
	for _, tp := range rep.TagProofs {
		switch tp.Status {
		case "COUNTEREXAMPLE":
			var trace []string
			var ks []string
			for k := range tp.Counterexample {
				ks = append(ks, k)
			}
			sort.Strings(ks)
			for _, k := range ks {
				trace = append(trace, fmt.Sprintf("%s = %s", k, tp.Counterexample[k]))
			}
			msg := fmt.Sprintf("flow %q does not guarantee %s proves (%s)", tp.Flow, tp.Tag, tp.Predicate)
			if tp.Detail != "" {
				msg += ": " + tp.Detail
			}
			rep.Findings = append(rep.Findings, Finding{
				Severity: "FAIL",
				Code:     "TAG_PROOF_COUNTEREXAMPLE",
				Subject:  fmt.Sprintf("%s -> %s (%s:%d)", tp.Flow, tp.Tag, tp.File, tp.Line),
				Message:  msg,
				Trace:    trace,
			})
		case "UNVERIFIED":
			msg := fmt.Sprintf("tag proof %s proves (%s) is unverified", tp.Tag, tp.Predicate)
			if tp.Detail != "" {
				msg += ": " + tp.Detail
			}
			rep.Findings = append(rep.Findings, Finding{
				Severity: "UNVERIFIED",
				Code:     "TAG_PROOF_UNVERIFIED",
				Subject:  fmt.Sprintf("%s -> %s (%s:%d)", tp.Flow, tp.Tag, tp.File, tp.Line),
				Message:  msg,
			})
		}
	}

	// 4. Optional external SMT-LIB2 solver discharge for pure functions
	if opts.Solver != "" {
		units := smt.EmitProgram(cp)
		rep.SMTUnits = units
		results := smt.CheckUnits(ctx, opts.Solver, units)
		rep.SMT = append(rep.SMT, results...)
		for _, fr := range results {
			if fr.Status == "COUNTEREXAMPLE" {
				for _, vr := range fr.Results {
					if vr.Status == "COUNTEREXAMPLE" {
						var trace []string
						var ks []string
						for k := range vr.Counterexample {
							ks = append(ks, k)
						}
						sort.Strings(ks)
						for _, k := range ks {
							trace = append(trace, fmt.Sprintf("%s = %s", k, vr.Counterexample[k]))
						}
						rep.Findings = append(rep.Findings, Finding{
							Severity: "FAIL",
							Code:     "SMT_COUNTEREXAMPLE",
							Subject:  fmt.Sprintf("%s (%s:%d)", fr.Name, vr.File, vr.Line),
							Message:  fmt.Sprintf("solver counterexample found for %s (%s)", vr.ID, vr.Op),
							Trace:    trace,
						})
					}
				}
			} else if fr.Status != "PROVED" {
				msg := fmt.Sprintf("solver status %s for pure function %s", fr.Status, fr.Name)
				if len(fr.Reasons) > 0 {
					msg += ": " + strings.Join(fr.Reasons, "; ")
				} else {
					var details []string
					for _, vr := range fr.Results {
						if vr.Status != "PROVED" {
							if vr.Detail != "" {
								details = append(details, fmt.Sprintf("%s: %s", vr.ID, vr.Detail))
							} else {
								details = append(details, fmt.Sprintf("%s: %s", vr.ID, vr.Status))
							}
						}
					}
					if len(details) > 0 {
						msg += ": " + strings.Join(details, "; ")
					}
				}
				rep.Findings = append(rep.Findings, Finding{
					Severity: "UNVERIFIED",
					Code:     "SMT_UNVERIFIED",
					Subject:  fr.Name,
					Message:  msg,
				})
			}
		}
	}

	hasFail := false
	hasUnver := false
	for _, f := range rep.Findings {
		if f.Severity == "FAIL" {
			hasFail = true
		} else if f.Severity == "UNVERIFIED" {
			hasUnver = true
		}
	}
	switch {
	case hasFail:
		rep.Verdict = "FAIL"
	case hasUnver:
		rep.Verdict = "UNVERIFIED"
	default:
		rep.Verdict = "PASS"
	}
	rep.Scope = buildVerificationScope(rep)
	return rep
}

func buildVerificationScope(rep Report) VerificationScope {
	checked := []string{
		"declared tag order, affine consumption, and reachability (model-check)",
		"int64 interval arithmetic",
	}
	if len(rep.TagProofs) > 0 {
		if smt.IsLeanBVSolver(rep.Solver) {
			checked = append(checked, "tag proves predicates (pure QF_BV via lean-bv-decide; assumes flow arithmetic *_ok under Ok path; excluded from proof.lock.json)")
		} else {
			checked = append(checked, "tag proves predicates")
		}
	}
	if rep.Solver != "" {
		if smt.IsLeanBVSolver(rep.Solver) {
			checked = append(checked, fmt.Sprintf("QF_BV pure-function VCs (%s; no external SMT solver trust; Lean compiler/runtime in TCB via _native.bv_decide when used)", rep.Solver))
		} else {
			checked = append(checked, fmt.Sprintf("SMT pure-function VCs (%s)", rep.Solver))
		}
	}
	notChecked := []string{
		"whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok)",
	}
	if rep.Solver == "" {
		notChecked = append(notChecked, "external SMT solver checks (--solver not set)")
	} else if smt.IsLeanBVSolver(rep.Solver) && len(rep.TagProofs) > 0 {
		notChecked = append(notChecked, "non-QF_BV tag proves predicates (e.g. string constraints) and trap-freedom of flow arithmetic (assumed via *_ok in tag_proof_smt)")
	}
	return VerificationScope{
		Checked:    checked,
		NotChecked: notChecked,
	}
}

func prereqsSatisfied(held map[string]bool, refs []string) bool {
	for _, r := range refs {
		if !held[checker.TagBaseName(r)] {
			return false
		}
	}
	return true
}

func capListOverlaps(writeCap string, readCaps []string) bool {
	ws, wk, _ := strings.Cut(writeCap, ".")
	for _, rc := range readCaps {
		rs, rk, _ := strings.Cut(rc, ".")
		if ws != rs {
			continue
		}
		if wk == "" || rk == "" || wk == rk || strings.HasPrefix(wk, rk+".") || strings.HasPrefix(rk, wk+".") {
			return true
		}
	}
	return false
}

func encodeTagSet(m map[string]bool) string {
	if len(m) == 0 {
		return ""
	}
	xs := make([]string, 0, len(m))
	for k := range m {
		xs = append(xs, k)
	}
	sort.Strings(xs)
	return strings.Join(xs, ",")
}

func decodeTagSet(s string) map[string]bool {
	m := make(map[string]bool)
	if s == "" {
		return m
	}
	for _, part := range strings.Split(s, ",") {
		if part != "" {
			m[part] = true
		}
	}
	return m
}

func uniqueSorted(xs []string) []string {
	if len(xs) == 0 {
		return nil
	}
	m := make(map[string]bool, len(xs))
	for _, x := range xs {
		m[x] = true
	}
	out := make([]string, 0, len(m))
	for x := range m {
		out = append(out, x)
	}
	sort.Strings(out)
	return out
}

// FormatText formats a prove Report for human inspection.
func FormatText(rep Report) string {
	var b strings.Builder
	fmt.Fprintf(&b, "probatio-ire prove: %s (%s)\n", rep.Verdict, rep.Target)
	terminalSuffix := ""
	if rep.TerminalStates > 0 {
		terminalSuffix = fmt.Sprintf(" terminal_states=%d", rep.TerminalStates)
	}
	fmt.Fprintf(&b, "  model-check: states=%d max_depth=%d bounded=%v reachable_tags=%d unreachable_tags=%d reachable_flows=%d unreachable_flows=%d deadlocks=%d%s\n",
		rep.ModelCheck.StatesExplored,
		rep.ModelCheck.MaxDepthReached,
		rep.ModelCheck.Bounded,
		len(rep.ModelCheck.ReachableTags),
		len(rep.ModelCheck.UnreachableTags),
		len(rep.ModelCheck.ReachableFlows),
		len(rep.ModelCheck.UnreachableFlows),
		rep.ModelCheck.DeadlockStateCount,
		terminalSuffix,
	)
	if rep.ModelCheck.BoundTagsAbstracted {
		b.WriteString("  note: parameterized Tag(x) bindings are abstracted to base tags in global BFS (variable/literal bindings and borrows are checked intraprocedurally and by the type checker)\n")
	}
	fmt.Fprintf(&b, "  interval int64: proved=%d runtime_checked=%d failed=%d\n",
		rep.Interval.Proved, rep.Interval.RuntimeChecked, rep.Interval.Failed)
	if len(rep.TagProofs) > 0 {
		p, c, u := 0, 0, 0
		for _, tp := range rep.TagProofs {
			switch tp.Status {
			case "PROVED":
				p++
			case "COUNTEREXAMPLE":
				c++
			default:
				u++
			}
		}
		fmt.Fprintf(&b, "  tag proofs: proved=%d counterexample=%d unverified=%d\n", p, c, u)
	}
	if rep.Solver != "" {
		proved, ce, unv := 0, 0, 0
		for _, r := range rep.SMT {
			switch r.Status {
			case "PROVED":
				proved++
			case "COUNTEREXAMPLE":
				ce++
			default:
				unv++
			}
		}
		fmt.Fprintf(&b, "  smt (%s): proved=%d counterexample=%d unverified=%d\n", rep.Solver, proved, ce, unv)
		if smt.IsLeanBVSolver(rep.Solver) {
			axSet := make(map[string]bool)
			toolchain := ""
			for _, r := range rep.SMT {
				if r.LeanToolchain != "" && toolchain == "" {
					toolchain = r.LeanToolchain
				}
				for _, ax := range r.LeanAxioms {
					axSet[ax] = true
				}
			}
			var axs []string
			for k := range axSet {
				axs = append(axs, k)
			}
			sort.Strings(axs)
			if toolchain != "" || len(axs) > 0 {
				fmt.Fprintf(&b, "  lean-bv-decide: toolchain=%s axioms=[%s]\n", toolchain, strings.Join(axs, ", "))
			}
		}
	}
	if rep.GoalPlan != nil {
		gp := rep.GoalPlan
		if gp.Reachable {
			names := make([]string, 0, len(gp.Steps))
			for _, st := range gp.Steps {
				names = append(names, st.Flow+"()")
			}
			fmt.Fprintf(&b, "  goal (%s): reachable in %d step(s): %s\n", gp.Goal, len(gp.Steps), strings.Join(names, " -> "))
		} else {
			fmt.Fprintf(&b, "  goal (%s): unreachable\n", gp.Goal)
		}
	}
	scope := rep.Scope
	if len(scope.Checked) == 0 && len(scope.NotChecked) == 0 {
		scope = buildVerificationScope(rep)
	}
	if len(scope.Checked) > 0 {
		fmt.Fprintf(&b, "  checked: %s\n", strings.Join(scope.Checked, "; "))
	}
	if len(scope.NotChecked) > 0 {
		fmt.Fprintf(&b, "  not-checked: %s\n", strings.Join(scope.NotChecked, "; "))
	}
	for _, f := range rep.Findings {
		fmt.Fprintf(&b, "  [%s] %s (%s): %s\n", f.Severity, f.Code, f.Subject, f.Message)
		if f.Hint != "" {
			fmt.Fprintf(&b, "    hint: %s\n", f.Hint)
		}
		for i, step := range f.Trace {
			fmt.Fprintf(&b, "    %d. %s\n", i+1, step)
		}
	}
	return b.String()
}
