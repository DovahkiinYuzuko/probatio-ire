package prove

import (
	"context"
	"encoding/json"
	"fmt"
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/parser"
)

func mustParseAndCheck(t *testing.T, src string) (*ast.File, *checker.CheckedProgram) {
	t.Helper()
	f, pdiags := parser.ParseSource("phase23.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %v", cdiags)
	}
	return f, cp
}

func findCode(findings []Finding, code string) (Finding, bool) {
	for _, f := range findings {
		if f.Code == code {
			return f, true
		}
	}
	return Finding{}, false
}

func containsDiag(ds []diag.Diagnostic, code string) bool {
	for _, d := range ds {
		if d.Code == code {
			return true
		}
	}
	return false
}

func TestTagCodecMultiWordRoundTrip(t *testing.T) {
	const total = 75
	names := make([]string, total)
	for i := 0; i < total; i++ {
		names[i] = fmt.Sprintf("T%02d", total-1-i) // intentionally unsorted
	}
	codec := newTagCodec(names)
	if codec.numWords != 2 {
		t.Fatalf("expected 2 words for %d tags, got %d", total, codec.numWords)
	}
	k1, ok1 := codec.encodeBaseTags([]string{"T74", "T00", "T64", "T63"})
	k2, ok2 := codec.encodeBaseTags([]string{"T00", "T63", "T64", "T74", "T64"})
	if !ok1 || !ok2 {
		t.Fatal("expected encodeBaseTags to succeed")
	}
	if len(k1) != 16 {
		t.Fatalf("expected 16-byte fixed key, got %d", len(k1))
	}
	if k1 != k2 {
		t.Fatal("expected identical keys for equivalent tag sets")
	}
	if got := codec.formatKey(k1); got != "T00,T63,T64,T74" {
		t.Fatalf("formatKey: got %q, want %q", got, "T00,T63,T64,T74")
	}
	if _, ok := codec.encodeBaseTags([]string{"T00", "Unknown"}); ok {
		t.Fatal("expected encodeBaseTags to reject unknown tag")
	}
}

func TestMultiWordBitsetReachabilityTraceAndDeadlock(t *testing.T) {
	const n = 72 // spans 2 uint64 words (> 64 tags)

	t.Run("reachability_and_shortest_trace_via_parent_pointers", func(t *testing.T) {
		var b strings.Builder
		for i := 0; i < n; i++ {
			fmt.Fprintf(&b, "tag T%02d\n", i)
		}
		fmt.Fprintf(&b, "flow step00() produces T00 { print(\"0\") }\n")
		for i := 1; i < n; i++ {
			fmt.Fprintf(&b, "flow step%02d() requires T%02d produces T%02d { print(\"%d\") }\n", i, i-1, i, i)
		}
		_, cp := mustParseAndCheck(t, b.String())
		rep := Run(context.Background(), "chain72.ire", cp, Options{
			MaxSteps:  80,
			MaxStates: 200,
			Forbid:    [][]string{{"T00", "T71"}},
		})
		if rep.ModelCheck.Bounded {
			t.Fatalf("expected unbounded search, got bounded: %+v", rep.ModelCheck)
		}
		if len(rep.ModelCheck.ReachableTags) != n || len(rep.ModelCheck.UnreachableTags) != 0 {
			t.Fatalf("expected %d reachable tags, got reachable=%d unreachable=%d", n, len(rep.ModelCheck.ReachableTags), len(rep.ModelCheck.UnreachableTags))
		}
		if len(rep.ModelCheck.ReachableFlows) != n {
			t.Fatalf("expected %d reachable flows, got %d", n, len(rep.ModelCheck.ReachableFlows))
		}
		if rep.ModelCheck.StatesExplored != n+1 || rep.ModelCheck.MaxDepthReached != n {
			t.Fatalf("expected states=%d depth=%d, got states=%d depth=%d", n+1, n, rep.ModelCheck.StatesExplored, rep.ModelCheck.MaxDepthReached)
		}
		f, ok := findCode(rep.Findings, "FORBIDDEN_STATE")
		if !ok {
			t.Fatalf("expected FORBIDDEN_STATE finding for (T00, T71), got %+v", rep.Findings)
		}
		if len(f.Trace) != n {
			t.Fatalf("expected shortest trace of length %d, got %d", n, len(f.Trace))
		}
		if f.Trace[0] != "step00() -> {T00}" {
			t.Fatalf("unexpected first trace step: %q", f.Trace[0])
		}
		last := f.Trace[n-1]
		if !strings.HasPrefix(last, "step71() -> {T00,") || !strings.HasSuffix(last, ",T71}") {
			t.Fatalf("unexpected last trace step: %q", last)
		}
	})

	t.Run("consume_chain_deadlock_and_terminal_over_64_tags", func(t *testing.T) {
		var b strings.Builder
		for i := 0; i < n; i++ {
			fmt.Fprintf(&b, "tag T%02d\n", i)
		}
		for i := 0; i < n-1; i++ {
			fmt.Fprintf(&b, "flow hop%02d() consumes T%02d produces T%02d { print(\"%d\") }\n", i, i, i+1, i)
		}
		_, cp := mustParseAndCheck(t, b.String())

		// Starting from empty {} immediately hits deadlock on {}.
		repEmpty := Run(context.Background(), "dead72.ire", cp, Options{MaxSteps: 80, MaxStates: 200})
		if repEmpty.ModelCheck.DeadlockStateCount != 1 {
			t.Fatalf("expected 1 deadlock from {}, got %d", repEmpty.ModelCheck.DeadlockStateCount)
		}
		if df, ok := findCode(repEmpty.Findings, "DEADLOCK_STATE"); !ok || df.Subject != "{}" {
			t.Fatalf("expected DEADLOCK_STATE on {}, got %+v", repEmpty.Findings)
		}

		// Starting from {T00} traverses 71 single-token hops into stuck state {T71}.
		rep := Report{Findings: []Finding{}}
		runGlobalTagBFSFrom(cp, Options{MaxSteps: 80, MaxStates: 200}, []string{"T00"}, &rep)
		if rep.ModelCheck.StatesExplored != n {
			t.Fatalf("expected %d states explored, got %d", n, rep.ModelCheck.StatesExplored)
		}
		if rep.ModelCheck.DeadlockStateCount != 1 || rep.TerminalStates != 0 {
			t.Fatalf("expected deadlocks=1 terminal=0, got deadlocks=%d terminal=%d", rep.ModelCheck.DeadlockStateCount, rep.TerminalStates)
		}
		df, ok := findCode(rep.Findings, "DEADLOCK_STATE")
		if !ok {
			t.Fatalf("expected DEADLOCK_STATE at {T71}, got %+v", rep.Findings)
		}
		if df.Subject != "{T71}" || len(df.Trace) != n-1 {
			t.Fatalf("expected subject {T71} and trace len %d, got subject=%q len=%d", n-1, df.Subject, len(df.Trace))
		}
		if df.Trace[0] != "hop00() -> {T01}" || df.Trace[n-2] != "hop70() -> {T71}" {
			t.Fatalf("unexpected trace endpoints: first=%q last=%q", df.Trace[0], df.Trace[n-2])
		}
	})
}

func TestTerminalStateDeclaration(t *testing.T) {
	t.Run("empty_terminal_with_semicolon_suppresses_deadlock", func(t *testing.T) {
		src := `
tag Gate
terminal;
flow guarded() requires Gate { print("ok") }
`
		f, cp := mustParseAndCheck(t, src)
		if len(f.Terminals) != 1 || len(f.Terminals[0].Tags) != 0 {
			t.Fatalf("expected 1 empty TerminalDecl, got %+v", f.Terminals)
		}
		if got := ast.FormatTerminalDecl(f.Terminals[0]); got != "terminal" {
			t.Fatalf("FormatTerminalDecl: got %q, want %q", got, "terminal")
		}
		if len(cp.Terminals) != 1 || len(cp.Terminals[0]) != 0 {
			t.Fatalf("expected 1 normalized empty terminal set, got %+v", cp.Terminals)
		}
		rep := Run(context.Background(), "term_empty.ire", cp, Options{})
		if rep.ModelCheck.DeadlockStateCount != 0 || rep.TerminalStates != 1 {
			t.Fatalf("expected deadlocks=0 terminal_states=1, got deadlocks=%d terminal_states=%d", rep.ModelCheck.DeadlockStateCount, rep.TerminalStates)
		}
		if _, hasDead := findCode(rep.Findings, "DEADLOCK_STATE"); hasDead {
			t.Fatalf("did not expect DEADLOCK_STATE when empty terminal is declared: %+v", rep.Findings)
		}
		raw, err := json.Marshal(rep)
		if err != nil {
			t.Fatalf("json.Marshal: %v", err)
		}
		if !strings.Contains(string(raw), `"terminal_states":1`) {
			t.Fatalf("expected terminal_states in JSON output, got %s", string(raw))
		}
	})

	t.Run("bare_and_parenthesized_empty_terminal", func(t *testing.T) {
		for _, decl := range []string{"terminal", "terminal ()", "terminal ();"} {
			src := fmt.Sprintf("tag Gate\n%s\nflow guarded() requires Gate { print(\"ok\") }\n", decl)
			_, cp := mustParseAndCheck(t, src)
			rep := Run(context.Background(), "term.ire", cp, Options{})
			if rep.ModelCheck.DeadlockStateCount != 0 || rep.TerminalStates != 1 {
				t.Fatalf("decl %q: expected deadlocks=0 terminal_states=1, got %d/%d", decl, rep.ModelCheck.DeadlockStateCount, rep.TerminalStates)
			}
		}
	})

	t.Run("undeclared_empty_stuck_state_still_deadlocks_and_omits_json_field", func(t *testing.T) {
		src := `
tag Gate
flow guarded() requires Gate { print("ok") }
`
		_, cp := mustParseAndCheck(t, src)
		rep := Run(context.Background(), "no_term.ire", cp, Options{})
		if rep.ModelCheck.DeadlockStateCount != 1 || rep.TerminalStates != 0 {
			t.Fatalf("expected deadlocks=1 terminal_states=0, got %d/%d", rep.ModelCheck.DeadlockStateCount, rep.TerminalStates)
		}
		if _, hasDead := findCode(rep.Findings, "DEADLOCK_STATE"); !hasDead {
			t.Fatalf("expected DEADLOCK_STATE finding, got %+v", rep.Findings)
		}
		raw, err := json.Marshal(rep)
		if err != nil {
			t.Fatalf("json.Marshal: %v", err)
		}
		if strings.Contains(string(raw), `"terminal_states"`) {
			t.Fatalf("expected terminal_states to be omitted when zero, got %s", string(raw))
		}
	})

	t.Run("nonempty_terminal_matches_and_mismatched_still_deadlocks", func(t *testing.T) {
		for _, decl := range []string{"terminal Done, Audited, Done;", "terminal Done, Audited", "terminal (Audited, Done);"} {
			src := fmt.Sprintf(`
tag Start
tag Done
tag Audited
%s
flow finish() consumes Start produces Done, Audited { print("done") }
`, decl)
			_, cp := mustParseAndCheck(t, src)
			if len(cp.Terminals) != 1 || strings.Join(cp.Terminals[0], ",") != "Audited,Done" {
				t.Fatalf("decl %q: expected normalized [Audited Done], got %+v", decl, cp.Terminals)
			}
			rep := Report{Findings: []Finding{}}
			runGlobalTagBFSFrom(cp, Options{}, []string{"Start"}, &rep)
			if rep.ModelCheck.DeadlockStateCount != 0 || rep.TerminalStates != 1 {
				t.Fatalf("decl %q: expected deadlocks=0 terminal_states=1, got %d/%d", decl, rep.ModelCheck.DeadlockStateCount, rep.TerminalStates)
			}
			if _, hasDead := findCode(rep.Findings, "DEADLOCK_STATE"); hasDead {
				t.Fatalf("decl %q: unexpected DEADLOCK_STATE: %+v", decl, rep.Findings)
			}
		}

		// Formatting check for non-empty terminal declaration.
		f, _ := mustParseAndCheck(t, "tag Done\ntag Audited\nterminal Done, Audited\n")
		if got := ast.FormatTerminalDecl(f.Terminals[0]); got != "terminal Done, Audited" {
			t.Fatalf("FormatTerminalDecl: got %q, want %q", got, "terminal Done, Audited")
		}

		// Mismatched terminal declaration still emits DEADLOCK_STATE for {Audited,Done}.
		mismatchSrc := `
tag Start
tag Done
tag Audited
tag Other
terminal Other
flow finish() consumes Start produces Done, Audited { print("done") }
`
		_, cpMis := mustParseAndCheck(t, mismatchSrc)
		repMis := Report{Findings: []Finding{}}
		runGlobalTagBFSFrom(cpMis, Options{}, []string{"Start"}, &repMis)
		if repMis.ModelCheck.DeadlockStateCount != 1 || repMis.TerminalStates != 0 {
			t.Fatalf("expected deadlocks=1 terminal_states=0, got %d/%d", repMis.ModelCheck.DeadlockStateCount, repMis.TerminalStates)
		}
		df, ok := findCode(repMis.Findings, "DEADLOCK_STATE")
		if !ok || df.Subject != "{Audited,Done}" || len(df.Trace) != 1 || df.Trace[0] != "finish() -> {Audited,Done}" {
			t.Fatalf("unexpected mismatch deadlock finding: %+v", repMis.Findings)
		}
	})

	t.Run("unknown_tag_in_terminal_fails_type_check", func(t *testing.T) {
		src := `
tag Known
terminal Known, Ghost
`
		f, pdiags := parser.ParseSource("bad_term.ire", src)
		if len(pdiags) > 0 {
			t.Fatalf("expected parse success, got %v", pdiags)
		}
		_, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
		if !containsDiag(cdiags, "E_UNKNOWN_TAG") {
			t.Fatalf("expected E_UNKNOWN_TAG diagnostic, got %v", cdiags)
		}
	})

	t.Run("contextual_keyword_allowed_as_var_param_field_and_flow_name", func(t *testing.T) {
		src := `
struct Box {
  terminal: int
}

fn bump(terminal: int) -> int {
  return terminal + 1
}

flow terminal() -> Result<Unit, Error> {
  let terminal = Box { terminal: 41 }
  let _n = bump(terminal.terminal)
  return Ok(unit())
}
`
		_, _ = mustParseAndCheck(t, src)
	})
}

func TestDeadlockStateHint(t *testing.T) {
	t.Run("empty_state_deadlock_emits_semicolon_terminal_hint_in_text_and_json", func(t *testing.T) {
		src := `
tag Gate
flow guarded() requires Gate { print("ok") }
`
		_, cp := mustParseAndCheck(t, src)
		rep := Run(context.Background(), "dead_empty.ire", cp, Options{})
		df, ok := findCode(rep.Findings, "DEADLOCK_STATE")
		if !ok {
			t.Fatalf("expected DEADLOCK_STATE finding, got %+v", rep.Findings)
		}
		if !strings.Contains(df.Hint, "terminal;") {
			t.Fatalf("expected empty deadlock hint to suggest `terminal;`, got %q", df.Hint)
		}

		txt := FormatText(rep)
		if !strings.Contains(txt, "    hint: "+df.Hint+"\n") {
			t.Fatalf("expected FormatText to include deadlock hint line, got:\n%s", txt)
		}

		raw, err := json.Marshal(rep)
		if err != nil {
			t.Fatalf("json.Marshal: %v", err)
		}
		var parsed struct {
			Findings []map[string]any `json:"findings"`
		}
		if err := json.Unmarshal(raw, &parsed); err != nil {
			t.Fatalf("json.Unmarshal: %v", err)
		}
		var sawDeadlock, sawOther bool
		for _, item := range parsed.Findings {
			code, _ := item["code"].(string)
			_, hasHint := item["hint"]
			if code == "DEADLOCK_STATE" {
				sawDeadlock = true
				hintVal, _ := item["hint"].(string)
				if !strings.Contains(hintVal, "terminal;") {
					t.Fatalf("expected JSON hint to suggest `terminal;`, got %v", item["hint"])
				}
			} else {
				sawOther = true
				if hasHint {
					t.Fatalf("expected non-deadlock finding %q to omit hint in JSON, got %v", code, item["hint"])
				}
			}
		}
		if !sawDeadlock || !sawOther {
			t.Fatalf("expected both DEADLOCK_STATE and non-deadlock findings, got %+v", parsed.Findings)
		}
	})

	t.Run("nonempty_state_deadlock_emits_tag_list_terminal_hint", func(t *testing.T) {
		src := `
tag Done
tag Audited
flow finish() produces Done, Audited { print("done") }
`
		_, cp := mustParseAndCheck(t, src)
		rep := Run(context.Background(), "dead_tags.ire", cp, Options{})
		df, ok := findCode(rep.Findings, "DEADLOCK_STATE")
		if !ok {
			t.Fatalf("expected DEADLOCK_STATE finding, got %+v", rep.Findings)
		}
		if df.Subject != "{Audited,Done}" {
			t.Fatalf("expected subject {Audited,Done}, got %q", df.Subject)
		}
		if !strings.Contains(df.Hint, "terminal Audited, Done") {
			t.Fatalf("expected non-empty deadlock hint to suggest `terminal Audited, Done`, got %q", df.Hint)
		}
		txt := FormatText(rep)
		if !strings.Contains(txt, "    hint: "+df.Hint+"\n") {
			t.Fatalf("expected FormatText to include non-empty deadlock hint line, got:\n%s", txt)
		}
	})
}
