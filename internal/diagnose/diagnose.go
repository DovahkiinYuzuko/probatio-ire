// Package diagnose provides a unified CEGIS-oriented diagnostic pipeline combining
// `check`, `prove`, `audit-gaps`, and `manifest diff` (monotonic non-relaxation lock)
// into a single structured report with counterexamples and code_fix / contract_change hints.
package diagnose

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"sort"
	"strings"
	"time"

	"probatio-ire/internal/diag"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/prove"
	"probatio-ire/internal/query"
	"probatio-ire/internal/smt"
)

// Options configures a unified CEGIS diagnosis run.
type Options struct {
	Solver             string
	Timeout            time.Duration
	MaxSteps           int
	MaxStates          int
	MaxBoundaryPerType int
	BaselineManifest   string
	FailOnHighGaps     bool
}

// Item is a normalized feedback entry tailored for automated AI CEGIS repair loops.
type Item struct {
	Source          string            `json:"source"`   // "check", "prove", "audit_gaps", "manifest_diff"
	Severity        string            `json:"severity"` // "FAIL", "HIGH", "MEDIUM", "LOW", "UNVERIFIED", "INFO"
	Code            string            `json:"code"`
	Category        diag.Category     `json:"category"` // "code_fix", "contract_change", "internal_compiler_error"
	Symbol          string            `json:"symbol,omitempty"`
	Location        string            `json:"location,omitempty"`
	Message         string            `json:"message"`
	Counterexample  map[string]string `json:"counterexample,omitempty"`
	Trace           []string          `json:"trace,omitempty"`
	Hint            string            `json:"hint,omitempty"`
	DoNotWorkaround bool              `json:"do_not_workaround,omitempty"`
}

// Summary holds aggregate diagnostic counts across all executed stages.
type Summary struct {
	Total               int `json:"total"`
	CodeFix             int `json:"code_fix"`
	ContractChange      int `json:"contract_change"`
	InternalCompilerErr int `json:"internal_compiler_error"`
	CheckErrors         int `json:"check_errors"`
	ProveFindings       int `json:"prove_findings"`
	GapHigh             int `json:"gap_high"`
	GapMedium           int `json:"gap_medium"`
	Relaxations         int `json:"relaxations"`
	Unverified          int `json:"unverified"`
}

// CheckSection records type-check and tag-proof outcomes.
type CheckSection struct {
	OK          bool                 `json:"ok"`
	Diagnostics []diag.Diagnostic    `json:"diagnostics"`
	TagProofs   []smt.TagProofResult `json:"tag_proofs,omitempty"`
}

// ManifestDiffSection records monotonic non-relaxation lock results against a baseline manifest.
type ManifestDiffSection struct {
	Baseline   string               `json:"baseline"`
	Allowed    bool                 `json:"allowed"`
	Violations []manifest.DiffEntry `json:"violations"`
	Changes    []manifest.DiffEntry `json:"changes"`
}

// Report is the complete output emitted by `probatio-ire diagnose`.
type Report struct {
	Target       string                 `json:"target"`
	OK           bool                   `json:"ok"`
	Verdict      string                 `json:"verdict"` // "PASS", "FAIL", "UNVERIFIED"
	Summary      Summary                `json:"summary"`
	Items        []Item                 `json:"items"`
	Check        CheckSection           `json:"check"`
	Prove        *prove.Report          `json:"prove,omitempty"`
	AuditGaps    *prove.AuditGapsReport `json:"audit_gaps,omitempty"`
	ManifestDiff *ManifestDiffSection   `json:"manifest_diff,omitempty"`
}

// Run executes check, prove, audit-gaps, and optional baseline manifest monotonic-lock
// verification in a single pass.
func Run(ctx context.Context, target string, opts Options) (Report, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if opts.MaxSteps <= 0 {
		opts.MaxSteps = prove.DefaultMaxSteps
	}
	if opts.MaxStates <= 0 {
		opts.MaxStates = prove.DefaultMaxStates
	}
	rep := Report{
		Target: target,
		Items:  []Item{},
		Check: CheckSection{
			Diagnostics: []diag.Diagnostic{},
		},
	}

	eng := query.FromContext(ctx)
	ctx = query.WithEngine(ctx, eng)

	// Stage 1: parse + incremental function-granularity check
	cp, ds := driver.CheckWithEngine(eng, target)
	if cp == nil {
		rep.Check.OK = false
		rep.Check.Diagnostics = ds
		for _, d := range ds {
			rep.Items = append(rep.Items, itemFromDiag("check", d))
		}
		finalizeReport(&rep, true, false)
		return rep, nil
	}

	var fatal []diag.Diagnostic
	var suppressed []diag.Diagnostic
	for _, d := range ds {
		switch d.Code {
		case "E_FLOW_ORDER", "E_TAG_CONSUMED", "E_TAG_CONSUMED_IN_LOOP", "E_OVERFLOW", "E_DIV_ZERO":
			suppressed = append(suppressed, d)
		default:
			fatal = append(fatal, d)
		}
	}
	if len(fatal) > 0 {
		rep.Check.OK = false
		rep.Check.Diagnostics = fatal
		for _, d := range fatal {
			rep.Items = append(rep.Items, itemFromDiag("check", d))
		}
		finalizeReport(&rep, true, false)
		return rep, nil
	}
	rep.Check.OK = len(suppressed) == 0
	rep.Check.Diagnostics = append([]diag.Diagnostic(nil), suppressed...)

	// Share a single scoped solver pool across Stage 2 (prove) and Stage 3 (audit-gaps).
	if opts.Solver != "" && !smt.HasSolverPool(ctx, opts.Solver) {
		pool := smt.NewSolverPool(opts.Solver, 0)
		defer pool.Close()
		ctx = smt.WithSolverPool(ctx, pool)
	}

	// Stage 2: prove (model check + interval + tag proofs + optional SMT)
	proveRep := prove.Run(ctx, target, cp, prove.Options{
		MaxSteps:  opts.MaxSteps,
		MaxStates: opts.MaxStates,
		Solver:    opts.Solver,
	})
	if len(suppressed) > 0 && proveRep.Verdict != "FAIL" {
		for _, d := range suppressed {
			proveRep.Findings = append(proveRep.Findings, prove.Finding{
				Severity: "FAIL",
				Code:     d.Code,
				Subject:  d.Symbol,
				Message:  d.Message,
			})
		}
		proveRep.Verdict = "FAIL"
	}
	rep.Check.TagProofs = proveRep.TagProofs
	rep.Prove = &proveRep

	// Map tag-proof and SMT counterexamples into structured items.
	tagCEMap := make(map[string]map[string]string)
	for _, tp := range proveRep.TagProofs {
		if tp.Status == "COUNTEREXAMPLE" && len(tp.Counterexample) > 0 {
			tagCEMap[tp.Flow+" -> "+tp.Tag] = tp.Counterexample
		}
	}
	smtCEMap := make(map[string]map[string]string)
	for _, fr := range proveRep.SMT {
		for _, vr := range fr.Results {
			if vr.Status == "COUNTEREXAMPLE" && len(vr.Counterexample) > 0 {
				smtCEMap[vr.ID] = vr.Counterexample
			}
		}
	}

	hasFail := len(suppressed) > 0 || proveRep.Verdict == "FAIL"
	hasUnverified := proveRep.Verdict == "UNVERIFIED"
	for _, f := range proveRep.Findings {
		cat := diag.CatCodeFix
		hint := "Fix the flow logic or arithmetic guard to eliminate the counterexample; do not weaken the contract."
		var ce map[string]string
		switch f.Code {
		case "TAG_PROOF_COUNTEREXAMPLE":
			for prefix, m := range tagCEMap {
				if strings.HasPrefix(f.Subject, prefix) {
					ce = m
					break
				}
			}
			hint = "Add or fix the guard before returning Ok(...) so the tag's `proves (...)` predicate holds on every Ok path."
		case "SMT_COUNTEREXAMPLE":
			for vcID, m := range smtCEMap {
				if strings.Contains(f.Message, vcID) {
					ce = m
					break
				}
			}
			hint = "Narrow the arithmetic expression or add a precondition guard so overflow/div-by-zero cannot occur."
		case "UNREACHABLE_TAG", "UNREACHABLE_FLOW":
			cat = diag.CatContractChange
			hint = "Check the protocol tag graph: either add a reachable producer flow or remove the dead tag/flow from the contract."
		case "DEADLOCK_STATE":
			cat = diag.CatContractChange
			if f.Hint != "" {
				hint = f.Hint
			} else {
				hint = "If this state is an intentional terminal state, declare `terminal <Tag...>` (or `terminal;`) at top level; otherwise add a flow transition out of this state."
			}
		case "SEARCH_BOUNDED", "SMT_UNVERIFIED", "TAG_PROOF_UNVERIFIED", "GOAL_SEARCH_BOUNDED":
			hint = "Provide --solver <bin> or increase --max-steps/--max-states to complete verification."
		}
		rep.Items = append(rep.Items, Item{
			Source:         "prove",
			Severity:       f.Severity,
			Code:           f.Code,
			Category:       cat,
			Symbol:         f.Subject,
			Message:        f.Message,
			Counterexample: ce,
			Trace:          f.Trace,
			Hint:           hint,
		})
	}

	// Stage 3: audit-gaps (contract mutation + dummy gates + unprotected externs)
	gapRep := prove.RunAuditGaps(ctx, target, cp, prove.AuditGapsOptions{
		Solver:               opts.Solver,
		Timeout:              opts.Timeout,
		MaxBoundaryPerType:   opts.MaxBoundaryPerType,
		PrecomputedTagProofs: proveRep.TagProofs,
	})
	rep.AuditGaps = &gapRep
	if opts.FailOnHighGaps && gapRep.Summary.High > 0 {
		hasFail = true
	}
	for _, gf := range gapRep.Findings {
		cat := diag.CatContractChange
		switch gf.Code {
		case "EMPTY_GATE", "MUTATION_SURVIVED_GATE":
			cat = diag.CatCodeFix
		}
		rep.Items = append(rep.Items, Item{
			Source:   "audit_gaps",
			Severity: gf.Severity,
			Code:     gf.Code,
			Category: cat,
			Symbol:   gf.Symbol,
			Location: gf.Location,
			Message:  gf.Message,
			Hint:     gf.Suggestion,
		})
	}

	// Stage 4: optional baseline manifest monotonic non-relaxation lock
	if strings.TrimSpace(opts.BaselineManifest) != "" {
		oldM, err := manifest.LoadJSON(opts.BaselineManifest)
		if err != nil {
			return rep, fmt.Errorf("load baseline manifest %q: %w", opts.BaselineManifest, err)
		}
		curM := manifest.Build(cp)
		mono := manifest.CheckMonotonicLock(oldM, curM)
		rep.ManifestDiff = &ManifestDiffSection{
			Baseline:   opts.BaselineManifest,
			Allowed:    mono.Allowed,
			Violations: mono.Violations,
			Changes:    mono.Changes,
		}
		if !mono.Allowed {
			hasFail = true
		}
		for _, v := range mono.Violations {
			rep.Items = append(rep.Items, Item{
				Source:          "manifest_diff",
				Severity:        v.Risk,
				Code:            "E_CONTRACT_RELAXED:" + v.Kind,
				Category:        diag.CatContractChange,
				Symbol:          v.Symbol,
				Message:         v.Detail,
				Hint:            "Revert the contract relaxation or privilege expansion instead of weakening the baseline manifest.",
				DoNotWorkaround: true,
			})
		}
	}

	finalizeReport(&rep, hasFail, hasUnverified)
	return rep, nil
}

func itemFromDiag(source string, d diag.Diagnostic) Item {
	loc := ""
	if d.File != "" {
		if d.Col > 0 {
			loc = fmt.Sprintf("%s:%d:%d", d.File, d.Line, d.Col)
		} else if d.Line > 0 {
			loc = fmt.Sprintf("%s:%d", d.File, d.Line)
		} else {
			loc = d.File
		}
	}
	return Item{
		Source:          source,
		Severity:        "FAIL",
		Code:            d.Code,
		Category:        d.Category,
		Symbol:          d.Symbol,
		Location:        loc,
		Message:         d.Message,
		Hint:            d.Hint,
		DoNotWorkaround: d.DoNotWorkaround,
	}
}

func itemSeverityRank(sev string) int {
	switch sev {
	case "FAIL":
		return 0
	case "HIGH":
		return 1
	case "MEDIUM":
		return 2
	case "LOW":
		return 3
	case "UNVERIFIED":
		return 4
	default:
		return 5
	}
}

func finalizeReport(rep *Report, hasFail, hasUnverified bool) {
	sort.SliceStable(rep.Items, func(i, j int) bool {
		ri, rj := itemSeverityRank(rep.Items[i].Severity), itemSeverityRank(rep.Items[j].Severity)
		if ri != rj {
			return ri < rj
		}
		if rep.Items[i].Source != rep.Items[j].Source {
			return rep.Items[i].Source < rep.Items[j].Source
		}
		if rep.Items[i].Code != rep.Items[j].Code {
			return rep.Items[i].Code < rep.Items[j].Code
		}
		return rep.Items[i].Symbol < rep.Items[j].Symbol
	})

	var s Summary
	s.Total = len(rep.Items)
	s.CheckErrors = len(rep.Check.Diagnostics)
	if rep.Prove != nil {
		s.ProveFindings = len(rep.Prove.Findings)
	}
	if rep.AuditGaps != nil {
		s.GapHigh = rep.AuditGaps.Summary.High
		s.GapMedium = rep.AuditGaps.Summary.Medium
	}
	if rep.ManifestDiff != nil {
		s.Relaxations = len(rep.ManifestDiff.Violations)
	}
	for _, it := range rep.Items {
		switch it.Category {
		case diag.CatCodeFix:
			s.CodeFix++
		case diag.CatContractChange:
			s.ContractChange++
		case diag.CatInternalCompilerError:
			s.InternalCompilerErr++
		}
		if it.Severity == "UNVERIFIED" {
			s.Unverified++
		}
	}
	rep.Summary = s
	switch {
	case hasFail:
		rep.Verdict = "FAIL"
		rep.OK = false
	case hasUnverified:
		rep.Verdict = "UNVERIFIED"
		rep.OK = false
	default:
		rep.Verdict = "PASS"
		rep.OK = true
	}
}

// FormatJSON encodes rep as deterministic indented JSON without HTML escaping.
func FormatJSON(rep Report) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(rep); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// FormatText renders rep in a concise human-readable format.
func FormatText(rep Report) string {
	var b strings.Builder
	fmt.Fprintf(&b, "probatio-ire diagnose: %s -> %s (code_fix=%d contract_change=%d relaxations=%d gap_high=%d unverified=%d)\n",
		rep.Target, rep.Verdict, rep.Summary.CodeFix, rep.Summary.ContractChange, rep.Summary.Relaxations, rep.Summary.GapHigh, rep.Summary.Unverified)
	for _, it := range rep.Items {
		loc := ""
		if it.Location != "" {
			loc = " at " + it.Location
		}
		sym := ""
		if it.Symbol != "" {
			sym = " (" + it.Symbol + ")"
		}
		fmt.Fprintf(&b, "  [%s/%s/%s] %s%s%s: %s\n", it.Source, it.Severity, it.Category, it.Code, sym, loc, it.Message)
		if len(it.Counterexample) > 0 {
			keys := make([]string, 0, len(it.Counterexample))
			for k := range it.Counterexample {
				keys = append(keys, k)
			}
			sort.Strings(keys)
			parts := make([]string, 0, len(keys))
			for _, k := range keys {
				parts = append(parts, fmt.Sprintf("%s=%s", k, it.Counterexample[k]))
			}
			fmt.Fprintf(&b, "    counterexample: %s\n", strings.Join(parts, ", "))
		}
		if len(it.Trace) > 0 {
			fmt.Fprintf(&b, "    trace: %s\n", strings.Join(it.Trace, " -> "))
		}
		if it.Hint != "" {
			fmt.Fprintf(&b, "    hint: %s\n", it.Hint)
		}
	}
	return b.String()
}
