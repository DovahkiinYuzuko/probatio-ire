package prove

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/types"
	"sort"
	"strings"
	"time"
)

const defaultMaxBoundaryPerType = 4

// AuditGapsOptions configures the red-team contract gap auditor.
type AuditGapsOptions struct {
	Solver               string               `json:"solver,omitempty"`
	Timeout              time.Duration        `json:"timeout,omitempty"`
	MaxBoundaryPerType   int                  `json:"max_boundary_per_type,omitempty"`
	PrecomputedTagProofs []smt.TagProofResult `json:"-"`
}

// GapFinding records one potential contract gap discovered by RunAuditGaps.
type GapFinding struct {
	Severity   string `json:"severity"` // "HIGH", "MEDIUM", "LOW", "INFO"
	Code       string `json:"code"`
	Symbol     string `json:"symbol"`
	Location   string `json:"location,omitempty"`
	Message    string `json:"message"`
	Suggestion string `json:"suggestion,omitempty"`
}

// TypeBoundaryPreview summarizes satisfiability and validated sample values for a refined type.
type TypeBoundaryPreview struct {
	TypeName    string   `json:"type_name"`
	Base        string   `json:"base"`
	Inhabited   string   `json:"inhabited"` // "YES", "NO", "UNKNOWN"
	Constraints []string `json:"constraints,omitempty"`
	Samples     []string `json:"samples"`
	Detail      string   `json:"detail,omitempty"`
}

// AuditGapsSummary holds aggregate counts for an AuditGapsReport.
type AuditGapsSummary struct {
	High                   int `json:"high"`
	Medium                 int `json:"medium"`
	Low                    int `json:"low"`
	Info                   int `json:"info"`
	Total                  int `json:"total"`
	TypesAudited           int `json:"types_audited"`
	TagsAudited            int `json:"tags_audited"`
	FlowsAudited           int `json:"flows_audited"`
	UninhabitedTypes       int `json:"uninhabited_types"`
	VacuousTags            int `json:"vacuous_tags"`
	UnsatTags              int `json:"unsat_tags"`
	UnprotectedExternCalls int `json:"unprotected_extern_calls"`
	MutationSurvivedGates  int `json:"mutation_survived_gates"`
	RitualTags             int `json:"ritual_tags"`
}

// AuditGapsReport captures red-team contract gap findings and boundary previews.
type AuditGapsReport struct {
	Target     string                `json:"target"`
	Solver     string                `json:"solver,omitempty"`
	Summary    AuditGapsSummary      `json:"summary"`
	Findings   []GapFinding          `json:"findings"`
	Boundaries []TypeBoundaryPreview `json:"boundaries"`
}

var sensitiveTagKeywords = []string{
	"auth", "admin", "approve", "allow", "permit", "grant",
	"verify", "valid", "delete", "destroy", "deploy", "release",
	"pay", "charge", "transfer", "withdraw", "sign", "token",
	"session", "role", "owner", "access", "sudo", "elevate",
	"secret", "bypass", "confirm", "consent", "audit",
}

// RunAuditGaps inspects a checked Probatio Ire program for missing write gates,
// guardless proof-tag producers, unbound sensitive global tags, vacuous or
// unsatisfiable `proves` clauses, and uninhabited refined types, while producing
// validated boundary value previews for each user-defined refined type.
func RunAuditGaps(ctx context.Context, target string, cp *checker.CheckedProgram, opts AuditGapsOptions) AuditGapsReport {
	if opts.MaxBoundaryPerType <= 0 {
		opts.MaxBoundaryPerType = defaultMaxBoundaryPerType
	}
	if ctx == nil {
		ctx = context.Background()
	}
	var cancel context.CancelFunc
	if opts.Timeout > 0 {
		ctx, cancel = context.WithTimeout(ctx, opts.Timeout)
		defer cancel()
	}
	rep := AuditGapsReport{
		Target:     target,
		Solver:     opts.Solver,
		Findings:   []GapFinding{},
		Boundaries: []TypeBoundaryPreview{},
	}
	if cp == nil {
		return rep
	}
	if opts.Solver != "" && !smt.HasSolverPool(ctx, opts.Solver) {
		pool := smt.NewSolverPool(opts.Solver, 0)
		defer pool.Close()
		ctx = smt.WithSolverPool(ctx, pool)
	}

	typeLoc := make(map[string]string)
	stdlibTypes := make(map[string]bool)
	if cp.Program != nil {
		for _, f := range cp.Program.Files {
			for _, d := range f.Decls {
				if td, ok := d.(*ast.TypeDecl); ok {
					if f.IsStdlib {
						stdlibTypes[td.Name] = true
					}
					typeLoc[td.Name] = formatAuditPos(td.Pos)
				}
			}
		}
	}

	// 1. Flow audits: UNPROTECTED_WRITE and EMPTY_GATE.
	for _, fname := range cp.FuncOrder {
		fi := cp.Funcs[fname]
		if fi == nil || fi.Decl == nil || !fi.Decl.IsFlow || fi.Decl.Body == nil {
			continue
		}
		rep.Summary.FlowsAudited++
		loc := formatAuditPos(fi.Decl.Pos)
		hasGate := len(fi.Requires) > 0 || len(fi.Consumes) > 0
		if len(fi.Writes) > 0 && !hasGate {
			directEmit := blockHasDirectEmit(fi.Decl.Body)
			if fname == "main" && !directEmit && allTransitiveWritesGated(cp, fname) {
				// Entrypoint delegates schema mutations through gated flows.
			} else {
				sev := "MEDIUM"
				kindDesc := "writes schema state transitively"
				if directEmit {
					sev = "HIGH"
					kindDesc = "emits schema writes directly"
				}
				writes := uniqueSorted(fi.Writes)
				rep.Findings = append(rep.Findings, GapFinding{
					Severity:   sev,
					Code:       "UNPROTECTED_WRITE",
					Symbol:     fname,
					Location:   loc,
					Message:    fmt.Sprintf("flow %q %s (%s) without any requires or consumes proof tag", fname, kindDesc, strings.Join(writes, ", ")),
					Suggestion: fmt.Sprintf("gate %q with a `requires` or `consumes` proof tag before mutating %s", fname, strings.Join(writes, ", ")),
				})
			}
		}
		if len(fi.Produces) > 0 && !hasGate {
			if !blockCanReject(cp, fi.Decl.Body) {
				rep.Findings = append(rep.Findings, GapFinding{
					Severity:   "HIGH",
					Code:       "EMPTY_GATE",
					Symbol:     fname,
					Location:   loc,
					Message:    fmt.Sprintf("flow %q produces proof tag(s) %s unconditionally without any reachable rejection path (dummy if or dead Err branch)", fname, strings.Join(fi.Produces, ", ")),
					Suggestion: "add explicit validation with a reachable Err(...) rejection path and attach a non-trivial `proves (...)` predicate",
				})
			} else if flowHasProvesTag(cp, fi) {
				mutFindings := runProvesMutationAudit(ctx, cp, fi, opts)
				rep.Summary.MutationSurvivedGates += len(mutFindings)
				rep.Findings = append(rep.Findings, mutFindings...)
			} else {
				rep.Summary.RitualTags++
				rep.Findings = append(rep.Findings, GapFinding{
					Severity:   "MEDIUM",
					Code:       "RITUAL_TAG",
					Symbol:     fname,
					Location:   loc,
					Message:    fmt.Sprintf("flow %q produces tag(s) %s without any `proves (...)` predicate, so inverting or removing checks still compiles and passes proof verification", fname, strings.Join(fi.Produces, ", ")),
					Suggestion: "attach a `proves (...)` predicate to each produced tag so gate conditions are mechanically verified",
				})
			}
		}
		if !hasGate {
			directExt := blockDirectEffectfulExterns(cp, fi.Decl.Body)
			if len(directExt) > 0 {
				rep.Summary.UnprotectedExternCalls++
				rep.Findings = append(rep.Findings, GapFinding{
					Severity:   "HIGH",
					Code:       "UNPROTECTED_EXTERN_CALL",
					Symbol:     fname,
					Location:   loc,
					Message:    fmt.Sprintf("flow %q calls non-pure extern(s) (%s) directly without any requires or consumes proof tag", fname, strings.Join(directExt, ", ")),
					Suggestion: fmt.Sprintf("gate %q with a `requires` or `consumes` proof tag before calling %s", fname, strings.Join(directExt, ", ")),
				})
			} else if transExt, allGated := flowTransitiveEffectfulExterns(cp, fname); len(transExt) > 0 && !(fname == "main" && allGated) && !allGated {
				rep.Summary.UnprotectedExternCalls++
				rep.Findings = append(rep.Findings, GapFinding{
					Severity:   "MEDIUM",
					Code:       "UNPROTECTED_EXTERN_CALL",
					Symbol:     fname,
					Location:   loc,
					Message:    fmt.Sprintf("flow %q calls non-pure extern(s) (%s) transitively without any requires or consumes proof tag", fname, strings.Join(transExt, ", ")),
					Suggestion: fmt.Sprintf("gate %q or its callees with a `requires` or `consumes` proof tag", fname),
				})
			}
		}
	}

	// 2. Tag audits: UNBOUND_SENSITIVE_TAG, VACUOUS_TRUE_PROVES, UNSAT_PROVES.
	for _, rawTag := range cp.TagOrder {
		base := checker.TagBaseName(rawTag)
		td := cp.TagDecls[base]
		loc := ""
		if td != nil {
			loc = formatAuditPos(td.Pos)
		}
		rep.Summary.TagsAudited++
		if len(cp.TagParamNames[base]) == 0 && !checker.TagHasParam(rawTag) && isSensitiveTagName(base) {
			rep.Findings = append(rep.Findings, GapFinding{
				Severity:   "INFO",
				Code:       "UNBOUND_SENSITIVE_TAG",
				Symbol:     base,
				Location:   loc,
				Message:    fmt.Sprintf("security-sensitive tag %q carries no binding parameters, so approval applies globally across all targets", base),
				Suggestion: fmt.Sprintf("parameterize %q with the governed entity identifier (e.g. `tag %s(target: ...)`)", base, base),
			})
		}
		if td == nil || td.Proves == nil {
			continue
		}
		predText := cp.TagProvesText[base]
		if predText == "" {
			predText = ast.FormatExpr(td.Proves)
		}
		vac := classifyTagProves(ctx, cp, base, td.Proves, opts.Solver)
		switch vac.Status {
		case "VACUOUS_TRUE":
			rep.Summary.VacuousTags++
			rep.Findings = append(rep.Findings, GapFinding{
				Severity:   "HIGH",
				Code:       "VACUOUS_TRUE_PROVES",
				Symbol:     base,
				Location:   loc,
				Message:    fmt.Sprintf("tag %q has a vacuously true proves predicate (%s) that already follows from parameter and schema domains", base, predText),
				Suggestion: "strengthen the `proves` expression so it encodes a genuine postcondition verified by the producer flow",
			})
		case "UNSAT":
			rep.Summary.UnsatTags++
			rep.Findings = append(rep.Findings, GapFinding{
				Severity:   "HIGH",
				Code:       "UNSAT_PROVES",
				Symbol:     base,
				Location:   loc,
				Message:    fmt.Sprintf("tag %q has an unsatisfiable proves predicate (%s) under its parameter and schema domains", base, predText),
				Suggestion: "fix contradictory bounds, overflow/division-by-zero risks, or schema constraints in the `proves` clause",
			})
		case "UNINHABITED_DOMAIN":
			rep.Summary.UnsatTags++
			rep.Findings = append(rep.Findings, GapFinding{
				Severity:   "HIGH",
				Code:       "UNSAT_PROVES",
				Symbol:     base,
				Location:   loc,
				Message:    fmt.Sprintf("tag %q proves predicate (%s) ranges over an uninhabited parameter or schema field domain", base, predText),
				Suggestion: "inspect referenced refined types for contradictory constraints",
			})
		}
	}

	// 3. Refined type audits: UNINHABITED_TYPE and validated boundary previews.
	for _, tname := range cp.TypeOrder {
		if stdlibTypes[tname] {
			continue
		}
		t := cp.Types[tname]
		if t == nil || t.Kind != types.KNamed {
			continue
		}
		if t.Base != types.KInt && t.Base != types.KFloat && t.Base != types.KBool && t.Base != types.KString {
			continue
		}
		rep.Summary.TypesAudited++
		preview, reason := auditNamedType(ctx, tname, t, opts.Solver, opts.MaxBoundaryPerType)
		rep.Boundaries = append(rep.Boundaries, preview)
		if preview.Inhabited == "NO" {
			rep.Summary.UninhabitedTypes++
			msg := fmt.Sprintf("type %q admits no valid values", tname)
			if reason != "" {
				msg += ": " + reason
			}
			rep.Findings = append(rep.Findings, GapFinding{
				Severity:   "HIGH",
				Code:       "UNINHABITED_TYPE",
				Symbol:     tname,
				Location:   typeLoc[tname],
				Message:    msg,
				Suggestion: fmt.Sprintf("relax contradictory constraints on type %q so at least one runtime value can parse", tname),
			})
		}
	}

	sort.SliceStable(rep.Findings, func(i, j int) bool {
		ri, rj := severityRank(rep.Findings[i].Severity), severityRank(rep.Findings[j].Severity)
		if ri != rj {
			return ri < rj
		}
		if rep.Findings[i].Code != rep.Findings[j].Code {
			return rep.Findings[i].Code < rep.Findings[j].Code
		}
		if rep.Findings[i].Symbol != rep.Findings[j].Symbol {
			return rep.Findings[i].Symbol < rep.Findings[j].Symbol
		}
		return rep.Findings[i].Location < rep.Findings[j].Location
	})
	for _, f := range rep.Findings {
		switch f.Severity {
		case "HIGH":
			rep.Summary.High++
		case "MEDIUM":
			rep.Summary.Medium++
		case "LOW":
			rep.Summary.Low++
		default:
			rep.Summary.Info++
		}
		rep.Summary.Total++
	}
	return rep
}

// FormatAuditGapsText renders an AuditGapsReport in a concise human-readable form.
func FormatAuditGapsText(rep AuditGapsReport) string {
	var b strings.Builder
	fmt.Fprintf(&b, "probatio-ire audit-gaps: %s (high=%d medium=%d low=%d info=%d)\n",
		rep.Target, rep.Summary.High, rep.Summary.Medium, rep.Summary.Low, rep.Summary.Info)
	fmt.Fprintf(&b, "  audited: flows=%d tags=%d types=%d (uninhabited=%d vacuous_tags=%d unsat_tags=%d unprotected_extern=%d mutation_survived=%d ritual_tags=%d)\n",
		rep.Summary.FlowsAudited, rep.Summary.TagsAudited, rep.Summary.TypesAudited,
		rep.Summary.UninhabitedTypes, rep.Summary.VacuousTags, rep.Summary.UnsatTags,
		rep.Summary.UnprotectedExternCalls, rep.Summary.MutationSurvivedGates, rep.Summary.RitualTags)
	for _, f := range rep.Findings {
		loc := ""
		if f.Location != "" {
			loc = " at " + f.Location
		}
		fmt.Fprintf(&b, "  [%s] %s (%s%s): %s\n", f.Severity, f.Code, f.Symbol, loc, f.Message)
		if f.Suggestion != "" {
			fmt.Fprintf(&b, "    suggestion: %s\n", f.Suggestion)
		}
	}
	if len(rep.Boundaries) > 0 {
		b.WriteString("  type boundaries:\n")
		for _, bp := range rep.Boundaries {
			samples := strings.Join(bp.Samples, ", ")
			if samples == "" {
				samples = "<none>"
			}
			detail := ""
			if bp.Detail != "" {
				detail = " (" + bp.Detail + ")"
			}
			fmt.Fprintf(&b, "    - %s (%s) inhabited=%s samples=[%s]%s\n",
				bp.TypeName, bp.Base, bp.Inhabited, samples, detail)
		}
	}
	return b.String()
}

// FormatAuditGapsJSON serializes an AuditGapsReport as indented JSON without HTML escaping.
func FormatAuditGapsJSON(rep AuditGapsReport) (string, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(rep); err != nil {
		return "", err
	}
	return buf.String(), nil
}
