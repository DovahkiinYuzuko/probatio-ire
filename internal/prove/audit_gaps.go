package prove

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"math"
	"path/filepath"
	"regexp"
	"regexp/syntax"
	"sort"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/types"
)

const defaultMaxBoundaryPerType = 4

// AuditGapsOptions configures the red-team contract gap auditor.
type AuditGapsOptions struct {
	Solver             string        `json:"solver,omitempty"`
	Timeout            time.Duration `json:"timeout,omitempty"`
	MaxBoundaryPerType int           `json:"max_boundary_per_type,omitempty"`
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
	High             int `json:"high"`
	Medium           int `json:"medium"`
	Low              int `json:"low"`
	Info             int `json:"info"`
	Total            int `json:"total"`
	TypesAudited     int `json:"types_audited"`
	TagsAudited      int `json:"tags_audited"`
	FlowsAudited     int `json:"flows_audited"`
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

func severityRank(sev string) int {
	switch sev {
	case "HIGH":
		return 0
	case "MEDIUM":
		return 1
	case "LOW":
		return 2
	default:
		return 3
	}
}

func formatAuditPos(pos ast.Pos) string {
	if pos.File == "" {
		return ""
	}
	if pos.Line > 0 {
		return fmt.Sprintf("%s:%d", filepath.Base(pos.File), pos.Line)
	}
	return filepath.Base(pos.File)
}

func isSensitiveTagName(name string) bool {
	low := strings.ToLower(name)
	for _, kw := range sensitiveTagKeywords {
		if strings.Contains(low, kw) {
			return true
		}
	}
	return false
}

func classifyTagProves(ctx context.Context, cp *checker.CheckedProgram, base string, pred ast.Expr, solverBin string) smt.PredicateVacuity {
	if solverBin != "" {
		return smt.CheckPredicateVacuity(ctx, cp, base, solverBin)
	}
	if lit, ok := pred.(*ast.LitExpr); ok && lit.Lit.Kind == ast.LitBool {
		if lit.Lit.Bool {
			return smt.PredicateVacuity{Status: "VACUOUS_TRUE"}
		}
		return smt.PredicateVacuity{Status: "UNSAT"}
	}
	return smt.PredicateVacuity{Status: "UNVERIFIED", Detail: "solver not configured"}
}

func allTransitiveWritesGated(cp *checker.CheckedProgram, start string) bool {
	visited := map[string]bool{start: true}
	queue := []string{start}
	foundGated := false
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		curHasWritingFlowCallee := false
		for _, callee := range cp.CallGraph[cur] {
			fi := cp.Funcs[callee]
			if fi == nil || fi.Decl == nil || !fi.Decl.IsFlow {
				continue
			}
			if len(fi.Writes) > 0 {
				curHasWritingFlowCallee = true
			}
			if visited[callee] {
				continue
			}
			visited[callee] = true
			if len(fi.Requires) > 0 || len(fi.Consumes) > 0 {
				if len(fi.Writes) > 0 {
					foundGated = true
				}
				continue
			}
			if fi.Decl.Body == nil || blockHasDirectEmit(fi.Decl.Body) {
				if len(fi.Writes) > 0 || (fi.Decl.Body != nil && blockHasDirectEmit(fi.Decl.Body)) {
					return false
				}
				continue
			}
			queue = append(queue, callee)
		}
		if cur != start {
			if cfi := cp.Funcs[cur]; cfi != nil && len(cfi.Writes) > 0 && !curHasWritingFlowCallee {
				return false
			}
		}
	}
	return foundGated
}

func blockHasDirectEmit(blk *ast.BlockStmt) bool {
	found := false
	var walkBlock func(*ast.BlockStmt)
	var walkExpr func(ast.Expr)
	walkExpr = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch x := e.(type) {
		case *ast.MatchExpr:
			walkExpr(x.Subject)
			for i := range x.Arms {
				walkBlock(x.Arms[i].Body)
				walkExpr(x.Arms[i].Expr)
			}
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.TryExpr:
			walkExpr(x.X)
		case *ast.CallExpr:
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
			}
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ast.WithExpr:
			walkExpr(x.Base)
			for _, u := range x.Updates {
				walkExpr(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkExpr(en.Key)
				walkExpr(en.Value)
			}
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil || found {
			return
		}
		for _, s := range b.Stmts {
			switch x := s.(type) {
			case *ast.EmitStmt:
				found = true
				return
			case *ast.BlockStmt:
				walkBlock(x)
			case *ast.IfStmt:
				for _, br := range x.Branches {
					walkExpr(br.Cond)
					walkBlock(br.Body)
				}
				walkBlock(x.Else)
			case *ast.WhileStmt:
				walkExpr(x.Cond)
				walkBlock(x.Body)
			case *ast.ForInStmt:
				walkExpr(x.Iter)
				walkBlock(x.Body)
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			}
		}
	}
	walkBlock(blk)
	return found
}

func isAuditSchemaGetCall(cp *checker.CheckedProgram, e ast.Expr) bool {
	call, ok := e.(*ast.CallExpr)
	if !ok || len(call.Args) != 0 {
		return false
	}
	parts, ok := ast.FlattenFieldChain(call.Fun)
	if !ok || len(parts) < 3 || parts[len(parts)-1] != "get" {
		return false
	}
	_, exists := cp.Schemas[parts[0]]
	return exists
}

func blockHasGateCheck(cp *checker.CheckedProgram, blk *ast.BlockStmt) bool {
	found := false
	var walkBlock func(*ast.BlockStmt)
	var walkExpr func(ast.Expr)
	walkExpr = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch x := e.(type) {
		case *ast.MatchExpr:
			found = true
		case *ast.TryExpr:
			if !isAuditSchemaGetCall(cp, x.X) {
				found = true
				return
			}
		case *ast.CallExpr:
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if id.Name == "Err" {
					found = true
					return
				}
				if fi := cp.Funcs[id.Name]; fi != nil && fi.Decl.IsFlow {
					found = true
					return
				}
				if _, isExt := cp.Externs[id.Name]; isExt {
					found = true
					return
				}
			}
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
			}
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ast.WithExpr:
			walkExpr(x.Base)
			for _, u := range x.Updates {
				walkExpr(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkExpr(en.Key)
				walkExpr(en.Value)
			}
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil || found {
			return
		}
		for _, s := range b.Stmts {
			switch x := s.(type) {
			case *ast.IfStmt, *ast.WhileStmt, *ast.ForInStmt:
				found = true
				return
			case *ast.BlockStmt:
				walkBlock(x)
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.EmitStmt:
				walkExpr(x.KeyExp)
				walkExpr(x.Value)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			}
		}
	}
	walkBlock(blk)
	return found
}

func formatAuditConstraint(c ast.Constraint) string {
	switch c.Kind {
	case "nonempty":
		return "nonempty"
	case "len":
		return fmt.Sprintf("len(%d, %d)", c.MinInt, c.MaxInt)
	case "min_len":
		return fmt.Sprintf("min_len(%d)", c.MinInt)
	case "max_len":
		return fmt.Sprintf("max_len(%d)", c.MaxInt)
	case "range":
		if c.IsFloat {
			return fmt.Sprintf("range(%s, %s)", strconv.FormatFloat(c.MinFlt, 'g', -1, 64), strconv.FormatFloat(c.MaxFlt, 'g', -1, 64))
		}
		return fmt.Sprintf("range(%d, %d)", c.MinInt, c.MaxInt)
	default:
		if c.Arg != "" {
			return fmt.Sprintf("%s(%s)", c.Kind, strconv.Quote(c.Arg))
		}
		return c.Kind
	}
}

func baseKindLabel(k types.Kind) string {
	switch k {
	case types.KInt:
		return "int"
	case types.KFloat:
		return "float"
	case types.KBool:
		return "bool"
	case types.KString:
		return "string"
	default:
		return fmt.Sprintf("%v", k)
	}
}

func auditNamedType(ctx context.Context, name string, t *types.Type, solverBin string, maxB int) (TypeBoundaryPreview, string) {
	prev := TypeBoundaryPreview{
		TypeName:  name,
		Base:      baseKindLabel(t.Base),
		Inhabited: "UNKNOWN",
		Samples:   []string{},
	}
	for _, c := range t.Constraints {
		prev.Constraints = append(prev.Constraints, formatAuditConstraint(c))
	}
	seen := make(map[string]bool)
	addSample := func(s string) {
		if len(prev.Samples) >= maxB || seen[s] {
			return
		}
		seen[s] = true
		prev.Samples = append(prev.Samples, s)
	}

	if t.IsUnion {
		prev.Constraints = []string{fmt.Sprintf("union(%d)", len(t.Literals))}
		if len(t.Literals) == 0 {
			prev.Inhabited = "NO"
			prev.Detail = "empty literal union"
			return prev, prev.Detail
		}
		prev.Inhabited = "YES"
		idxs := []int{0}
		if len(t.Literals) > 1 {
			idxs = append(idxs, len(t.Literals)-1)
		}
		for i := 1; i < len(t.Literals)-1 && len(idxs) < maxB; i++ {
			idxs = append(idxs, i)
		}
		for _, idx := range idxs {
			addSample(ast.FormatExpr(&ast.LitExpr{Lit: t.Literals[idx]}))
		}
		return prev, ""
	}

	switch t.Base {
	case types.KBool:
		if len(t.Constraints) > 0 {
			prev.Inhabited = "UNKNOWN"
			prev.Detail = fmt.Sprintf("unsupported bool constraint %q", t.Constraints[0].Kind)
			return prev, ""
		}
		prev.Inhabited = "YES"
		addSample("false")
		addSample("true")
		return prev, ""

	case types.KInt:
		lo := int64(math.MinInt64)
		hi := int64(math.MaxInt64)
		unsupReason := ""
		for _, c := range t.Constraints {
			if c.Kind == "range" && !c.IsFloat {
				if c.MinInt > lo {
					lo = c.MinInt
				}
				if c.MaxInt < hi {
					hi = c.MaxInt
				}
			} else if unsupReason == "" {
				if c.Kind == "range" && c.IsFloat {
					unsupReason = "unsupported floating-point range constraint on int type"
				} else {
					unsupReason = fmt.Sprintf("unsupported integer constraint %q", c.Kind)
				}
			}
		}
		if lo > hi {
			prev.Inhabited = "NO"
			prev.Detail = fmt.Sprintf("conflicting integer range (min %d > max %d)", lo, hi)
			return prev, prev.Detail
		}
		if unsupReason != "" {
			prev.Inhabited = "UNKNOWN"
			prev.Detail = unsupReason
			return prev, ""
		}
		prev.Inhabited = "YES"
		cands := []int64{lo, hi}
		if lo < hi {
			cands = append(cands, lo+1)
			cands = append(cands, hi-1)
		}
		for _, mid := range []int64{0, 1, -1} {
			if mid >= lo && mid <= hi {
				cands = append(cands, mid)
			}
		}
		for _, v := range cands {
			addSample(strconv.FormatInt(v, 10))
		}
		return prev, ""

	case types.KFloat:
		hasLo, hasHi := false, false
		var lo, hi float64
		unsupReason := ""
		for _, c := range t.Constraints {
			if c.Kind == "range" {
				cLo, cHi := c.MinFlt, c.MaxFlt
				if !c.IsFloat {
					cLo, cHi = float64(c.MinInt), float64(c.MaxInt)
				}
				if math.IsNaN(cLo) || math.IsNaN(cHi) {
					prev.Inhabited = "NO"
					prev.Detail = "float range contains NaN bound"
					return prev, prev.Detail
				}
				if !hasLo || cLo > lo {
					lo = cLo
					hasLo = true
				}
				if !hasHi || cHi < hi {
					hi = cHi
					hasHi = true
				}
			} else if unsupReason == "" {
				unsupReason = fmt.Sprintf("unsupported float constraint %q", c.Kind)
			}
		}
		if hasLo && hasHi && lo > hi {
			prev.Inhabited = "NO"
			prev.Detail = fmt.Sprintf("conflicting float range (min %g > max %g)", lo, hi)
			return prev, prev.Detail
		}
		if unsupReason != "" {
			prev.Inhabited = "UNKNOWN"
			prev.Detail = unsupReason
			return prev, ""
		}
		prev.Inhabited = "YES"
		if hasLo {
			addSample(strconv.FormatFloat(lo, 'g', -1, 64))
		}
		if hasHi {
			addSample(strconv.FormatFloat(hi, 'g', -1, 64))
		}
		if hasLo && hasHi && !math.IsInf(lo, 0) && !math.IsInf(hi, 0) {
			mid := lo + (hi-lo)/2
			if !math.IsInf(mid, 0) && !math.IsNaN(mid) {
				addSample(strconv.FormatFloat(mid, 'g', -1, 64))
			}
		} else if !hasLo && !hasHi {
			addSample("0")
			addSample("1")
			addSample("-1")
		} else if hasLo {
			addSample(strconv.FormatFloat(lo+1, 'g', -1, 64))
		} else {
			addSample(strconv.FormatFloat(hi-1, 'g', -1, 64))
		}
		return prev, ""

	case types.KString:
		if reason := staticStringContradiction(t.Constraints); reason != "" {
			prev.Inhabited = "NO"
			prev.Detail = reason
			return prev, reason
		}
		for _, cand := range deterministicStringCandidates(t.Constraints) {
			if len(prev.Samples) >= maxB {
				break
			}
			if validateStringForType(t, cand) {
				addSample(strconv.Quote(cand))
			}
		}
		if solverBin != "" {
			status, models, detail := smt.SampleTypeModels(ctx, solverBin, t, 2)
			switch status {
			case "UNSAT":
				prev.Inhabited = "NO"
				prev.Samples = []string{}
				prev.Detail = "SMT solver proved string constraints unsatisfiable"
				if detail != "" {
					prev.Detail += " (" + detail + ")"
				}
				return prev, prev.Detail
			case "SAT":
				for _, m := range models {
					if raw, err := strconv.Unquote(m); err == nil && validateStringForType(t, raw) {
						addSample(strconv.Quote(raw))
					}
				}
				if len(prev.Samples) == 0 {
					prev.Detail = "solver reported SAT but no witness validated against string constraints"
				}
			default:
				if detail != "" && len(prev.Samples) == 0 {
					prev.Detail = detail
				}
			}
		}
		if len(prev.Samples) > 0 {
			prev.Inhabited = "YES"
		}
		return prev, ""
	}
	return prev, ""
}

func staticStringContradiction(constraints []ast.Constraint) string {
	minLen := int64(0)
	maxLen := int64(math.MaxInt64)
	var prefixes, suffixes, contains []string
	for _, c := range constraints {
		switch c.Kind {
		case "nonempty":
			if minLen < 1 {
				minLen = 1
			}
		case "len":
			if !c.IsFloat {
				if c.MinInt > minLen {
					minLen = c.MinInt
				}
				if c.MaxInt < maxLen {
					maxLen = c.MaxInt
				}
			}
		case "min_len":
			if !c.IsFloat && c.MinInt > minLen {
				minLen = c.MinInt
			}
		case "max_len":
			if !c.IsFloat && c.MaxInt < maxLen {
				maxLen = c.MaxInt
			}
		case "prefix":
			prefixes = append(prefixes, c.Arg)
			if rl := int64(utf8.RuneCountInString(c.Arg)); rl > minLen {
				minLen = rl
			}
		case "suffix":
			suffixes = append(suffixes, c.Arg)
			if rl := int64(utf8.RuneCountInString(c.Arg)); rl > minLen {
				minLen = rl
			}
		case "contains":
			contains = append(contains, c.Arg)
			if rl := int64(utf8.RuneCountInString(c.Arg)); rl > minLen {
				minLen = rl
			}
		case "pattern", "matches":
			if re, err := syntax.Parse(c.Arg, syntax.Perl); err == nil && re.Simplify().Op == syntax.OpNoMatch {
				return fmt.Sprintf("regex pattern %q never matches any string", c.Arg)
			}
		}
	}
	if maxLen < 0 {
		return fmt.Sprintf("negative maximum string length (%d)", maxLen)
	}
	if minLen > maxLen {
		return fmt.Sprintf("conflicting string length bounds (min %d > max %d)", minLen, maxLen)
	}
	longestPref := ""
	for _, p := range prefixes {
		if len(p) > len(longestPref) {
			if !strings.HasPrefix(p, longestPref) {
				return fmt.Sprintf("conflicting prefixes %q and %q", longestPref, p)
			}
			longestPref = p
		} else if !strings.HasPrefix(longestPref, p) {
			return fmt.Sprintf("conflicting prefixes %q and %q", longestPref, p)
		}
	}
	longestSuff := ""
	for _, s := range suffixes {
		if len(s) > len(longestSuff) {
			if !strings.HasSuffix(s, longestSuff) {
				return fmt.Sprintf("conflicting suffixes %q and %q", longestSuff, s)
			}
			longestSuff = s
		} else if !strings.HasSuffix(longestSuff, s) {
			return fmt.Sprintf("conflicting suffixes %q and %q", longestSuff, s)
		}
	}
	if longestPref != "" && longestSuff != "" {
		merged := mergePrefixSuffix(longestPref, longestSuff)
		if int64(utf8.RuneCountInString(merged)) > maxLen {
			return fmt.Sprintf("prefix %q and suffix %q require length >= %d, exceeding max_len %d", longestPref, longestSuff, utf8.RuneCountInString(merged), maxLen)
		}
	}
	if minLen == maxLen && longestPref != "" && longestSuff != "" {
		// When both prefix and suffix span the exact fixed length, they must agree at overlapping indices.
		pr := []rune(longestPref)
		sr := []rune(longestSuff)
		exact := int(minLen)
		for i := 0; i < len(pr); i++ {
			j := i - (exact - len(sr))
			if j >= 0 && j < len(sr) && pr[i] != sr[j] {
				return fmt.Sprintf("prefix %q and suffix %q conflict at fixed length %d", longestPref, longestSuff, exact)
			}
		}
	}
	for _, sub := range contains {
		if int64(utf8.RuneCountInString(sub)) > maxLen {
			return fmt.Sprintf("required substring %q exceeds max_len %d", sub, maxLen)
		}
	}
	return ""
}

func mergePrefixSuffix(pref, suff string) string {
	pr := []rune(pref)
	sr := []rune(suff)
	maxOv := len(pr)
	if len(sr) < maxOv {
		maxOv = len(sr)
	}
	for ov := maxOv; ov > 0; ov-- {
		match := true
		for i := 0; i < ov; i++ {
			if pr[len(pr)-ov+i] != sr[i] {
				match = false
				break
			}
		}
		if match {
			return pref + string(sr[ov:])
		}
	}
	return pref + suff
}

func deterministicStringCandidates(constraints []ast.Constraint) []string {
	minLen := 0
	maxLen := -1
	longestPref := ""
	longestSuff := ""
	var contains []string
	var patterns []string
	for _, c := range constraints {
		switch c.Kind {
		case "nonempty":
			if minLen < 1 {
				minLen = 1
			}
		case "len":
			if !c.IsFloat {
				if int(c.MinInt) > minLen && c.MinInt <= 128 {
					minLen = int(c.MinInt)
				}
				if c.MaxInt >= 0 && c.MaxInt <= 128 && (maxLen < 0 || int(c.MaxInt) < maxLen) {
					maxLen = int(c.MaxInt)
				}
			}
		case "min_len":
			if !c.IsFloat && int(c.MinInt) > minLen && c.MinInt <= 128 {
				minLen = int(c.MinInt)
			}
		case "max_len":
			if !c.IsFloat && c.MaxInt >= 0 && c.MaxInt <= 128 && (maxLen < 0 || int(c.MaxInt) < maxLen) {
				maxLen = int(c.MaxInt)
			}
		case "prefix":
			if len(c.Arg) > len(longestPref) {
				longestPref = c.Arg
			}
		case "suffix":
			if len(c.Arg) > len(longestSuff) {
				longestSuff = c.Arg
			}
		case "contains":
			contains = append(contains, c.Arg)
		case "pattern", "matches":
			patterns = append(patterns, c.Arg)
		}
	}

	var out []string
	seen := make(map[string]bool)
	push := func(s string) {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	base := mergePrefixSuffix(longestPref, longestSuff)
	for _, sub := range contains {
		if !strings.Contains(base, sub) {
			base = longestPref + sub + longestSuff
			break
		}
	}
	buildPadded := func(target int, fill string) string {
		cur := utf8.RuneCountInString(base)
		if cur >= target {
			return base
		}
		pad := strings.Repeat(fill, target-cur)
		if longestSuff != "" && strings.HasSuffix(base, longestSuff) {
			return strings.TrimSuffix(base, longestSuff) + pad + longestSuff
		}
		return base + pad
	}
	if minLen == 0 && base == "" {
		push("")
	}
	push(buildPadded(minLen, "a"))
	if maxLen >= minLen && maxLen <= 64 {
		push(buildPadded(maxLen, "a"))
		if maxLen > minLen {
			push(buildPadded(minLen, "z"))
		}
	} else {
		push(buildPadded(minLen+1, "a"))
		if minLen > 0 {
			push(buildPadded(minLen, "z"))
		}
	}
	for _, pat := range patterns {
		for _, w := range synthesizeRegexSamples(pat, 4) {
			push(w)
			if longestPref != "" && !strings.HasPrefix(w, longestPref) {
				push(longestPref + w)
			}
			if longestSuff != "" && !strings.HasSuffix(w, longestSuff) {
				push(w + longestSuff)
			}
			if longestPref != "" && longestSuff != "" {
				push(longestPref + w + longestSuff)
			}
		}
	}
	return out
}

func validateStringForType(t *types.Type, s string) bool {
	if !utf8.ValidString(s) {
		return false
	}
	rl := int64(utf8.RuneCountInString(s))
	for i, c := range t.Constraints {
		switch c.Kind {
		case "nonempty":
			if rl == 0 {
				return false
			}
		case "len":
			if !c.IsFloat && (rl < c.MinInt || rl > c.MaxInt) {
				return false
			}
		case "min_len":
			if !c.IsFloat && rl < c.MinInt {
				return false
			}
		case "max_len":
			if !c.IsFloat && rl > c.MaxInt {
				return false
			}
		case "prefix":
			if !strings.HasPrefix(s, c.Arg) {
				return false
			}
		case "suffix":
			if !strings.HasSuffix(s, c.Arg) {
				return false
			}
		case "contains":
			if !strings.Contains(s, c.Arg) {
				return false
			}
		case "pattern", "matches":
			var re *regexp.Regexp
			if t.CompiledRE != nil {
				re = t.CompiledRE[i]
			}
			if re == nil {
				compiled, err := regexp.Compile(c.Arg)
				if err != nil {
					return false
				}
				re = compiled
			}
			if !re.MatchString(s) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func synthesizeRegexSamples(pat string, limit int) []string {
	re, err := syntax.Parse(pat, syntax.Perl)
	if err != nil {
		return nil
	}
	var gen func(r *syntax.Regexp, pickMax bool, depth int) (string, bool)
	gen = func(r *syntax.Regexp, pickMax bool, depth int) (string, bool) {
		if r == nil || depth > 32 {
			return "", false
		}
		switch r.Op {
		case syntax.OpNoMatch:
			return "", false
		case syntax.OpEmptyMatch, syntax.OpBeginLine, syntax.OpEndLine, syntax.OpBeginText, syntax.OpEndText, syntax.OpWordBoundary, syntax.OpNoWordBoundary:
			return "", true
		case syntax.OpLiteral:
			return string(r.Rune), true
		case syntax.OpCharClass:
			if len(r.Rune) < 2 {
				return "", false
			}
			if pickMax {
				for i := len(r.Rune) - 2; i >= 0; i -= 2 {
					if ch, ok := pickPrintableRune(r.Rune[i], r.Rune[i+1], true); ok {
						return string(ch), true
					}
				}
				return string(r.Rune[len(r.Rune)-1]), true
			}
			for i := 0; i+1 < len(r.Rune); i += 2 {
				if ch, ok := pickPrintableRune(r.Rune[i], r.Rune[i+1], false); ok {
					return string(ch), true
				}
			}
			return string(r.Rune[0]), true
		case syntax.OpAnyCharNotNL, syntax.OpAnyChar:
			if pickMax {
				return "z", true
			}
			return "a", true
		case syntax.OpCapture:
			if len(r.Sub) == 0 {
				return "", true
			}
			return gen(r.Sub[0], pickMax, depth+1)
		case syntax.OpConcat:
			var b strings.Builder
			for _, sub := range r.Sub {
				part, ok := gen(sub, pickMax, depth+1)
				if !ok {
					return "", false
				}
				b.WriteString(part)
			}
			return b.String(), true
		case syntax.OpAlternate:
			if len(r.Sub) == 0 {
				return "", false
			}
			if pickMax {
				for i := len(r.Sub) - 1; i >= 0; i-- {
					if s, ok := gen(r.Sub[i], true, depth+1); ok {
						return s, true
					}
				}
				return "", false
			}
			for _, sub := range r.Sub {
				if s, ok := gen(sub, false, depth+1); ok {
					return s, true
				}
			}
			return "", false
		case syntax.OpStar:
			if !pickMax {
				return "", true
			}
			unit, ok := gen(r.Sub[0], true, depth+1)
			if !ok {
				return "", true
			}
			return unit + unit, true
		case syntax.OpPlus:
			unit, ok := gen(r.Sub[0], pickMax, depth+1)
			if !ok {
				return "", false
			}
			if pickMax {
				return unit + unit, true
			}
			return unit, true
		case syntax.OpQuest:
			if !pickMax {
				return "", true
			}
			unit, ok := gen(r.Sub[0], true, depth+1)
			if !ok {
				return "", true
			}
			return unit, true
		case syntax.OpRepeat:
			count := r.Min
			if pickMax {
				if r.Max < 0 {
					count = r.Min + 1
				} else if r.Max > r.Min {
					count = r.Max
					if count > r.Min+8 {
						count = r.Min + 8
					}
				}
			}
			if count > 64 {
				count = 64
			}
			if count == 0 {
				return "", true
			}
			unit, ok := gen(r.Sub[0], pickMax, depth+1)
			if !ok {
				return "", false
			}
			return strings.Repeat(unit, count), true
		}
		return "", false
	}
	var out []string
	seen := make(map[string]bool)
	add := func(s string) {
		if len(out) < limit && !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	if s, ok := gen(re, false, 0); ok {
		add(s)
	}
	if s, ok := gen(re, true, 0); ok {
		add(s)
	}
	if re.Op == syntax.OpAlternate {
		for _, sub := range re.Sub {
			if len(out) >= limit {
				break
			}
			if s, ok := gen(sub, false, 0); ok {
				add(s)
			}
		}
	}
	return out
}

func pickPrintableRune(lo, hi rune, preferHigh bool) (rune, bool) {
	if hi < 0x21 || lo > 0x7E {
		if lo <= unicode.MaxRune {
			if preferHigh && hi >= 0x20 && (hi < 0xD800 || hi > 0xDFFF) && hi <= 0x2FFFF {
				return hi, true
			}
			if lo >= 0x20 && (lo < 0xD800 || lo > 0xDFFF) && lo <= 0x2FFFF {
				return lo, true
			}
		}
		return 0, false
	}
	if lo < 0x21 {
		lo = 0x21
	}
	if hi > 0x7E {
		hi = 0x7E
	}
	if preferHigh {
		return hi, true
	}
	return lo, true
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
