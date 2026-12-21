package manifest

import (
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"sort"
	"strings"
)

// Manifest is a deterministic, machine-readable snapshot of a Probatio Ire program's
// public contracts: refined/union types, structs, schemas, tags, extern FFI
// boundaries, pure functions, and effectful flows.
type Manifest struct {
	Version     int               `json:"version"`
	Types       []TypeEntry       `json:"types"`
	OpaqueTypes []OpaqueTypeEntry `json:"opaque_types,omitempty"`
	Structs     []StructEntry     `json:"structs"`
	Schemas     []SchemaEntry     `json:"schemas"`
	Tags        []string          `json:"tags"`
	TagProves   map[string]string `json:"tag_proves,omitempty"`
	Invariants  []InvariantEntry  `json:"invariants,omitempty"`
	Externs     []ExternEntry     `json:"externs"`
	Funcs       []FuncEntry       `json:"funcs"`
}

type InvariantEntry struct {
	Name    string   `json:"name"`
	Expr    string   `json:"expr"`
	Schemas []string `json:"schemas,omitempty"`
}

type ConstraintEntry struct {
	Kind    string   `json:"kind"`
	MinInt  *int64   `json:"min_int,omitempty"`
	MaxInt  *int64   `json:"max_int,omitempty"`
	MinFlt  *float64 `json:"min_flt,omitempty"`
	MaxFlt  *float64 `json:"max_flt,omitempty"`
	IsFloat bool     `json:"is_float,omitempty"`
	Arg     string   `json:"arg,omitempty"`
	Text    string   `json:"text"`
}

type TypeEntry struct {
	Name        string            `json:"name"`
	Base        string            `json:"base"`
	IsUnion     bool              `json:"is_union,omitempty"`
	Literals    []string          `json:"literals,omitempty"`
	Constraints []ConstraintEntry `json:"constraints,omitempty"`
	Rule        string            `json:"rule"`
	Accepts     int               `json:"accepts,omitempty"`
	Rejects     int               `json:"rejects,omitempty"`
}

type FieldEntry struct {
	Name     string `json:"name"`
	Type     string `json:"type"`
	Optional bool   `json:"optional,omitempty"`
}

type StructEntry struct {
	Name   string       `json:"name"`
	Fields []FieldEntry `json:"fields"`
}

type SchemaEntry struct {
	Name   string       `json:"name"`
	File   string       `json:"file"`
	Fields []FieldEntry `json:"fields"`
}

type OpaqueTypeEntry struct {
	Name      string `json:"name"`
	GoPkg     string `json:"go_pkg"`
	GoType    string `json:"go_type"`
	IsPointer bool   `json:"is_pointer,omitempty"`
}

type ExternEntry struct {
	Name         string   `json:"name"`
	Pure         bool     `json:"pure"`
	GoPkg        string   `json:"go_pkg"`
	GoSymbol     string   `json:"go_symbol"`
	Params       []string `json:"params"`
	ParamGoTypes []string `json:"param_go_types,omitempty"`
	Return       string   `json:"return"`
	ReturnGoType string   `json:"return_go_type,omitempty"`
	Lift         string   `json:"lift,omitempty"`
}

type FuncEntry struct {
	Name     string   `json:"name"`
	Kind     string   `json:"kind"` // "fn" or "flow"
	Params   []string `json:"params"`
	Return   string   `json:"return"`
	Reads    []string `json:"reads,omitempty"`
	Writes   []string `json:"writes,omitempty"`
	Requires []string `json:"requires,omitempty"`
	Consumes []string `json:"consumes,omitempty"`
	Produces []string `json:"produces,omitempty"`
	Calls    []string `json:"calls,omitempty"`
}

// DiffEntry represents a single contract difference ordered by risk.
type DiffEntry struct {
	Risk   string `json:"risk"` // "HIGH", "MEDIUM", "LOW"
	Kind   string `json:"kind"`
	Symbol string `json:"symbol"`
	Detail string `json:"detail"`
}

// TraceReport compares observed runtime JSON access logs against declared flow
// read/write capabilities. It is informational and never rewrites contracts.
type TraceReport struct {
	OK               bool     `json:"ok"`
	EventCount       int      `json:"event_count"`
	UnknownFiles     []string `json:"unknown_files"`
	UnknownFlows     []string `json:"unknown_flows"`
	UndeclaredReads  []string `json:"undeclared_reads"`
	UndeclaredWrites []string `json:"undeclared_writes"`
	UnusedReads      []string `json:"unused_reads"`
	UnusedWrites     []string `json:"unused_writes"`
}

// Build constructs a deterministic Manifest from a CheckedProgram.
func Build(cp *checker.CheckedProgram) *Manifest {
	m := &Manifest{
		Version: 1,
		Types:   []TypeEntry{},
		Structs: []StructEntry{},
		Schemas: []SchemaEntry{},
		Tags:    []string{},
		Externs: []ExternEntry{},
		Funcs:   []FuncEntry{},
	}

	typeNames := sortedCopy(cp.TypeOrder)
	for _, name := range typeNames {
		if strings.HasPrefix(name, "__anon_") {
			continue
		}
		t := cp.Types[name]
		te := TypeEntry{
			Name:    name,
			Base:    types.PrimitiveName(t.Base),
			IsUnion: t.IsUnion,
			Rule:    t.DescribeRule(),
			Accepts: cp.AcceptCounts[name],
			Rejects: cp.RejectCounts[name],
		}
		if t.IsUnion {
			lits := make([]string, 0, len(t.Literals))
			for _, l := range t.Literals {
				lits = append(lits, types.FormatLiteral(l))
			}
			sort.Strings(lits)
			te.Literals = lits
		}
		if len(t.Constraints) > 0 {
			cs := make([]ConstraintEntry, 0, len(t.Constraints))
			for _, c := range t.Constraints {
				cs = append(cs, constraintEntry(c))
			}
			sort.Slice(cs, func(i, j int) bool { return cs[i].Text < cs[j].Text })
			te.Constraints = cs
		}
		m.Types = append(m.Types, te)
	}

	for _, name := range sortedCopy(cp.StructOrder) {
		st := cp.Structs[name]
		fields := make([]FieldEntry, 0, len(st.Fields))
		for _, f := range st.Fields {
			fields = append(fields, FieldEntry{Name: f.Name, Type: f.Type.String()})
		}
		m.Structs = append(m.Structs, StructEntry{Name: name, Fields: fields})
	}

	for _, name := range sortedCopy(cp.SchemaOrder) {
		sc := cp.Schemas[name]
		fields := make([]FieldEntry, 0, len(sc.Fields))
		for _, f := range sc.Fields {
			fields = append(fields, FieldEntry{
				Name:     f.Path,
				Type:     f.Type.String(),
				Optional: f.Optional,
			})
		}
		sort.Slice(fields, func(i, j int) bool { return fields[i].Name < fields[j].Name })
		m.Schemas = append(m.Schemas, SchemaEntry{
			Name:   sc.Name,
			File:   normalizeSchemaPath(sc.File),
			Fields: fields,
		})
	}

	m.Tags = sortedCopy(cp.TagOrder)
	if len(cp.TagProvesText) > 0 {
		m.TagProves = make(map[string]string, len(cp.TagProvesText))
		for k, v := range cp.TagProvesText {
			m.TagProves[k] = v
		}
	}
	for _, name := range sortedCopy(cp.InvariantOrder) {
		inv := cp.Invariants[name]
		if inv == nil {
			continue
		}
		m.Invariants = append(m.Invariants, InvariantEntry{
			Name:    name,
			Expr:    inv.ExprText,
			Schemas: sortedCopy(inv.Schemas),
		})
	}

	for _, name := range cp.ActiveOpaqueNames() {
		ot := cp.Opaques[name]
		m.OpaqueTypes = append(m.OpaqueTypes, OpaqueTypeEntry{
			Name:      ot.Name,
			GoPkg:     ot.GoPkg,
			GoType:    ot.GoType,
			IsPointer: ot.IsPointer,
		})
	}

	for _, name := range cp.ActiveExternNames() {
		ex := cp.Externs[name]
		params := make([]string, 0, len(ex.Params))
		paramGo := make([]string, len(ex.Params))
		hasParamGo := false
		for i, pt := range ex.Params {
			params = append(params, pt.String())
			if i < len(ex.Decl.Params) && ex.Decl.Params[i].GoType != "" {
				paramGo[i] = ex.Decl.Params[i].GoType
				hasParamGo = true
			}
		}
		ee := ExternEntry{
			Name:         name,
			Pure:         ex.Decl.Pure,
			GoPkg:        ex.Decl.GoPkg,
			GoSymbol:     ex.Decl.GoSymbol,
			Params:       params,
			Return:       ex.Return.String(),
			ReturnGoType: ex.Decl.ReturnGoType,
			Lift:         ex.Decl.LiftMode,
		}
		if hasParamGo {
			ee.ParamGoTypes = paramGo
		}
		m.Externs = append(m.Externs, ee)
	}

	for _, name := range sortedCopy(cp.FuncOrder) {
		fi := cp.Funcs[name]
		kind := "fn"
		if fi.Decl.IsFlow {
			kind = "flow"
		}
		params := make([]string, 0, len(fi.Params))
		for i, pt := range fi.Params {
			if i < len(fi.Decl.Params) && fi.Decl.Params[i].Name != "" {
				params = append(params, fi.Decl.Params[i].Name+": "+pt.String())
			} else {
				params = append(params, pt.String())
			}
		}
		m.Funcs = append(m.Funcs, FuncEntry{
			Name:     name,
			Kind:     kind,
			Params:   params,
			Return:   fi.Return.String(),
			Reads:    sortedCopy(fi.Reads),
			Writes:   sortedCopy(fi.Writes),
			Requires: sortedCopy(fi.Requires),
			Consumes: sortedCopy(fi.Consumes),
			Produces: sortedCopy(fi.Produces),
			Calls:    dedupSorted(cp.CallGraph[name]),
		})
	}

	return m
}

func constraintEntry(c ast.Constraint) ConstraintEntry {
	e := ConstraintEntry{
		Kind:    c.Kind,
		IsFloat: c.IsFloat,
		Arg:     c.Arg,
		Text:    types.FormatConstraint(c),
	}
	if c.Kind == "range" || c.Kind == "len" {
		if c.IsFloat {
			lo, hi := c.MinFlt, c.MaxFlt
			e.MinFlt, e.MaxFlt = &lo, &hi
		} else {
			lo, hi := c.MinInt, c.MaxInt
			e.MinInt, e.MaxInt = &lo, &hi
		}
	} else if c.Kind == "min_len" {
		lo := c.MinInt
		e.MinInt = &lo
	} else if c.Kind == "max_len" {
		hi := c.MaxInt
		e.MaxInt = &hi
	}
	return e
}

func derefInt(p *int64) int64 {
	if p == nil {
		return 0
	}
	return *p
}

func derefFloat(p *float64) float64 {
	if p == nil {
		return 0
	}
	return *p
}

func sortedCopy(in []string) []string {
	out := make([]string, len(in))
	copy(out, in)
	sort.Strings(out)
	return out
}

func dedupSorted(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	s := toSet(in)
	return mapKeysSorted(s)
}

func toSet(in []string) map[string]bool {
	s := make(map[string]bool, len(in))
	for _, v := range in {
		s[v] = true
	}
	return s
}

func mapKeysSorted(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}
