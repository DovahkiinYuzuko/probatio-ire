package manifest

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

// Manifest is a deterministic, machine-readable snapshot of a Probatio Ire program's
// public contracts: refined/union types, structs, schemas, tags, extern FFI
// boundaries, pure functions, and effectful flows.
type Manifest struct {
	Version int           `json:"version"`
	Types       []TypeEntry       `json:"types"`
	OpaqueTypes []OpaqueTypeEntry `json:"opaque_types,omitempty"`
	Structs     []StructEntry     `json:"structs"`
	Schemas   []SchemaEntry     `json:"schemas"`
	Tags       []string          `json:"tags"`
	TagProves  map[string]string `json:"tag_proves,omitempty"`
	Invariants []InvariantEntry  `json:"invariants,omitempty"`
	Externs    []ExternEntry     `json:"externs"`
	Funcs      []FuncEntry       `json:"funcs"`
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

// FormatJSON renders m as indented UTF-8 JSON ending with a newline.
func FormatJSON(m *Manifest) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(m); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

// LoadJSON reads a previously exported manifest JSON file.
func LoadJSON(path string) (*Manifest, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	root, err := rt.ParseStrictJSON(data)
	if err != nil {
		return nil, fmt.Errorf("invalid strict manifest JSON %s: %w", path, err)
	}
	m, err := decodeManifestNode(root)
	if err != nil {
		return nil, fmt.Errorf("invalid manifest JSON %s: %w", path, err)
	}
	return m, nil
}

// FormatText formats m as a compact human-readable contract overview.
func FormatText(m *Manifest) string {
	var b strings.Builder
	if len(m.Types) > 0 {
		b.WriteString("Types:\n")
		for _, t := range m.Types {
			tests := ""
			if t.Accepts > 0 || t.Rejects > 0 {
				tests = fmt.Sprintf("  [accept:%d reject:%d]", t.Accepts, t.Rejects)
			}
			fmt.Fprintf(&b, "  type %s = %s%s\n", t.Name, t.Rule, tests)
		}
	}
	if len(m.Structs) > 0 {
		b.WriteString("Structs:\n")
		for _, s := range m.Structs {
			var fs []string
			for _, f := range s.Fields {
				fs = append(fs, f.Name+": "+f.Type)
			}
			fmt.Fprintf(&b, "  struct %s { %s }\n", s.Name, strings.Join(fs, ", "))
		}
	}
	if len(m.Schemas) > 0 {
		b.WriteString("Schemas:\n")
		for _, sc := range m.Schemas {
			fmt.Fprintf(&b, "  schema %s (%s)\n", sc.Name, sc.File)
			for _, f := range sc.Fields {
				fmt.Fprintf(&b, "    %s: %s\n", f.Name, f.Type)
			}
		}
	}
	if len(m.Tags) > 0 {
		fmt.Fprintf(&b, "Tags: %s\n", strings.Join(m.Tags, ", "))
	}
	if len(m.Invariants) > 0 {
		b.WriteString("Invariants:\n")
		for _, inv := range m.Invariants {
			fmt.Fprintf(&b, "  invariant %s (%s)\n", inv.Name, inv.Expr)
		}
	}
	if len(m.Externs) > 0 {
		b.WriteString("Externs:\n")
		for _, ex := range m.Externs {
			purity := "effectful"
			if ex.Pure {
				purity = "pure"
			}
			fmt.Fprintf(&b, "  extern [%s] %s(%s) -> %s  <= %s.%s\n",
				purity, ex.Name, strings.Join(ex.Params, ", "), ex.Return, ex.GoPkg, ex.GoSymbol)
		}
	}
	if len(m.Funcs) > 0 {
		b.WriteString("Functions & Flows:\n")
		for _, f := range m.Funcs {
			var meta []string
			if len(f.Reads) > 0 {
				meta = append(meta, "reads "+strings.Join(f.Reads, ", "))
			}
			if len(f.Writes) > 0 {
				meta = append(meta, "writes "+strings.Join(f.Writes, ", "))
			}
			if len(f.Requires) > 0 {
				meta = append(meta, "requires "+strings.Join(f.Requires, ", "))
			}
			if len(f.Consumes) > 0 {
				meta = append(meta, "consumes "+strings.Join(f.Consumes, ", "))
			}
			if len(f.Produces) > 0 {
				meta = append(meta, "produces "+strings.Join(f.Produces, ", "))
			}
			suffix := ""
			if len(meta) > 0 {
				suffix = "  [" + strings.Join(meta, "; ") + "]"
			}
			fmt.Fprintf(&b, "  %s %s(%s) -> %s%s\n",
				f.Kind, f.Name, strings.Join(f.Params, ", "), f.Return, suffix)
		}
	}
	return b.String()
}

// FormatMermaid emits a Mermaid flowchart of flows, pure functions, schemas,
// extern FFI calls, and proof tags. All labels are double-quoted for safety.
func FormatMermaid(m *Manifest) string {
	var b strings.Builder
	b.WriteString("flowchart LR\n")
	knownFuncs := make(map[string]bool, len(m.Funcs))
	knownExterns := make(map[string]bool, len(m.Externs))

	for _, sc := range m.Schemas {
		fmt.Fprintf(&b, "  schema_%s[(\"schema %s: %s\")]\n", sanitizeID(sc.Name), escMermaid(sc.Name), escMermaid(sc.File))
	}
	for _, ex := range m.Externs {
		knownExterns[ex.Name] = true
		tag := "effect"
		if ex.Pure {
			tag = "pure"
		}
		fmt.Fprintf(&b, "  ext_%s{{\"extern (%s): %s.%s\"}}\n", sanitizeID(ex.Name), tag, escMermaid(ex.GoPkg), escMermaid(ex.GoSymbol))
	}
	for _, f := range m.Funcs {
		knownFuncs[f.Name] = true
		label := fmt.Sprintf("%s %s", f.Kind, f.Name)
		if len(f.Requires) > 0 {
			label += " [req: " + strings.Join(f.Requires, ",") + "]"
		}
		if len(f.Consumes) > 0 {
			label += " [cons: " + strings.Join(f.Consumes, ",") + "]"
		}
		if len(f.Produces) > 0 {
			label += " [prod: " + strings.Join(f.Produces, ",") + "]"
		}
		if f.Kind == "flow" {
			fmt.Fprintf(&b, "  fn_%s([\"%s\"])\n", sanitizeID(f.Name), escMermaid(label))
		} else {
			fmt.Fprintf(&b, "  fn_%s[\"%s\"]\n", sanitizeID(f.Name), escMermaid(label))
		}
	}
	for _, f := range m.Funcs {
		src := "fn_" + sanitizeID(f.Name)
		for _, r := range f.Reads {
			scName := capSchema(r)
			fmt.Fprintf(&b, "  schema_%s -- \"read %s\" --> %s\n", sanitizeID(scName), escMermaid(r), src)
		}
		for _, w := range f.Writes {
			scName := capSchema(w)
			fmt.Fprintf(&b, "  %s -- \"write %s\" --> schema_%s\n", src, escMermaid(w), sanitizeID(scName))
		}
		for _, c := range f.Calls {
			if knownFuncs[c] {
				fmt.Fprintf(&b, "  %s --> fn_%s\n", src, sanitizeID(c))
			} else if knownExterns[c] {
				fmt.Fprintf(&b, "  %s --> ext_%s\n", src, sanitizeID(c))
			}
		}
	}
	return b.String()
}

// Diff compares an older Manifest against a newer one and sorts changes with
// HIGH-risk capability/contract expansions first.
func Diff(old, cur *Manifest) []DiffEntry {
	var out []DiffEntry

	oldTypes := map[string]TypeEntry{}
	for _, t := range old.Types {
		oldTypes[t.Name] = t
	}
	curTypes := map[string]TypeEntry{}
	for _, t := range cur.Types {
		curTypes[t.Name] = t
	}
	for name, ct := range curTypes {
		ot, exists := oldTypes[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "type_added", Symbol: name, Detail: "added type = " + ct.Rule})
			continue
		}
		if ot.Base != ct.Base || ot.IsUnion != ct.IsUnion {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "type_changed", Symbol: name, Detail: fmt.Sprintf("changed from %s to %s", ot.Rule, ct.Rule)})
			continue
		}
		if ct.IsUnion {
			oldSet := toSet(ot.Literals)
			curSet := toSet(ct.Literals)
			for _, lit := range ct.Literals {
				if !oldSet[lit] {
					out = append(out, DiffEntry{Risk: "HIGH", Kind: "union_widened", Symbol: name, Detail: "added union member " + lit})
				}
			}
			for _, lit := range ot.Literals {
				if !curSet[lit] {
					out = append(out, DiffEntry{Risk: "LOW", Kind: "union_narrowed", Symbol: name, Detail: "removed union member " + lit})
				}
			}
		} else {
			out = append(out, diffConstraints(name, ot.Constraints, ct.Constraints)...)
		}
	}
	for name := range oldTypes {
		if _, exists := curTypes[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "type_removed", Symbol: name, Detail: "removed type"})
		}
	}

	oldStructs := map[string]StructEntry{}
	for _, st := range old.Structs {
		oldStructs[st.Name] = st
	}
	curStructs := map[string]StructEntry{}
	for _, st := range cur.Structs {
		curStructs[st.Name] = st
	}
	for name, cs := range curStructs {
		osEntry, exists := oldStructs[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "struct_added", Symbol: name, Detail: "added struct"})
			continue
		}
		oldFields := map[string]FieldEntry{}
		for _, f := range osEntry.Fields {
			oldFields[f.Name] = f
		}
		curFields := map[string]FieldEntry{}
		for _, f := range cs.Fields {
			curFields[f.Name] = f
		}
		for fname, cf := range curFields {
			of, ok := oldFields[fname]
			if !ok {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "struct_field_added", Symbol: name + "." + fname, Detail: "added struct field of type " + cf.Type})
				continue
			}
			if !of.Optional && cf.Optional {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_relaxed", Symbol: name + "." + fname, Detail: "required struct field became optional"})
			} else if of.Optional && !cf.Optional {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_tightened", Symbol: name + "." + fname, Detail: "optional struct field became required"})
			}
			if stripOptionalType(of.Type) != stripOptionalType(cf.Type) {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_changed", Symbol: name + "." + fname, Detail: fmt.Sprintf("type changed from %s to %s", of.Type, cf.Type)})
			}
		}
		for fname := range oldFields {
			if _, ok := curFields[fname]; !ok {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "struct_field_removed", Symbol: name + "." + fname, Detail: "removed struct field"})
			}
		}
	}
	for name := range oldStructs {
		if _, exists := curStructs[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "struct_removed", Symbol: name, Detail: "removed struct"})
		}
	}

	oldSchemas := map[string]SchemaEntry{}
	for _, s := range old.Schemas {
		oldSchemas[s.Name] = s
	}
	curSchemas := map[string]SchemaEntry{}
	for _, s := range cur.Schemas {
		curSchemas[s.Name] = s
	}
	for name, cs := range curSchemas {
		osEntry, exists := oldSchemas[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_added", Symbol: name, Detail: "added schema backed by " + cs.File})
			continue
		}
		if osEntry.File != cs.File {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "schema_file_changed", Symbol: name, Detail: fmt.Sprintf("file changed from %s to %s", osEntry.File, cs.File)})
		}
		oldFields := map[string]FieldEntry{}
		for _, f := range osEntry.Fields {
			oldFields[f.Name] = f
		}
		curFields := map[string]FieldEntry{}
		for _, f := range cs.Fields {
			curFields[f.Name] = f
		}
		for fname, cf := range curFields {
			of, ok := oldFields[fname]
			if !ok {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_field_added", Symbol: name + "." + fname, Detail: "added field of type " + cf.Type})
				continue
			}
			if !of.Optional && cf.Optional {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "schema_field_relaxed", Symbol: name + "." + fname, Detail: "required field became optional"})
			} else if of.Optional && !cf.Optional {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "schema_field_tightened", Symbol: name + "." + fname, Detail: "optional field became required"})
			}
			if stripOptionalType(of.Type) != stripOptionalType(cf.Type) {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "schema_field_changed", Symbol: name + "." + fname, Detail: fmt.Sprintf("type changed from %s to %s", of.Type, cf.Type)})
			}
		}
		for fname := range oldFields {
			if _, ok := curFields[fname]; !ok {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_field_removed", Symbol: name + "." + fname, Detail: "removed schema field"})
			}
		}
	}
	for name := range oldSchemas {
		if _, exists := curSchemas[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "schema_removed", Symbol: name, Detail: "removed schema"})
		}
	}

	oldTags := map[string]string{}
	for _, tg := range old.Tags {
		oldTags[tagBaseName(tg)] = tg
	}
	curTags := map[string]string{}
	for _, tg := range cur.Tags {
		curTags[tagBaseName(tg)] = tg
	}
	for base, ctg := range curTags {
		otg, exists := oldTags[base]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "tag_added", Symbol: base, Detail: "added proof tag " + ctg})
		} else if otg != ctg {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "tag_changed", Symbol: base, Detail: fmt.Sprintf("tag declaration changed from %s to %s", otg, ctg)})
		}
	}
	for base, otg := range oldTags {
		if _, exists := curTags[base]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "tag_removed", Symbol: base, Detail: "removed proof tag " + otg})
		}
	}
	provesKeys := map[string]bool{}
	for k := range old.TagProves {
		provesKeys[k] = true
	}
	for k := range cur.TagProves {
		provesKeys[k] = true
	}
	var provesList []string
	for k := range provesKeys {
		provesList = append(provesList, k)
	}
	sort.Strings(provesList)
	for _, base := range provesList {
		op, hadOld := old.TagProves[base]
		np, hasNew := cur.TagProves[base]
		switch {
		case hadOld && !hasNew:
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "tag_proves_removed", Symbol: base, Detail: fmt.Sprintf("removed proves predicate (%s) from tag %s", op, base)})
		case !hadOld && hasNew:
			out = append(out, DiffEntry{Risk: "LOW", Kind: "tag_proves_added", Symbol: base, Detail: fmt.Sprintf("added proves predicate (%s) to tag %s", np, base)})
		case op != np:
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "tag_proves_changed", Symbol: base, Detail: fmt.Sprintf("tag %s proves predicate changed from (%s) to (%s)", base, op, np)})
		}
	}

	oldInvs := map[string]InvariantEntry{}
	for _, inv := range old.Invariants {
		oldInvs[inv.Name] = inv
	}
	curInvs := map[string]InvariantEntry{}
	for _, inv := range cur.Invariants {
		curInvs[inv.Name] = inv
	}
	for name, ci := range curInvs {
		oi, exists := oldInvs[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "invariant_added", Symbol: name, Detail: "added invariant (" + ci.Expr + ")"})
		} else if oi.Expr != ci.Expr {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "invariant_changed", Symbol: name, Detail: fmt.Sprintf("invariant changed from (%s) to (%s)", oi.Expr, ci.Expr)})
		}
	}
	for name, oi := range oldInvs {
		if _, exists := curInvs[name]; !exists {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "invariant_removed", Symbol: name, Detail: "removed invariant (" + oi.Expr + ")"})
		}
	}

	oldEx := map[string]ExternEntry{}
	for _, e := range old.Externs {
		oldEx[e.Name] = e
	}
	curEx := map[string]ExternEntry{}
	for _, e := range cur.Externs {
		curEx[e.Name] = e
	}
	for name, ce := range curEx {
		oe, exists := oldEx[name]
		if !exists {
			risk := "HIGH"
			kind := "extern_effect_added"
			if ce.Pure {
				risk = "MEDIUM"
				kind = "extern_pure_added"
			}
			out = append(out, DiffEntry{Risk: risk, Kind: kind, Symbol: name, Detail: fmt.Sprintf("bound to %s.%s", ce.GoPkg, ce.GoSymbol)})
			continue
		}
		if oe.Pure && !ce.Pure {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_purity_weakened", Symbol: name, Detail: "changed from extern pure fn to effectful extern fn"})
		} else if !oe.Pure && ce.Pure {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "extern_purity_tightened", Symbol: name, Detail: "changed to extern pure fn"})
		}
		if oe.GoPkg != ce.GoPkg || oe.GoSymbol != ce.GoSymbol {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_target_changed", Symbol: name, Detail: fmt.Sprintf("target changed from %s.%s to %s.%s", oe.GoPkg, oe.GoSymbol, ce.GoPkg, ce.GoSymbol)})
		}
		if !stringSliceEqual(oe.Params, ce.Params) {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_params_changed", Symbol: name, Detail: fmt.Sprintf("params changed from (%s) to (%s)", strings.Join(oe.Params, ", "), strings.Join(ce.Params, ", "))})
		}
		if !stringSliceEqual(oe.ParamGoTypes, ce.ParamGoTypes) {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_param_go_types_changed", Symbol: name, Detail: fmt.Sprintf("param go types changed from (%s) to (%s)", strings.Join(oe.ParamGoTypes, ", "), strings.Join(ce.ParamGoTypes, ", "))})
		}
		if oe.Return != ce.Return {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_return_changed", Symbol: name, Detail: fmt.Sprintf("return type changed from %s to %s", oe.Return, ce.Return)})
		}
		if oe.ReturnGoType != ce.ReturnGoType {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_return_go_type_changed", Symbol: name, Detail: fmt.Sprintf("return go type changed from %q to %q", oe.ReturnGoType, ce.ReturnGoType)})
		}
		if oe.Lift != ce.Lift {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "extern_lift_changed", Symbol: name, Detail: fmt.Sprintf("lift mode changed from %q to %q", oe.Lift, ce.Lift)})
		}
	}
	for name := range oldEx {
		if _, exists := curEx[name]; !exists {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "extern_removed", Symbol: name, Detail: "removed extern binding"})
		}
	}

	oldOp := map[string]OpaqueTypeEntry{}
	for _, o := range old.OpaqueTypes {
		oldOp[o.Name] = o
	}
	curOp := map[string]OpaqueTypeEntry{}
	for _, o := range cur.OpaqueTypes {
		curOp[o.Name] = o
	}
	for name, co := range curOp {
		oo, exists := oldOp[name]
		if !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "opaque_type_added", Symbol: name, Detail: fmt.Sprintf("added opaque type %s.%s", co.GoPkg, co.GoType)})
			continue
		}
		if oo.GoPkg != co.GoPkg || oo.GoType != co.GoType || oo.IsPointer != co.IsPointer {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "opaque_type_changed", Symbol: name, Detail: fmt.Sprintf("opaque type changed from %s.%s (ptr=%v) to %s.%s (ptr=%v)", oo.GoPkg, oo.GoType, oo.IsPointer, co.GoPkg, co.GoType, co.IsPointer)})
		}
	}
	for name, oo := range oldOp {
		if _, exists := curOp[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "opaque_type_removed", Symbol: name, Detail: fmt.Sprintf("removed opaque type %s.%s", oo.GoPkg, oo.GoType)})
		}
	}

	oldFn := map[string]FuncEntry{}
	for _, f := range old.Funcs {
		oldFn[f.Name] = f
	}
	curFn := map[string]FuncEntry{}
	for _, f := range cur.Funcs {
		curFn[f.Name] = f
	}
	for name, cf := range curFn {
		of, exists := oldFn[name]
		if !exists {
			if cf.Kind == "fn" {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "fn_added", Symbol: name, Detail: "added pure function"})
			} else {
				risk := "MEDIUM"
				if len(cf.Writes) > 0 || len(cf.Produces) > 0 {
					risk = "HIGH"
				}
				out = append(out, DiffEntry{Risk: risk, Kind: "flow_added", Symbol: name, Detail: fmt.Sprintf("added flow (reads=%v writes=%v produces=%v)", cf.Reads, cf.Writes, cf.Produces)})
			}
			continue
		}
		if of.Kind == "fn" && cf.Kind == "flow" {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "fn_to_flow", Symbol: name, Detail: "pure fn became effectful flow"})
		} else if of.Kind == "flow" && cf.Kind == "fn" {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "flow_to_fn", Symbol: name, Detail: "flow became pure fn"})
		}
		oldPT := paramTypes(of.Params)
		curPT := paramTypes(cf.Params)
		if !stringSliceEqual(oldPT, curPT) {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "func_params_changed", Symbol: name, Detail: fmt.Sprintf("params changed from (%s) to (%s)", strings.Join(of.Params, ", "), strings.Join(cf.Params, ", "))})
		} else if !stringSliceEqual(of.Params, cf.Params) {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "func_param_renamed", Symbol: name, Detail: fmt.Sprintf("param names changed from (%s) to (%s)", strings.Join(of.Params, ", "), strings.Join(cf.Params, ", "))})
		}
		if of.Return != cf.Return {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "func_return_changed", Symbol: name, Detail: fmt.Sprintf("return type changed from %s to %s", of.Return, cf.Return)})
		}
		for _, w := range cf.Writes {
			if !capCovered(of.Writes, w) {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "write_added", Symbol: name, Detail: "gained write capability " + w})
			}
		}
		for _, w := range of.Writes {
			if !capCovered(cf.Writes, w) {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "write_removed", Symbol: name, Detail: "dropped write capability " + w})
			}
		}
		for _, r := range cf.Reads {
			if !capCovered(of.Reads, r) {
				out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "read_added", Symbol: name, Detail: "gained read capability " + r})
			}
		}
		for _, r := range of.Reads {
			if !capCovered(cf.Reads, r) {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "read_removed", Symbol: name, Detail: "dropped read capability " + r})
			}
		}
		oldReq := toSet(of.Requires)
		curReq := toSet(cf.Requires)
		for _, t := range of.Requires {
			if !curReq[t] {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "requires_removed", Symbol: name, Detail: "removed required proof tag " + t})
			}
		}
		for _, t := range cf.Requires {
			if !oldReq[t] {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "requires_added", Symbol: name, Detail: "added required proof tag " + t})
			}
		}
		oldCons := toSet(of.Consumes)
		curCons := toSet(cf.Consumes)
		for _, t := range of.Consumes {
			if !curCons[t] {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "consumes_removed", Symbol: name, Detail: "removed consumed affine proof tag " + t})
			}
		}
		for _, t := range cf.Consumes {
			if !oldCons[t] {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "consumes_added", Symbol: name, Detail: "added consumed affine proof tag " + t})
			}
		}
		oldProd := toSet(of.Produces)
		curProd := toSet(cf.Produces)
		for _, t := range cf.Produces {
			if !oldProd[t] {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "produces_added", Symbol: name, Detail: "now produces proof tag " + t})
			}
		}
		for _, t := range of.Produces {
			if !curProd[t] {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "produces_removed", Symbol: name, Detail: "no longer produces proof tag " + t})
			}
		}
	}
	for name := range oldFn {
		if _, exists := curFn[name]; !exists {
			out = append(out, DiffEntry{Risk: "MEDIUM", Kind: "func_removed", Symbol: name, Detail: "removed function/flow"})
		}
	}

	sort.SliceStable(out, func(i, j int) bool {
		ri, rj := riskRank(out[i].Risk), riskRank(out[j].Risk)
		if ri != rj {
			return ri < rj
		}
		if out[i].Symbol != out[j].Symbol {
			return out[i].Symbol < out[j].Symbol
		}
		if out[i].Kind != out[j].Kind {
			return out[i].Kind < out[j].Kind
		}
		return out[i].Detail < out[j].Detail
	})
	if out == nil {
		out = []DiffEntry{}
	}
	return out
}

func constraintBoundBig(e ConstraintEntry) (*big.Float, *big.Float) {
	if e.IsFloat || e.MinFlt != nil || e.MaxFlt != nil {
		return new(big.Float).SetPrec(128).SetFloat64(derefFloat(e.MinFlt)),
			new(big.Float).SetPrec(128).SetFloat64(derefFloat(e.MaxFlt))
	}
	return new(big.Float).SetPrec(128).SetInt64(derefInt(e.MinInt)),
		new(big.Float).SetPrec(128).SetInt64(derefInt(e.MaxInt))
}

func diffConstraints(typeName string, oldC, curC []ConstraintEntry) []DiffEntry {
	var out []DiffEntry
	oldMap := map[string]ConstraintEntry{}
	curMap := map[string]ConstraintEntry{}
	oldByKind := map[string][]ConstraintEntry{}
	curByKind := map[string][]ConstraintEntry{}
	for _, c := range oldC {
		oldMap[c.Text] = c
		oldByKind[c.Kind] = append(oldByKind[c.Kind], c)
	}
	for _, c := range curC {
		curMap[c.Text] = c
		curByKind[c.Kind] = append(curByKind[c.Kind], c)
	}

	handled := map[string]bool{}
	for _, kind := range []string{"range", "len"} {
		os := oldByKind[kind]
		cs := curByKind[kind]
		if len(os) == 1 && len(cs) == 1 && os[0].Text != cs[0].Text {
			handled[kind] = true
			o, c := os[0], cs[0]
			widened := false
			if o.IsFloat || c.IsFloat || o.MinFlt != nil || o.MaxFlt != nil || c.MinFlt != nil || c.MaxFlt != nil {
				oLo, oHi := constraintBoundBig(o)
				cLo, cHi := constraintBoundBig(c)
				widened = cLo.Cmp(oLo) < 0 || cHi.Cmp(oHi) > 0
			} else {
				widened = derefInt(c.MinInt) < derefInt(o.MinInt) || derefInt(c.MaxInt) > derefInt(o.MaxInt)
			}
			if widened {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "constraint_widened", Symbol: typeName, Detail: fmt.Sprintf("%s widened from %s to %s", kind, o.Text, c.Text)})
			} else {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "constraint_narrowed", Symbol: typeName, Detail: fmt.Sprintf("%s narrowed from %s to %s", kind, o.Text, c.Text)})
			}
		}
	}

	for _, kind := range []string{"min_len", "max_len"} {
		os := oldByKind[kind]
		cs := curByKind[kind]
		if len(os) == 1 && len(cs) == 1 && os[0].Text != cs[0].Text {
			handled[kind] = true
			o, c := os[0], cs[0]
			var widened bool
			if kind == "min_len" {
				widened = derefInt(c.MinInt) < derefInt(o.MinInt)
			} else {
				widened = derefInt(c.MaxInt) > derefInt(o.MaxInt)
			}
			if widened {
				out = append(out, DiffEntry{Risk: "HIGH", Kind: "constraint_widened", Symbol: typeName, Detail: fmt.Sprintf("%s widened from %s to %s", kind, o.Text, c.Text)})
			} else {
				out = append(out, DiffEntry{Risk: "LOW", Kind: "constraint_narrowed", Symbol: typeName, Detail: fmt.Sprintf("%s narrowed from %s to %s", kind, o.Text, c.Text)})
			}
		}
	}

	for text, c := range oldMap {
		if handled[c.Kind] {
			continue
		}
		if _, ok := curMap[text]; !ok {
			out = append(out, DiffEntry{Risk: "HIGH", Kind: "constraint_removed", Symbol: typeName, Detail: "removed constraint " + text})
		}
	}
	for text, c := range curMap {
		if handled[c.Kind] {
			continue
		}
		if _, ok := oldMap[text]; !ok {
			out = append(out, DiffEntry{Risk: "LOW", Kind: "constraint_added", Symbol: typeName, Detail: "added constraint " + text})
		}
	}
	return out
}

// HighCount returns the number of HIGH-risk entries in a manifest diff.
func HighCount(entries []DiffEntry) int {
	n := 0
	for _, e := range entries {
		if e.Risk == "HIGH" {
			n++
		}
	}
	return n
}

// HasExpansion returns true if any diff entry is HIGH risk.
func HasExpansion(entries []DiffEntry) bool {
	return HighCount(entries) > 0
}

// MonotonicLockResult summarizes a monotonic non-relaxation contract check against a baseline manifest.
type MonotonicLockResult struct {
	Allowed    bool        `json:"allowed"`
	Violations []DiffEntry `json:"violations"`
	Changes    []DiffEntry `json:"changes"`
}

// IsMonotonicViolation reports whether e represents a privilege expansion or contract
// relaxation that must be blocked by the monotonic non-relaxation lock (all HIGH entries
// plus privilege/attack-surface expanding MEDIUM entries).
func IsMonotonicViolation(e DiffEntry) bool {
	if e.Risk == "HIGH" {
		return true
	}
	if e.Risk == "MEDIUM" {
		switch e.Kind {
		case "read_added", "schema_added", "extern_pure_added", "fn_to_flow", "flow_added", "opaque_type_added", "schema_field_added":
			return true
		}
	}
	return false
}

// CheckMonotonicLock compares old (baseline) against cur and reports every relaxation
// or privilege expansion that violates monotonic non-relaxation.
func CheckMonotonicLock(old, cur *Manifest) MonotonicLockResult {
	changes := Diff(old, cur)
	violations := []DiffEntry{}
	for _, e := range changes {
		if IsMonotonicViolation(e) {
			violations = append(violations, e)
		}
	}
	return MonotonicLockResult{
		Allowed:    len(violations) == 0,
		Violations: violations,
		Changes:    changes,
	}
}

func stripOptionalType(t string) string {
	if strings.HasSuffix(t, "?") {
		return strings.TrimSuffix(t, "?")
	}
	if strings.HasPrefix(t, "Option<") && strings.HasSuffix(t, ">") {
		return t[len("Option<") : len(t)-1]
	}
	return t
}

func tagBaseName(s string) string {
	if idx := strings.IndexByte(s, '('); idx >= 0 {
		return s[:idx]
	}
	return s
}

func paramTypes(params []string) []string {
	out := make([]string, len(params))
	for i, p := range params {
		if idx := strings.Index(p, ":"); idx >= 0 {
			out[i] = strings.TrimSpace(p[idx+1:])
		} else {
			out[i] = strings.TrimSpace(p)
		}
	}
	return out
}

func stringSliceEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// CheckTrace compares a flow-scoped runtime trace event log against
// each flow's individually declared read/write capabilities.
func CheckTrace(cp *checker.CheckedProgram, lockPath string) (*TraceReport, error) {
	data, err := os.ReadFile(lockPath)
	if err != nil {
		return nil, err
	}
	root, err := rt.ParseStrictJSON(data)
	if err != nil {
		return nil, fmt.Errorf("invalid strict trace lock JSON %s: %w", lockPath, err)
	}
	events, err := decodeTrace(root)
	if err != nil {
		return nil, fmt.Errorf("invalid trace lock JSON %s: %w", lockPath, err)
	}

	rep := &TraceReport{
		EventCount:       len(events),
		UnknownFiles:     []string{},
		UnknownFlows:     []string{},
		UndeclaredReads:  []string{},
		UndeclaredWrites: []string{},
		UnusedReads:      []string{},
		UnusedWrites:     []string{},
	}
	unknownFiles := map[string]bool{}
	unknownFlows := map[string]bool{}
	undeclReads := map[string]bool{}
	undeclWrites := map[string]bool{}
	seenReads := map[string]map[string]bool{}
	seenWrites := map[string]map[string]bool{}

	for _, ev := range events {
		sc, okSc := cp.Schemas[ev.Schema]
		if !okSc {
			label := ev.Schema
			if ev.HasFile && ev.File != "" {
				label += " (" + normalizeSchemaPath(ev.File) + ")"
			}
			unknownFiles[label] = true
			continue
		}
		if ev.HasFile && (ev.File == "" || normalizeSchemaPath(ev.File) != normalizeSchemaPath(sc.File)) {
			unknownFiles[fmt.Sprintf("%s: expected %s, got %s", ev.Schema, normalizeSchemaPath(sc.File), normalizeSchemaPath(ev.File))] = true
			continue
		}
		fi, okFn := cp.Funcs[ev.Flow]
		if !okFn || !fi.Decl.IsFlow {
			unknownFlows[ev.Flow] = true
			continue
		}
		full := ev.Schema + "." + ev.Key
		entry := ev.Flow + ": " + full
		switch ev.Operation {
		case "read":
			if seenReads[ev.Flow] == nil {
				seenReads[ev.Flow] = map[string]bool{}
			}
			seenReads[ev.Flow][full] = true
			if !capCovered(fi.Reads, full) {
				undeclReads[entry] = true
			}
		case "write", "delete":
			if seenWrites[ev.Flow] == nil {
				seenWrites[ev.Flow] = map[string]bool{}
			}
			seenWrites[ev.Flow][full] = true
			if !capCovered(fi.Writes, full) {
				undeclWrites[entry] = true
			}
		}
	}

	for _, name := range sortedCopy(cp.FuncOrder) {
		fi := cp.Funcs[name]
		if !fi.Decl.IsFlow {
			continue
		}
		for _, dr := range sortedCopy(fi.Reads) {
			if !anyCoveredBy(seenReads[name], dr) {
				rep.UnusedReads = append(rep.UnusedReads, name+": "+dr)
			}
		}
		for _, dw := range sortedCopy(fi.Writes) {
			if !anyCoveredBy(seenWrites[name], dw) {
				rep.UnusedWrites = append(rep.UnusedWrites, name+": "+dw)
			}
		}
	}

	rep.UnknownFiles = mapKeysSorted(unknownFiles)
	rep.UnknownFlows = mapKeysSorted(unknownFlows)
	rep.UndeclaredReads = mapKeysSorted(undeclReads)
	rep.UndeclaredWrites = mapKeysSorted(undeclWrites)
	sort.Strings(rep.UnusedReads)
	sort.Strings(rep.UnusedWrites)
	rep.OK = len(rep.UnknownFiles) == 0 && len(rep.UnknownFlows) == 0 && len(rep.UndeclaredReads) == 0 && len(rep.UndeclaredWrites) == 0
	return rep, nil
}

func capCovered(declared []string, target string) bool {
	for _, d := range declared {
		if d == target || strings.HasPrefix(target, d+".") {
			return true
		}
	}
	return false
}

func anyCoveredBy(observed map[string]bool, decl string) bool {
	for obs := range observed {
		if obs == decl || strings.HasPrefix(obs, decl+".") {
			return true
		}
	}
	return false
}

func capSchema(c string) string {
	if idx := strings.IndexByte(c, '.'); idx >= 0 {
		return c[:idx]
	}
	return c
}

func riskRank(r string) int {
	switch r {
	case "HIGH":
		return 0
	case "MEDIUM":
		return 1
	default:
		return 2
	}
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

func sanitizeID(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	return b.String()
}

func escMermaid(s string) string {
	s = strings.ReplaceAll(s, `"`, `'`)
	return s
}

