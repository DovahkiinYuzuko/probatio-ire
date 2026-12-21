package manifest

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"path"
	"sort"
	"strconv"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

// PolicyVersionCurrent is the mandatory policy schema version emitted by BuildPolicy
// and required by probatio-apply.
const PolicyVersionCurrent = 2

// Policy is a strict JSON allowlist summarizing the external files, pinned
// schema field rules, per-flow and schema-wide write key prefixes, required
// proof tags, 2-state business invariants, optional binary digest, manifest
// digest, determinism flag, and Go extern import paths authorized by a program.
type Policy struct {
	PolicyVersion         int                      `json:"policy_version"`
	ManifestSHA256        string                   `json:"manifest_sha256,omitempty"`
	BinarySHA256          string                   `json:"binary_sha256,omitempty"`
	Deterministic         bool                     `json:"deterministic"`
	AllowedFiles          []string                 `json:"allowed_files"`
	AllowedExternPackages []string                 `json:"allowed_extern_packages"`
	AllowedWrites         map[string][]string      `json:"allowed_writes"`
	FlowWrites            map[string][]string      `json:"flow_writes"`
	RequiredTags          []string                 `json:"required_tags,omitempty"`
	FlowRequiredTags      map[string][]string      `json:"flow_required_tags,omitempty"`
	FlowConsumedTags      map[string][]string      `json:"flow_consumed_tags,omitempty"`
	Invariants            []rt.InvariantRule       `json:"invariants,omitempty"`
	Schemas               map[string]rt.SchemaRule `json:"schemas"`
}

// DigestJSON returns the lowercase hex SHA-256 of FormatJSON(m).
func DigestJSON(m *Manifest) (string, error) {
	b, err := FormatJSON(m)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:]), nil
}

// BuildSchemaRule constructs the runtime SchemaRule matching codegen validation.
func BuildSchemaRule(sc *checker.SchemaInfo) rt.SchemaRule {
	fields := make([]rt.SchemaFieldRule, 0, len(sc.Fields))
	for _, f := range sc.Fields {
		inner := f.Type
		if inner.Kind == types.KOption {
			inner = inner.Elem
		}
		baseKind := inner.Kind
		if inner.Kind == types.KNamed {
			baseKind = inner.Base
		}
		fr := rt.SchemaFieldRule{
			Path:     f.Path,
			Base:     types.PrimitiveName(baseKind),
			Optional: f.Optional,
		}
		if inner.Kind == types.KNamed {
			if inner.IsUnion {
				fr.IsUnion = true
				for _, l := range inner.Literals {
					switch l.Kind {
					case ast.LitString:
						fr.StringLiterals = append(fr.StringLiterals, l.Str)
					case ast.LitInt:
						fr.IntLiterals = append(fr.IntLiterals, l.Int)
					case ast.LitFloat:
						fr.FloatLiterals = append(fr.FloatLiterals, l.Float)
					case ast.LitBool:
						fr.BoolLiterals = append(fr.BoolLiterals, l.Bool)
					}
				}
			}
			for _, c := range inner.Constraints {
				cr := rt.ConstraintRule{
					Kind:    c.Kind,
					IsFloat: c.IsFloat,
					Arg:     c.Arg,
				}
				switch c.Kind {
				case "range", "len":
					if c.IsFloat {
						vMin, vMax := c.MinFlt, c.MaxFlt
						cr.MinFlt = &vMin
						cr.MaxFlt = &vMax
					} else {
						vMin, vMax := c.MinInt, c.MaxInt
						cr.MinInt = &vMin
						cr.MaxInt = &vMax
					}
				case "min_len":
					vMin := c.MinInt
					cr.MinInt = &vMin
				case "max_len":
					vMax := c.MaxInt
					cr.MaxInt = &vMax
				}
				fr.Constraints = append(fr.Constraints, cr)
			}
		}
		fields = append(fields, fr)
	}
	sort.Slice(fields, func(i, j int) bool { return fields[i].Path < fields[j].Path })
	return rt.SchemaRule{
		File:   normalizeSchemaPath(sc.File),
		Fields: fields,
	}
}

func normalizeSchemaPath(p string) string {
	return path.Clean(strings.ReplaceAll(p, "\\", "/"))
}

// BuildPolicy extracts a deterministic Policy allowlist from Manifest m.
func BuildPolicy(m *Manifest) *Policy {
	fileSet := map[string]bool{}
	for _, sc := range m.Schemas {
		fileSet[normalizeSchemaPath(sc.File)] = true
	}
	pkgSet := map[string]bool{}
	deterministic := true
	for _, ex := range m.Externs {
		pkgSet[ex.GoPkg] = true
		if !ex.Pure {
			deterministic = false
		}
	}
	writeSets := map[string]map[string]bool{}
	flowWrites := map[string][]string{}
	flowReqTags := map[string][]string{}
	flowConsTags := map[string][]string{}
	for _, f := range m.Funcs {
		if f.Kind != "flow" {
			continue
		}
		fw := make([]string, 0, len(f.Writes))
		fw = append(fw, f.Writes...)
		sort.Strings(fw)
		flowWrites[f.Name] = fw
		if len(f.Requires) > 0 {
			reqBases := map[string]bool{}
			for _, r := range f.Requires {
				if b := tagBaseName(r); b != "" {
					reqBases[b] = true
				}
			}
			if len(reqBases) > 0 {
				flowReqTags[f.Name] = mapKeysSorted(reqBases)
			}
		}
		if len(f.Consumes) > 0 {
			consBases := map[string]bool{}
			for _, c := range f.Consumes {
				if b := tagBaseName(c); b != "" {
					consBases[b] = true
				}
			}
			if len(consBases) > 0 {
				flowConsTags[f.Name] = mapKeysSorted(consBases)
			}
		}
		for _, w := range f.Writes {
			sc := w
			key := ""
			if idx := strings.IndexByte(w, '.'); idx >= 0 {
				sc = w[:idx]
				key = w[idx+1:]
			}
			if writeSets[sc] == nil {
				writeSets[sc] = map[string]bool{}
			}
			writeSets[sc][key] = true
		}
	}
	allowedWrites := make(map[string][]string, len(writeSets))
	for sc, ks := range writeSets {
		list := mapKeysSorted(ks)
		sort.Strings(list)
		allowedWrites[sc] = list
	}
	typeByName := make(map[string]TypeEntry, len(m.Types))
	for _, te := range m.Types {
		typeByName[te.Name] = te
	}
	schemas := make(map[string]rt.SchemaRule, len(m.Schemas))
	for _, sc := range m.Schemas {
		fields := make([]rt.SchemaFieldRule, 0, len(sc.Fields))
		for _, f := range sc.Fields {
			tname := f.Type
			if strings.HasPrefix(tname, "Option<") && strings.HasSuffix(tname, ">") {
				tname = tname[len("Option<") : len(tname)-1]
			}
			fr := rt.SchemaFieldRule{
				Path:     f.Name,
				Base:     tname,
				Optional: f.Optional,
			}
			if te, ok := typeByName[tname]; ok {
				fr.Base = te.Base
				fr.IsUnion = te.IsUnion
				if te.IsUnion {
					for _, raw := range te.Literals {
						switch te.Base {
						case "string":
							if s, err := strconv.Unquote(raw); err == nil {
								fr.StringLiterals = append(fr.StringLiterals, s)
							}
						case "int":
							if v, err := strconv.ParseInt(raw, 10, 64); err == nil {
								fr.IntLiterals = append(fr.IntLiterals, v)
							}
						case "float64":
							if v, err := strconv.ParseFloat(raw, 64); err == nil {
								fr.FloatLiterals = append(fr.FloatLiterals, v)
							}
						case "bool":
							if v, err := strconv.ParseBool(raw); err == nil {
								fr.BoolLiterals = append(fr.BoolLiterals, v)
							}
						}
					}
				}
				for _, c := range te.Constraints {
					fr.Constraints = append(fr.Constraints, rt.ConstraintRule{
						Kind:    c.Kind,
						MinInt:  c.MinInt,
						MaxInt:  c.MaxInt,
						MinFlt:  c.MinFlt,
						MaxFlt:  c.MaxFlt,
						IsFloat: c.IsFloat,
						Arg:     c.Arg,
					})
				}
			}
			fields = append(fields, fr)
		}
		sort.Slice(fields, func(i, j int) bool { return fields[i].Path < fields[j].Path })
		schemas[sc.Name] = rt.SchemaRule{
			File:   normalizeSchemaPath(sc.File),
			Fields: fields,
		}
	}
	var invariants []rt.InvariantRule
	for _, inv := range m.Invariants {
		invariants = append(invariants, rt.InvariantRule{
			Name:    inv.Name,
			Expr:    inv.Expr,
			Schemas: sortedCopy(inv.Schemas),
		})
	}
	digest, _ := DigestJSON(m)
	p := &Policy{
		PolicyVersion:         PolicyVersionCurrent,
		ManifestSHA256:        digest,
		Deterministic:         deterministic,
		AllowedFiles:          mapKeysSorted(fileSet),
		AllowedExternPackages: mapKeysSorted(pkgSet),
		AllowedWrites:         allowedWrites,
		FlowWrites:            flowWrites,
		Invariants:            invariants,
		Schemas:               schemas,
	}
	if len(flowReqTags) > 0 {
		p.FlowRequiredTags = flowReqTags
	}
	if len(flowConsTags) > 0 {
		p.FlowConsumedTags = flowConsTags
	}
	return p
}

// BuildPolicyWithProgram extracts a deterministic Policy allowlist whose pinned
// schema rules are taken straight from the checked AST (including anonymous types).
func BuildPolicyWithProgram(m *Manifest, cp *checker.CheckedProgram) *Policy {
	p := BuildPolicy(m)
	if cp != nil {
		schemas := make(map[string]rt.SchemaRule, len(cp.Schemas))
		for _, name := range sortedCopy(cp.SchemaOrder) {
			sc := cp.Schemas[name]
			schemas[sc.Name] = BuildSchemaRule(sc)
		}
		p.Schemas = schemas
	}
	return p
}

// FormatPolicyJSON renders p as indented UTF-8 JSON without HTML escaping.
func FormatPolicyJSON(p *Policy) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(p); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}
