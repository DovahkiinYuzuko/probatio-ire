package manifest

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"regexp"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
)

const jsonSchemaDraft202012 = "https://json-schema.org/draft/2020-12/schema"

// ToolsSchemaDocument exposes non-main flows as strict JSON Schema tool definitions
// annotated with Probatio Ire capability and proof-tag contracts.
type ToolsSchemaDocument struct {
	Version int               `json:"version"`
	Schema  string            `json:"schema"`
	Tools   []ToolSchemaEntry `json:"tools"`
}

// ToolSchemaEntry represents one callable flow as a tool definition.
type ToolSchemaEntry struct {
	Name        string             `json:"name"`
	Description string             `json:"description"`
	InputSchema map[string]any     `json:"inputSchema"`
	XProbatio   ToolProbatioPolicy `json:"x-probatio"`
}

// ToolProbatioPolicy captures effect capabilities and proof-tag contracts for a flow tool.
type ToolProbatioPolicy struct {
	Reads     []string          `json:"reads,omitempty"`
	Writes    []string          `json:"writes,omitempty"`
	Requires  []string          `json:"requires,omitempty"`
	Consumes  []string          `json:"consumes,omitempty"`
	Produces  []string          `json:"produces,omitempty"`
	TagProves    map[string]string  `json:"tag_proves,omitempty"`
	PinnedParams map[string]any     `json:"pinned_params,omitempty"`
	PinnedTuples []map[string]any   `json:"pinned_tuples,omitempty"`
	Return       string             `json:"return"`
}

// BuildToolsSchema derives strict JSON Schema (Draft 2020-12) tool descriptors for
// every non-main flow in cp.
func BuildToolsSchema(m *Manifest, cp *checker.CheckedProgram) ToolsSchemaDocument {
	doc := ToolsSchemaDocument{
		Version: 1,
		Schema:  jsonSchemaDraft202012,
		Tools:   []ToolSchemaEntry{},
	}
	for _, name := range sortedCopy(cp.FuncOrder) {
		fi := cp.Funcs[name]
		if fi == nil || !fi.Decl.IsFlow || name == "main" {
			continue
		}
		props := make(map[string]any, len(fi.Params))
		required := make([]string, 0, len(fi.Params))
		for i, pt := range fi.Params {
			pname := fmt.Sprintf("arg%d", i)
			if i < len(fi.Decl.Params) && fi.Decl.Params[i].Name != "" {
				pname = fi.Decl.Params[i].Name
			}
			if pt.Kind == types.KOption {
				props[pname] = typeToJSONSchema(pt, map[string]bool{})
			} else {
				props[pname] = typeToJSONSchema(pt, map[string]bool{})
				required = append(required, pname)
			}
		}
		inputSchema := map[string]any{
			"$schema":              jsonSchemaDraft202012,
			"type":                 "object",
			"properties":           props,
			"required":             required,
			"additionalProperties": false,
		}
		var tagProves map[string]string
		collectProves := func(refs []string) {
			for _, r := range refs {
				base := tagBaseName(r)
				if pred, ok := cp.TagProvesText[base]; ok {
					if tagProves == nil {
						tagProves = make(map[string]string)
					}
					tagProves[base] = pred
				} else if m != nil {
					if pred, ok := m.TagProves[base]; ok {
						if tagProves == nil {
							tagProves = make(map[string]string)
						}
						tagProves[base] = pred
					}
				}
			}
		}
		collectProves(fi.Requires)
		collectProves(fi.Consumes)
		collectProves(fi.Produces)

		pol := ToolProbatioPolicy{
			Reads:     dedupSorted(fi.Reads),
			Writes:    dedupSorted(fi.Writes),
			Requires:  dedupSorted(fi.Requires),
			Consumes:  dedupSorted(fi.Consumes),
			Produces:  dedupSorted(fi.Produces),
			TagProves: tagProves,
			Return:    fi.Return.String(),
		}
		doc.Tools = append(doc.Tools, ToolSchemaEntry{
			Name:        name,
			Description: summarizeFlowDescription(name, pol),
			InputSchema: inputSchema,
			XProbatio:   pol,
		})
	}
	return doc
}

// FormatToolsSchemaJSON renders BuildToolsSchema as formatted JSON.
func FormatToolsSchemaJSON(m *Manifest, cp *checker.CheckedProgram) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(BuildToolsSchema(m, cp)); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

func summarizeFlowDescription(name string, pol ToolProbatioPolicy) string {
	var parts []string
	if len(pol.Requires) > 0 {
		parts = append(parts, "requires "+strings.Join(pol.Requires, ", "))
	}
	if len(pol.Consumes) > 0 {
		parts = append(parts, "consumes "+strings.Join(pol.Consumes, ", "))
	}
	if len(pol.Produces) > 0 {
		parts = append(parts, "produces "+strings.Join(pol.Produces, ", "))
	}
	if len(pol.Reads) > 0 {
		parts = append(parts, "reads "+strings.Join(pol.Reads, ", "))
	}
	if len(pol.Writes) > 0 {
		parts = append(parts, "writes "+strings.Join(pol.Writes, ", "))
	}
	if len(parts) == 0 {
		return fmt.Sprintf("Probatio Ire flow %s returning %s.", name, pol.Return)
	}
	return fmt.Sprintf("Probatio Ire flow %s (%s) returning %s.", name, strings.Join(parts, "; "), pol.Return)
}

func typeToJSONSchema(t *types.Type, seen map[string]bool) map[string]any {
	if t == nil {
		return map[string]any{}
	}
	switch t.Kind {
	case types.KString:
		return map[string]any{"type": "string"}
	case types.KInt:
		return map[string]any{"type": "integer", "minimum": int64(math.MinInt64), "maximum": int64(math.MaxInt64)}
	case types.KUint64:
		return map[string]any{"type": "integer", "minimum": 0}
	case types.KFloat:
		return map[string]any{"type": "number"}
	case types.KBool:
		return map[string]any{"type": "boolean"}
	case types.KBytes:
		return map[string]any{"type": "string", "contentEncoding": "base64"}
	case types.KUnit:
		return map[string]any{"type": "null"}
	case types.KJsonVal:
		return map[string]any{}
	case types.KJsonView:
		return map[string]any{"type": "object"}
	case types.KOpaque:
		return map[string]any{
			"type":        "string",
			"description": fmt.Sprintf("opaque Go type %s.%s", t.GoPkg, t.GoType),
		}
	case types.KOption:
		return map[string]any{
			"anyOf": []any{
				typeToJSONSchema(t.Elem, seen),
				map[string]any{"type": "null"},
			},
		}
	case types.KList:
		return map[string]any{
			"type":  "array",
			"items": typeToJSONSchema(t.Elem, seen),
		}
	case types.KMap:
		return map[string]any{
			"type":                 "object",
			"additionalProperties": typeToJSONSchema(t.Elem, seen),
		}
	case types.KStruct:
		if seen[t.Name] {
			return map[string]any{"type": "object", "title": t.Name}
		}
		seen[t.Name] = true
		defer delete(seen, t.Name)
		props := make(map[string]any, len(t.Fields))
		req := make([]string, 0, len(t.Fields))
		for _, f := range t.Fields {
			props[f.Name] = typeToJSONSchema(f.Type, seen)
			if f.Type == nil || f.Type.Kind != types.KOption {
				req = append(req, f.Name)
			}
		}
		return map[string]any{
			"type":                 "object",
			"title":                t.Name,
			"properties":           props,
			"required":             req,
			"additionalProperties": false,
		}
	case types.KNamed:
		return namedTypeToJSONSchema(t)
	default:
		return map[string]any{"description": t.String()}
	}
}

func namedTypeToJSONSchema(t *types.Type) map[string]any {
	out := map[string]any{}
	if t.Name != "" && !strings.HasPrefix(t.Name, "__anon_") {
		out["title"] = t.Name
	}
	switch t.Base {
	case types.KString:
		out["type"] = "string"
	case types.KInt:
		out["type"] = "integer"
	case types.KFloat:
		out["type"] = "number"
	case types.KBool:
		out["type"] = "boolean"
	}
	if t.IsUnion {
		vals := make([]any, 0, len(t.Literals))
		for _, l := range t.Literals {
			switch l.Kind {
			case ast.LitString:
				vals = append(vals, l.Str)
			case ast.LitInt:
				vals = append(vals, l.Int)
			case ast.LitFloat:
				vals = append(vals, l.Float)
			case ast.LitBool:
				vals = append(vals, l.Bool)
			}
		}
		out["enum"] = vals
		return out
	}

	var (
		hasMinLen, hasMaxLen   bool
		minLen, maxLen         int64
		hasMinInt, hasMaxInt   bool
		minInt, maxInt         int64
		hasMinFlt, hasMaxFlt   bool
		minFlt, maxFlt         float64
		patterns               []string
	)
	for _, c := range t.Constraints {
		switch c.Kind {
		case "nonempty":
			if !hasMinLen || minLen < 1 {
				minLen = 1
				hasMinLen = true
			}
		case "len":
			if !hasMinLen || c.MinInt > minLen {
				minLen = c.MinInt
				hasMinLen = true
			}
			if !hasMaxLen || c.MaxInt < maxLen {
				maxLen = c.MaxInt
				hasMaxLen = true
			}
		case "range":
			if c.IsFloat || t.Base == types.KFloat {
				lo, hi := c.MinFlt, c.MaxFlt
				if !c.IsFloat {
					lo, hi = float64(c.MinInt), float64(c.MaxInt)
				}
				if !hasMinFlt || lo > minFlt {
					minFlt = lo
					hasMinFlt = true
				}
				if !hasMaxFlt || hi < maxFlt {
					maxFlt = hi
					hasMaxFlt = true
				}
			} else {
				if !hasMinInt || c.MinInt > minInt {
					minInt = c.MinInt
					hasMinInt = true
				}
				if !hasMaxInt || c.MaxInt < maxInt {
					maxInt = c.MaxInt
					hasMaxInt = true
				}
			}
		case "pattern":
			patterns = append(patterns, c.Arg)
		case "prefix":
			patterns = append(patterns, "^"+regexp.QuoteMeta(c.Arg))
		case "suffix":
			patterns = append(patterns, regexp.QuoteMeta(c.Arg)+"$")
		case "contains":
			patterns = append(patterns, regexp.QuoteMeta(c.Arg))
		}
	}
	if hasMinLen {
		out["minLength"] = minLen
	}
	if hasMaxLen {
		out["maxLength"] = maxLen
	}
	if hasMinInt {
		out["minimum"] = minInt
	} else if t.Base == types.KInt {
		out["minimum"] = int64(math.MinInt64)
	}
	if hasMaxInt {
		out["maximum"] = maxInt
	} else if t.Base == types.KInt {
		out["maximum"] = int64(math.MaxInt64)
	}
	if hasMinFlt {
		out["minimum"] = minFlt
	}
	if hasMaxFlt {
		out["maximum"] = maxFlt
	}
	if len(patterns) == 1 {
		out["pattern"] = patterns[0]
	} else if len(patterns) > 1 {
		allOf := make([]any, 0, len(patterns))
		for _, p := range patterns {
			allOf = append(allOf, map[string]any{"pattern": p})
		}
		out["allOf"] = allOf
	}
	return out
}
