package manifest

import (
	"fmt"
	"math"
	"strconv"

	"probatio-ire/runtime/rt"
)

func decodeManifestNode(root *rt.JsonNode) (*Manifest, error) {
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("root must be a JSON object")
	}
	hasVersion := false
	m := &Manifest{
		Types:   []TypeEntry{},
		Structs: []StructEntry{},
		Schemas: []SchemaEntry{},
		Tags:    []string{},
		Externs: []ExternEntry{},
		Funcs:   []FuncEntry{},
	}
	for _, f := range root.Fields {
		var err error
		switch f.Key {
		case "version":
			v, e := expectInt(f.Node, "version")
			if e != nil {
				return nil, e
			}
			m.Version = int(v)
			hasVersion = true
		case "types":
			m.Types, err = decodeSlice(f.Node, "types", decodeTypeEntry)
		case "opaque_types":
			m.OpaqueTypes, err = decodeSlice(f.Node, "opaque_types", decodeOpaqueTypeEntry)
		case "structs":
			m.Structs, err = decodeSlice(f.Node, "structs", decodeStructEntry)
		case "schemas":
			m.Schemas, err = decodeSlice(f.Node, "schemas", decodeSchemaEntry)
		case "tags":
			m.Tags, err = decodeStringSlice(f.Node, "tags")
		case "tag_proves":
			m.TagProves, err = decodeStringMap(f.Node, "tag_proves")
		case "invariants":
			m.Invariants, err = decodeSlice(f.Node, "invariants", decodeInvariantEntry)
		case "externs":
			m.Externs, err = decodeSlice(f.Node, "externs", decodeExternEntry)
		case "funcs":
			m.Funcs, err = decodeSlice(f.Node, "funcs", decodeFuncEntry)
		default:
			return nil, fmt.Errorf("unknown top-level manifest field %q", f.Key)
		}
		if err != nil {
			return nil, err
		}
	}
	if !hasVersion || m.Version != 1 {
		return nil, fmt.Errorf("manifest version must be 1")
	}
	return m, nil
}

func decodeTypeEntry(n *rt.JsonNode, ctx string) (TypeEntry, error) {
	var te TypeEntry
	if n.Kind != rt.JSONObject {
		return te, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			te.Name, err = expectString(f.Node, fc)
		case "base":
			te.Base, err = expectString(f.Node, fc)
		case "is_union":
			te.IsUnion, err = expectBool(f.Node, fc)
		case "literals":
			te.Literals, err = decodeStringSlice(f.Node, fc)
		case "constraints":
			te.Constraints, err = decodeSlice(f.Node, fc, decodeConstraintEntry)
		case "rule":
			te.Rule, err = expectString(f.Node, fc)
		case "accepts":
			var v int64
			v, err = expectInt(f.Node, fc)
			te.Accepts = int(v)
		case "rejects":
			var v int64
			v, err = expectInt(f.Node, fc)
			te.Rejects = int(v)
		default:
			return te, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return te, err
		}
	}
	return te, nil
}

func decodeConstraintEntry(n *rt.JsonNode, ctx string) (ConstraintEntry, error) {
	var ce ConstraintEntry
	if n.Kind != rt.JSONObject {
		return ce, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "kind":
			ce.Kind, err = expectString(f.Node, fc)
		case "min_int":
			if f.Node.Kind != rt.JSONNull {
				v, e := expectInt(f.Node, fc)
				err = e
				ce.MinInt = &v
			}
		case "max_int":
			if f.Node.Kind != rt.JSONNull {
				v, e := expectInt(f.Node, fc)
				err = e
				ce.MaxInt = &v
			}
		case "min_flt":
			if f.Node.Kind != rt.JSONNull {
				v, e := expectFloat(f.Node, fc)
				err = e
				ce.MinFlt = &v
			}
		case "max_flt":
			if f.Node.Kind != rt.JSONNull {
				v, e := expectFloat(f.Node, fc)
				err = e
				ce.MaxFlt = &v
			}
		case "is_float":
			ce.IsFloat, err = expectBool(f.Node, fc)
		case "arg":
			ce.Arg, err = expectString(f.Node, fc)
		case "text":
			ce.Text, err = expectString(f.Node, fc)
		default:
			return ce, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return ce, err
		}
	}
	return ce, nil
}

func decodeFieldEntry(n *rt.JsonNode, ctx string) (FieldEntry, error) {
	var fe FieldEntry
	if n.Kind != rt.JSONObject {
		return fe, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			fe.Name, err = expectString(f.Node, fc)
		case "type":
			fe.Type, err = expectString(f.Node, fc)
		case "optional":
			fe.Optional, err = expectBool(f.Node, fc)
		default:
			return fe, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return fe, err
		}
	}
	return fe, nil
}

func decodeStructEntry(n *rt.JsonNode, ctx string) (StructEntry, error) {
	var se StructEntry
	if n.Kind != rt.JSONObject {
		return se, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			se.Name, err = expectString(f.Node, fc)
		case "fields":
			se.Fields, err = decodeSlice(f.Node, fc, decodeFieldEntry)
		default:
			return se, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return se, err
		}
	}
	return se, nil
}

func decodeSchemaEntry(n *rt.JsonNode, ctx string) (SchemaEntry, error) {
	var se SchemaEntry
	if n.Kind != rt.JSONObject {
		return se, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			se.Name, err = expectString(f.Node, fc)
		case "file":
			se.File, err = expectString(f.Node, fc)
		case "fields":
			se.Fields, err = decodeSlice(f.Node, fc, decodeFieldEntry)
		default:
			return se, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return se, err
		}
	}
	return se, nil
}

func decodeOpaqueTypeEntry(n *rt.JsonNode, ctx string) (OpaqueTypeEntry, error) {
	var oe OpaqueTypeEntry
	if n.Kind != rt.JSONObject {
		return oe, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			oe.Name, err = expectString(f.Node, fc)
		case "go_pkg":
			oe.GoPkg, err = expectString(f.Node, fc)
		case "go_type":
			oe.GoType, err = expectString(f.Node, fc)
		case "is_pointer":
			oe.IsPointer, err = expectBool(f.Node, fc)
		default:
			return oe, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return oe, err
		}
	}
	return oe, nil
}

func decodeInvariantEntry(n *rt.JsonNode, ctx string) (InvariantEntry, error) {
	var ie InvariantEntry
	if n.Kind != rt.JSONObject {
		return ie, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			ie.Name, err = expectString(f.Node, fc)
		case "expr":
			ie.Expr, err = expectString(f.Node, fc)
		case "schemas":
			ie.Schemas, err = decodeStringSlice(f.Node, fc)
		default:
			return ie, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return ie, err
		}
	}
	return ie, nil
}

func decodeExternEntry(n *rt.JsonNode, ctx string) (ExternEntry, error) {
	var ee ExternEntry
	if n.Kind != rt.JSONObject {
		return ee, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			ee.Name, err = expectString(f.Node, fc)
		case "pure":
			ee.Pure, err = expectBool(f.Node, fc)
		case "go_pkg":
			ee.GoPkg, err = expectString(f.Node, fc)
		case "go_symbol":
			ee.GoSymbol, err = expectString(f.Node, fc)
		case "params":
			ee.Params, err = decodeStringSlice(f.Node, fc)
		case "param_go_types":
			ee.ParamGoTypes, err = decodeStringSlice(f.Node, fc)
		case "return":
			ee.Return, err = expectString(f.Node, fc)
		case "return_go_type":
			ee.ReturnGoType, err = expectString(f.Node, fc)
		case "lift":
			ee.Lift, err = expectString(f.Node, fc)
		default:
			return ee, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return ee, err
		}
	}
	return ee, nil
}

func decodeFuncEntry(n *rt.JsonNode, ctx string) (FuncEntry, error) {
	var fe FuncEntry
	if n.Kind != rt.JSONObject {
		return fe, fmt.Errorf("%s must be an object", ctx)
	}
	for _, f := range n.Fields {
		var err error
		fc := ctx + "." + f.Key
		switch f.Key {
		case "name":
			fe.Name, err = expectString(f.Node, fc)
		case "kind":
			fe.Kind, err = expectString(f.Node, fc)
		case "params":
			fe.Params, err = decodeStringSlice(f.Node, fc)
		case "return":
			fe.Return, err = expectString(f.Node, fc)
		case "reads":
			fe.Reads, err = decodeStringSlice(f.Node, fc)
		case "writes":
			fe.Writes, err = decodeStringSlice(f.Node, fc)
		case "requires":
			fe.Requires, err = decodeStringSlice(f.Node, fc)
		case "consumes":
			fe.Consumes, err = decodeStringSlice(f.Node, fc)
		case "produces":
			fe.Produces, err = decodeStringSlice(f.Node, fc)
		case "calls":
			fe.Calls, err = decodeStringSlice(f.Node, fc)
		default:
			return fe, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return fe, err
		}
	}
	return fe, nil
}

func decodeSlice[T any](n *rt.JsonNode, ctx string, fn func(*rt.JsonNode, string) (T, error)) ([]T, error) {
	if n.Kind == rt.JSONNull {
		return []T{}, nil
	}
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]T, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := fn(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

func decodeStringSlice(n *rt.JsonNode, ctx string) ([]string, error) {
	return decodeSlice(n, ctx, expectString)
}

func expectString(n *rt.JsonNode, ctx string) (string, error) {
	if n.Kind != rt.JSONString {
		return "", fmt.Errorf("%s must be a string", ctx)
	}
	return n.Str, nil
}

func expectBool(n *rt.JsonNode, ctx string) (bool, error) {
	if n.Kind != rt.JSONBool {
		return false, fmt.Errorf("%s must be a bool", ctx)
	}
	return n.Bool, nil
}

func expectInt(n *rt.JsonNode, ctx string) (int64, error) {
	if n.Kind != rt.JSONNumber {
		return 0, fmt.Errorf("%s must be an integer", ctx)
	}
	v, err := strconv.ParseInt(string(n.Raw), 10, 64)
	if err != nil {
		return 0, fmt.Errorf("%s must be a valid int64: %w", ctx, err)
	}
	return v, nil
}

func expectFloat(n *rt.JsonNode, ctx string) (float64, error) {
	if n.Kind != rt.JSONNumber {
		return 0, fmt.Errorf("%s must be a number", ctx)
	}
	v, err := strconv.ParseFloat(string(n.Raw), 64)
	if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, fmt.Errorf("%s must be a finite float64", ctx)
	}
	return v, nil
}

type traceEvent struct {
	Sequence  int64
	Flow      string
	Operation string
	Schema    string
	File      string
	HasFile   bool
	Key       string
	Origin    string
	Result    string
}

func decodeTrace(root *rt.JsonNode) ([]traceEvent, error) {
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("root must be an object")
	}
	hasEvents := false
	var events []traceEvent
	for _, f := range root.Fields {
		switch f.Key {
		case "events":
			ev, err := decodeSlice(f.Node, "events", decodeTraceEvent)
			if err != nil {
				return nil, err
			}
			if f.Node.Kind != rt.JSONArray {
				return nil, fmt.Errorf("events must be an array")
			}
			events = ev
			hasEvents = true
		default:
			return nil, fmt.Errorf("unknown top-level trace field %q", f.Key)
		}
	}
	if !hasEvents {
		return nil, fmt.Errorf("missing required field \"events\"")
	}
	var prevSeq int64
	for i, ev := range events {
		if ev.Sequence <= prevSeq {
			return nil, fmt.Errorf("events[%d].sequence must be strictly increasing positive integer (got %d after %d)", i, ev.Sequence, prevSeq)
		}
		prevSeq = ev.Sequence
	}
	return events, nil
}

func decodeTraceEvent(n *rt.JsonNode, ctx string) (traceEvent, error) {
	var ev traceEvent
	if n.Kind != rt.JSONObject {
		return ev, fmt.Errorf("%s must be an object", ctx)
	}
	var hasSeq, hasFlow, hasOp, hasSchema, hasKey, hasOrigin, hasResult bool
	for _, f := range n.Fields {
		fc := ctx + "." + f.Key
		var err error
		switch f.Key {
		case "sequence":
			ev.Sequence, err = expectInt(f.Node, fc)
			hasSeq = true
		case "flow":
			ev.Flow, err = expectString(f.Node, fc)
			hasFlow = true
		case "operation":
			ev.Operation, err = expectString(f.Node, fc)
			hasOp = true
		case "schema":
			ev.Schema, err = expectString(f.Node, fc)
			hasSchema = true
		case "file":
			ev.File, err = expectString(f.Node, fc)
			ev.HasFile = true
		case "key":
			ev.Key, err = expectString(f.Node, fc)
			hasKey = true
		case "origin":
			ev.Origin, err = expectString(f.Node, fc)
			hasOrigin = true
		case "result":
			ev.Result, err = expectString(f.Node, fc)
			hasResult = true
		default:
			return ev, fmt.Errorf("unknown field %q", fc)
		}
		if err != nil {
			return ev, err
		}
	}
	if !hasSeq || !hasFlow || !hasOp || !hasSchema || !hasKey || !hasOrigin || !hasResult {
		return ev, fmt.Errorf("%s missing required field (need sequence, flow, operation, schema, key, origin, result)", ctx)
	}
	if ev.Flow == "" {
		return ev, fmt.Errorf("%s.flow must be non-empty", ctx)
	}
	if ev.Schema == "" {
		return ev, fmt.Errorf("%s.schema must be non-empty", ctx)
	}
	switch ev.Operation {
	case "read", "write", "delete":
	default:
		return ev, fmt.Errorf("%s.operation %q must be read, write, or delete", ctx, ev.Operation)
	}
	switch ev.Result {
	case "success", "missing", "error":
	default:
		return ev, fmt.Errorf("%s.result %q must be success, missing, or error", ctx, ev.Result)
	}
	if _, err := rt.ValidateDotPath(ev.Key); err != nil {
		return ev, fmt.Errorf("%s.key %q is invalid: %w", ctx, ev.Key, err)
	}
	return ev, nil
}

func decodeStringMap(n *rt.JsonNode, ctx string) (map[string]string, error) {
	if n == nil || n.Kind == rt.JSONNull {
		return nil, nil
	}
	if n.Kind != rt.JSONObject {
		return nil, fmt.Errorf("%s: expected JSON object", ctx)
	}
	out := make(map[string]string, len(n.Fields))
	for _, f := range n.Fields {
		if f.Node.Kind != rt.JSONString {
			return nil, fmt.Errorf("%s.%s: expected string", ctx, f.Key)
		}
		out[f.Key] = f.Node.Str
	}
	return out, nil
}
