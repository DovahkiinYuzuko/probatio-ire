package main

import (
	"fmt"
	"math"
	"os"
	"strconv"
	"strings"

	"probatio-ire/runtime/rt"
)

type manifestDoc struct {
	Version     int
	Types       []manifestType
	OpaqueTypes []manifestOpaqueType
	Structs     []manifestStruct
	Schemas     []manifestSchema
	Tags        []string
	TagProves   map[string]string
	Invariants  []manifestInvariant
	Externs     []manifestExtern
	Funcs       []manifestFunc
}

type manifestInvariant struct {
	Name    string
	Expr    string
	Schemas []string
}

type manifestConstraint struct {
	Kind    string
	MinInt  *int64
	MaxInt  *int64
	MinFlt  *float64
	MaxFlt  *float64
	IsFloat bool
	Arg     string
	Text    string
}

type manifestType struct {
	Name           string
	Base           string
	IsUnion        bool
	Rule           string
	MinInt         *int64
	MaxInt         *int64
	IntLiterals    []int64
	StringLiterals []string
	FloatLiterals  []float64
	BoolLiterals   []bool
	Constraints    []manifestConstraint
}

type manifestField struct {
	Name     string
	Type     string
	Optional bool
}

type manifestStruct struct {
	Name   string
	Fields []manifestField
}

type manifestSchema struct {
	Name   string
	File   string
	Fields []manifestField
}

type manifestOpaqueType struct {
	Name      string
	GoPkg     string
	GoType    string
	IsPointer bool
}

type manifestExtern struct {
	Name         string
	Pure         bool
	GoPkg        string
	GoSymbol     string
	Params       []string
	ParamGoTypes []string
	Return       string
	ReturnGoType string
	Lift         string
}

type manifestFunc struct {
	Name     string
	Kind     string
	Params   []string
	Return   string
	Reads    []string
	Writes   []string
	Requires []string
	Consumes []string
	Produces []string
	Calls    []string
}

func loadManifestStrict(path string) (*manifestDoc, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read manifest: %w", err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("strict JSON parse failed: %w", err)
	}
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("manifest root must be a JSON object")
	}
	allowedRoot := map[string]bool{
		"version":      true,
		"types":        true,
		"opaque_types": true,
		"structs":      true,
		"schemas":      true,
		"tags":         true,
		"tag_proves":   true,
		"invariants":   true,
		"externs":      true,
		"funcs":        true,
	}
	if err := checkAllowedKeys(root, allowedRoot, "manifest"); err != nil {
		return nil, err
	}
	ver, err := reqInt(root, "version", "manifest")
	if err != nil {
		return nil, err
	}
	if ver != 1 {
		return nil, fmt.Errorf("unsupported manifest version %d (expected 1)", ver)
	}

	doc := &manifestDoc{Version: int(ver)}
	if arr, err := reqArray(root, "types", "manifest"); err != nil {
		return nil, err
	} else {
		for i, elem := range arr {
			t, err := decodeType(elem, fmt.Sprintf("manifest.types[%d]", i))
			if err != nil {
				return nil, err
			}
			doc.Types = append(doc.Types, t)
		}
	}
	if opNode, hasOp := objField(root, "opaque_types"); hasOp {
		if opNode.Kind != rt.JSONArray {
			return nil, fmt.Errorf("manifest.opaque_types: expected array")
		}
		for i, elem := range opNode.Elems {
			ot, err := decodeOpaqueType(elem, fmt.Sprintf("manifest.opaque_types[%d]", i))
			if err != nil {
				return nil, err
			}
			doc.OpaqueTypes = append(doc.OpaqueTypes, ot)
		}
	}
	if arr, err := reqArray(root, "structs", "manifest"); err != nil {
		return nil, err
	} else {
		for i, elem := range arr {
			s, err := decodeStruct(elem, fmt.Sprintf("manifest.structs[%d]", i))
			if err != nil {
				return nil, err
			}
			doc.Structs = append(doc.Structs, s)
		}
	}
	if arr, err := reqArray(root, "schemas", "manifest"); err != nil {
		return nil, err
	} else {
		for i, elem := range arr {
			sc, err := decodeSchema(elem, fmt.Sprintf("manifest.schemas[%d]", i))
			if err != nil {
				return nil, err
			}
			doc.Schemas = append(doc.Schemas, sc)
		}
	}
	if tags, err := reqStringArray(root, "tags", "manifest"); err != nil {
		return nil, err
	} else {
		doc.Tags = tags
	}
	if tpNode, hasTP := objField(root, "tag_proves"); hasTP {
		if tpNode.Kind != rt.JSONObject {
			return nil, fmt.Errorf("manifest.tag_proves: expected object")
		}
		tp := make(map[string]string, len(tpNode.Fields))
		for _, f := range tpNode.Fields {
			if f.Node.Kind != rt.JSONString {
				return nil, fmt.Errorf("manifest.tag_proves[%q]: expected string", f.Key)
			}
			tp[f.Key] = f.Node.Str
		}
		doc.TagProves = tp
	}
	if invNode, hasInv := objField(root, "invariants"); hasInv {
		if invNode.Kind != rt.JSONArray {
			return nil, fmt.Errorf("manifest.invariants: expected array")
		}
		for i, elem := range invNode.Elems {
			ictx := fmt.Sprintf("manifest.invariants[%d]", i)
			if elem.Kind != rt.JSONObject {
				return nil, fmt.Errorf("%s: expected object", ictx)
			}
			if err := checkAllowedKeys(elem, map[string]bool{"name": true, "expr": true, "schemas": true}, ictx); err != nil {
				return nil, err
			}
			name, err := reqString(elem, "name", ictx)
			if err != nil {
				return nil, err
			}
			expr, err := reqString(elem, "expr", ictx)
			if err != nil {
				return nil, err
			}
			schemas, err := optStringArray(elem, "schemas", ictx)
			if err != nil {
				return nil, err
			}
			doc.Invariants = append(doc.Invariants, manifestInvariant{
				Name:    name,
				Expr:    expr,
				Schemas: schemas,
			})
		}
	}
	if arr, err := reqArray(root, "externs", "manifest"); err != nil {
		return nil, err
	} else {
		for i, elem := range arr {
			e, err := decodeExtern(elem, fmt.Sprintf("manifest.externs[%d]", i))
			if err != nil {
				return nil, err
			}
			doc.Externs = append(doc.Externs, e)
		}
	}
	if arr, err := reqArray(root, "funcs", "manifest"); err != nil {
		return nil, err
	} else {
		seenFuncs := make(map[string]bool, len(arr))
		for i, elem := range arr {
			fn, err := decodeFunc(elem, fmt.Sprintf("manifest.funcs[%d]", i))
			if err != nil {
				return nil, err
			}
			if seenFuncs[fn.Name] {
				return nil, fmt.Errorf("manifest.funcs[%d]: duplicate function name %q", i, fn.Name)
			}
			seenFuncs[fn.Name] = true
			doc.Funcs = append(doc.Funcs, fn)
		}
	}
	return doc, nil
}

func decodeType(n *rt.JsonNode, ctx string) (manifestType, error) {
	if n.Kind != rt.JSONObject {
		return manifestType{}, fmt.Errorf("%s: expected object", ctx)
	}
	allowed := map[string]bool{
		"name": true, "base": true, "is_union": true, "literals": true,
		"constraints": true, "rule": true, "accepts": true, "rejects": true,
	}
	if err := checkAllowedKeys(n, allowed, ctx); err != nil {
		return manifestType{}, err
	}
	name, err := reqString(n, "name", ctx)
	if err != nil {
		return manifestType{}, err
	}
	base, err := reqString(n, "base", ctx)
	if err != nil {
		return manifestType{}, err
	}
	ruleText, err := reqString(n, "rule", ctx)
	if err != nil {
		return manifestType{}, err
	}
	isUnion, err := optBool(n, "is_union", ctx)
	if err != nil {
		return manifestType{}, err
	}
	rawLits, err := optStringArray(n, "literals", ctx)
	if err != nil {
		return manifestType{}, err
	}
	var intLits []int64
	var strLits []string
	var fltLits []float64
	var boolLits []bool
	if isUnion && len(rawLits) > 0 {
		switch base {
		case "int":
			for i, ls := range rawLits {
				iv, perr := strconv.ParseInt(strings.TrimSpace(ls), 10, 64)
				if perr != nil {
					return manifestType{}, fmt.Errorf("%s.literals[%d]: invalid int64 literal %q: %w", ctx, i, ls, perr)
				}
				intLits = append(intLits, iv)
			}
		case "string":
			for i, ls := range rawLits {
				sv, uerr := strconv.Unquote(ls)
				if uerr != nil {
					return manifestType{}, fmt.Errorf("%s.literals[%d]: invalid Go-quoted string literal %q: %w", ctx, i, ls, uerr)
				}
				strLits = append(strLits, sv)
			}
		case "float64":
			for i, ls := range rawLits {
				fv, ferr := strconv.ParseFloat(strings.TrimSpace(ls), 64)
				if ferr != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
					return manifestType{}, fmt.Errorf("%s.literals[%d]: invalid float64 literal %q", ctx, i, ls)
				}
				fltLits = append(fltLits, fv)
			}
		case "bool":
			for i, ls := range rawLits {
				bv, berr := strconv.ParseBool(strings.TrimSpace(ls))
				if berr != nil {
					return manifestType{}, fmt.Errorf("%s.literals[%d]: invalid bool literal %q: %w", ctx, i, ls, berr)
				}
				boolLits = append(boolLits, bv)
			}
		}
	}
	if _, err := optInt(n, "accepts", ctx); err != nil {
		return manifestType{}, err
	}
	if _, err := optInt(n, "rejects", ctx); err != nil {
		return manifestType{}, err
	}
	var minInt, maxInt *int64
	var constraints []manifestConstraint
	if cNode, ok := objField(n, "constraints"); ok {
		if cNode.Kind != rt.JSONArray {
			return manifestType{}, fmt.Errorf("%s.constraints: expected array", ctx)
		}
		allowedC := map[string]bool{
			"kind": true, "min_int": true, "max_int": true, "min_flt": true,
			"max_flt": true, "is_float": true, "arg": true, "text": true,
		}
		for i, c := range cNode.Elems {
			cctx := fmt.Sprintf("%s.constraints[%d]", ctx, i)
			if c.Kind != rt.JSONObject {
				return manifestType{}, fmt.Errorf("%s: expected object", cctx)
			}
			if err := checkAllowedKeys(c, allowedC, cctx); err != nil {
				return manifestType{}, err
			}
			kind, err := reqString(c, "kind", cctx)
			if err != nil {
				return manifestType{}, err
			}
			cText, err := reqString(c, "text", cctx)
			if err != nil {
				return manifestType{}, err
			}
			_, hasMinInt := objField(c, "min_int")
			cMinInt, err := optInt(c, "min_int", cctx)
			if err != nil {
				return manifestType{}, err
			}
			_, hasMaxInt := objField(c, "max_int")
			cMaxInt, err := optInt(c, "max_int", cctx)
			if err != nil {
				return manifestType{}, err
			}
			_, hasMinFlt := objField(c, "min_flt")
			cMinFlt, err := optFloat(c, "min_flt", cctx)
			if err != nil {
				return manifestType{}, err
			}
			_, hasMaxFlt := objField(c, "max_flt")
			cMaxFlt, err := optFloat(c, "max_flt", cctx)
			if err != nil {
				return manifestType{}, err
			}
			isFloat, err := optBool(c, "is_float", cctx)
			if err != nil {
				return manifestType{}, err
			}
			cArg, err := optString(c, "arg", cctx)
			if err != nil {
				return manifestType{}, err
			}
			mc := manifestConstraint{
				Kind:    kind,
				IsFloat: isFloat,
				Arg:     cArg,
				Text:    cText,
			}
			if hasMinInt {
				v := cMinInt
				mc.MinInt = &v
			}
			if hasMaxInt {
				v := cMaxInt
				mc.MaxInt = &v
			}
			if hasMinFlt {
				v := cMinFlt
				mc.MinFlt = &v
			}
			if hasMaxFlt {
				v := cMaxFlt
				mc.MaxFlt = &v
			}
			constraints = append(constraints, mc)
			if base == "int" && kind == "range" && !isFloat {
				if hasMinInt && (minInt == nil || cMinInt > *minInt) {
					v := cMinInt
					minInt = &v
				}
				if hasMaxInt && (maxInt == nil || cMaxInt < *maxInt) {
					v := cMaxInt
					maxInt = &v
				}
			}
		}
	}
	return manifestType{
		Name: name, Base: base, IsUnion: isUnion, Rule: ruleText,
		MinInt: minInt, MaxInt: maxInt,
		IntLiterals: intLits, StringLiterals: strLits, FloatLiterals: fltLits, BoolLiterals: boolLits,
		Constraints: constraints,
	}, nil
}

func decodeField(n *rt.JsonNode, ctx string) (manifestField, error) {
	if n.Kind != rt.JSONObject {
		return manifestField{}, fmt.Errorf("%s: expected object", ctx)
	}
	if err := checkAllowedKeys(n, map[string]bool{"name": true, "type": true, "optional": true}, ctx); err != nil {
		return manifestField{}, err
	}
	name, err := reqString(n, "name", ctx)
	if err != nil {
		return manifestField{}, err
	}
	typ, err := reqString(n, "type", ctx)
	if err != nil {
		return manifestField{}, err
	}
	opt, err := optBool(n, "optional", ctx)
	if err != nil {
		return manifestField{}, err
	}
	return manifestField{Name: name, Type: typ, Optional: opt}, nil
}

func decodeStruct(n *rt.JsonNode, ctx string) (manifestStruct, error) {
	if n.Kind != rt.JSONObject {
		return manifestStruct{}, fmt.Errorf("%s: expected object", ctx)
	}
	if err := checkAllowedKeys(n, map[string]bool{"name": true, "fields": true}, ctx); err != nil {
		return manifestStruct{}, err
	}
	name, err := reqString(n, "name", ctx)
	if err != nil {
		return manifestStruct{}, err
	}
	arr, err := reqArray(n, "fields", ctx)
	if err != nil {
		return manifestStruct{}, err
	}
	var fields []manifestField
	for i, f := range arr {
		df, err := decodeField(f, fmt.Sprintf("%s.fields[%d]", ctx, i))
		if err != nil {
			return manifestStruct{}, err
		}
		fields = append(fields, df)
	}
	return manifestStruct{Name: name, Fields: fields}, nil
}

func decodeSchema(n *rt.JsonNode, ctx string) (manifestSchema, error) {
	if n.Kind != rt.JSONObject {
		return manifestSchema{}, fmt.Errorf("%s: expected object", ctx)
	}
	if err := checkAllowedKeys(n, map[string]bool{"name": true, "file": true, "fields": true}, ctx); err != nil {
		return manifestSchema{}, err
	}
	name, err := reqString(n, "name", ctx)
	if err != nil {
		return manifestSchema{}, err
	}
	file, err := reqString(n, "file", ctx)
	if err != nil {
		return manifestSchema{}, err
	}
	arr, err := reqArray(n, "fields", ctx)
	if err != nil {
		return manifestSchema{}, err
	}
	var fields []manifestField
	for i, f := range arr {
		df, err := decodeField(f, fmt.Sprintf("%s.fields[%d]", ctx, i))
		if err != nil {
			return manifestSchema{}, err
		}
		fields = append(fields, df)
	}
	return manifestSchema{Name: name, File: file, Fields: fields}, nil
}

func decodeOpaqueType(n *rt.JsonNode, ctx string) (manifestOpaqueType, error) {
	if n.Kind != rt.JSONObject {
		return manifestOpaqueType{}, fmt.Errorf("%s: expected object", ctx)
	}
	allowed := map[string]bool{"name": true, "go_pkg": true, "go_type": true, "is_pointer": true}
	if err := checkAllowedKeys(n, allowed, ctx); err != nil {
		return manifestOpaqueType{}, err
	}
	name, err := reqString(n, "name", ctx)
	if err != nil {
		return manifestOpaqueType{}, err
	}
	pkg, err := reqString(n, "go_pkg", ctx)
	if err != nil {
		return manifestOpaqueType{}, err
	}
	gt, err := reqString(n, "go_type", ctx)
	if err != nil {
		return manifestOpaqueType{}, err
	}
	isPtr, err := optBool(n, "is_pointer", ctx)
	if err != nil {
		return manifestOpaqueType{}, err
	}
	return manifestOpaqueType{Name: name, GoPkg: pkg, GoType: gt, IsPointer: isPtr}, nil
}

func decodeExtern(n *rt.JsonNode, ctx string) (manifestExtern, error) {
	if n.Kind != rt.JSONObject {
		return manifestExtern{}, fmt.Errorf("%s: expected object", ctx)
	}
	allowed := map[string]bool{
		"name": true, "pure": true, "go_pkg": true, "go_symbol": true,
		"params": true, "param_go_types": true, "return": true, "return_go_type": true, "lift": true,
	}
	if err := checkAllowedKeys(n, allowed, ctx); err != nil {
		return manifestExtern{}, err
	}
	name, err := reqString(n, "name", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	pure, err := reqBool(n, "pure", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	pkg, err := reqString(n, "go_pkg", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	sym, err := reqString(n, "go_symbol", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	params, err := reqStringArray(n, "params", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	paramGo, err := optStringArray(n, "param_go_types", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	ret, err := reqString(n, "return", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	retGo, err := optString(n, "return_go_type", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	lift, err := optString(n, "lift", ctx)
	if err != nil {
		return manifestExtern{}, err
	}
	if lift != "" && lift != "error" && lift != "bool" {
		return manifestExtern{}, fmt.Errorf("%s.lift: invalid lift mode %q", ctx, lift)
	}
	return manifestExtern{
		Name: name, Pure: pure, GoPkg: pkg, GoSymbol: sym,
		Params: params, ParamGoTypes: paramGo, Return: ret, ReturnGoType: retGo, Lift: lift,
	}, nil
}

func decodeFunc(n *rt.JsonNode, ctx string) (manifestFunc, error) {
	if n.Kind != rt.JSONObject {
		return manifestFunc{}, fmt.Errorf("%s: expected object", ctx)
	}
	allowed := map[string]bool{
		"name": true, "kind": true, "params": true, "return": true,
		"reads": true, "writes": true, "requires": true, "consumes": true, "produces": true, "calls": true,
	}
	if err := checkAllowedKeys(n, allowed, ctx); err != nil {
		return manifestFunc{}, err
	}
	name, err := reqString(n, "name", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	kind, err := reqString(n, "kind", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	if kind != "fn" && kind != "flow" {
		return manifestFunc{}, fmt.Errorf("%s.kind: expected 'fn' or 'flow', got %q", ctx, kind)
	}
	params, err := reqStringArray(n, "params", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	ret, err := reqString(n, "return", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	reads, err := optStringArray(n, "reads", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	writes, err := optStringArray(n, "writes", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	requires, err := optStringArray(n, "requires", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	consumes, err := optStringArray(n, "consumes", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	produces, err := optStringArray(n, "produces", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	calls, err := optStringArray(n, "calls", ctx)
	if err != nil {
		return manifestFunc{}, err
	}
	return manifestFunc{
		Name: name, Kind: kind, Params: params, Return: ret,
		Reads: reads, Writes: writes, Requires: requires, Consumes: consumes, Produces: produces, Calls: calls,
	}, nil
}

func objField(obj *rt.JsonNode, key string) (*rt.JsonNode, bool) {
	for _, f := range obj.Fields {
		if f.Key == key {
			return f.Node, true
		}
	}
	return nil, false
}

func checkAllowedKeys(obj *rt.JsonNode, allowed map[string]bool, ctx string) error {
	for _, f := range obj.Fields {
		if !allowed[f.Key] {
			return fmt.Errorf("%s: unknown field %q", ctx, f.Key)
		}
	}
	return nil
}

func reqString(obj *rt.JsonNode, key, ctx string) (string, error) {
	v, ok := objField(obj, key)
	if !ok {
		return "", fmt.Errorf("%s: missing required field %q", ctx, key)
	}
	if v.Kind != rt.JSONString {
		return "", fmt.Errorf("%s.%s: expected string", ctx, key)
	}
	return v.Str, nil
}

func optString(obj *rt.JsonNode, key, ctx string) (string, error) {
	v, ok := objField(obj, key)
	if !ok {
		return "", nil
	}
	if v.Kind != rt.JSONString {
		return "", fmt.Errorf("%s.%s: expected string", ctx, key)
	}
	return v.Str, nil
}

func reqBool(obj *rt.JsonNode, key, ctx string) (bool, error) {
	v, ok := objField(obj, key)
	if !ok {
		return false, fmt.Errorf("%s: missing required field %q", ctx, key)
	}
	if v.Kind != rt.JSONBool {
		return false, fmt.Errorf("%s.%s: expected boolean", ctx, key)
	}
	return v.Bool, nil
}

func optBool(obj *rt.JsonNode, key, ctx string) (bool, error) {
	v, ok := objField(obj, key)
	if !ok {
		return false, nil
	}
	if v.Kind != rt.JSONBool {
		return false, fmt.Errorf("%s.%s: expected boolean", ctx, key)
	}
	return v.Bool, nil
}

func reqInt(obj *rt.JsonNode, key, ctx string) (int64, error) {
	v, ok := objField(obj, key)
	if !ok {
		return 0, fmt.Errorf("%s: missing required field %q", ctx, key)
	}
	if v.Kind != rt.JSONNumber {
		return 0, fmt.Errorf("%s.%s: expected integer", ctx, key)
	}
	iv, err := strconv.ParseInt(string(v.Raw), 10, 64)
	if err != nil {
		return 0, fmt.Errorf("%s.%s: invalid integer %q", ctx, key, string(v.Raw))
	}
	return iv, nil
}

func optInt(obj *rt.JsonNode, key, ctx string) (int64, error) {
	if _, ok := objField(obj, key); !ok {
		return 0, nil
	}
	return reqInt(obj, key, ctx)
}

func optFloat(obj *rt.JsonNode, key, ctx string) (float64, error) {
	v, ok := objField(obj, key)
	if !ok {
		return 0, nil
	}
	if v.Kind != rt.JSONNumber {
		return 0, fmt.Errorf("%s.%s: expected number", ctx, key)
	}
	fv, err := strconv.ParseFloat(string(v.Raw), 64)
	if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
		return 0, fmt.Errorf("%s.%s: invalid float %q", ctx, key, string(v.Raw))
	}
	return fv, nil
}

func reqArray(obj *rt.JsonNode, key, ctx string) ([]*rt.JsonNode, error) {
	v, ok := objField(obj, key)
	if !ok {
		return nil, fmt.Errorf("%s: missing required field %q", ctx, key)
	}
	if v.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s.%s: expected array", ctx, key)
	}
	return v.Elems, nil
}

func reqStringArray(obj *rt.JsonNode, key, ctx string) ([]string, error) {
	elems, err := reqArray(obj, key, ctx)
	if err != nil {
		return nil, err
	}
	out := make([]string, len(elems))
	for i, e := range elems {
		if e.Kind != rt.JSONString {
			return nil, fmt.Errorf("%s.%s[%d]: expected string", ctx, key, i)
		}
		out[i] = e.Str
	}
	return out, nil
}

func optStringArray(obj *rt.JsonNode, key, ctx string) ([]string, error) {
	if _, ok := objField(obj, key); !ok {
		return nil, nil
	}
	return reqStringArray(obj, key, ctx)
}

func tagBaseName(s string) string {
	if idx := strings.IndexByte(s, '('); idx >= 0 {
		return strings.TrimSpace(s[:idx])
	}
	return strings.TrimSpace(s)
}

func tagArgNames(s string) []string {
	open := strings.IndexByte(s, '(')
	closeIdx := strings.LastIndexByte(s, ')')
	if open <= 0 || closeIdx <= open+1 {
		return nil
	}
	parts := strings.Split(s[open+1:closeIdx], ",")
	out := make([]string, 0, len(parts))
	for _, part := range parts {
		if p := strings.TrimSpace(part); p != "" {
			out = append(out, p)
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func tagArgName(s string) (string, bool) {
	args := tagArgNames(s)
	if len(args) == 1 {
		return args[0], true
	}
	return "", false
}

func tagHasParam(s string) bool {
	return len(tagArgNames(s)) > 0
}
