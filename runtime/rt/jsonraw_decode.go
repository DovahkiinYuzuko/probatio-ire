package rt

import (
	"fmt"
	"math"
	"strconv"
)

// DecodeString decodes a strict JSON string node.
func DecodeString(n *JsonNode, ctx string) (string, error) {
	if n == nil || n.Kind != JSONString {
		return "", fmt.Errorf("%s must be a string", ctx)
	}
	return n.Str, nil
}

// DecodeBool decodes a strict JSON boolean node.
func DecodeBool(n *JsonNode, ctx string) (bool, error) {
	if n == nil || n.Kind != JSONBool {
		return false, fmt.Errorf("%s must be a boolean", ctx)
	}
	return n.Bool, nil
}

// DecodeInt decodes a strict JSON integer node into int64.
func DecodeInt(n *JsonNode, ctx string) (int64, error) {
	if n == nil || n.Kind != JSONNumber {
		return 0, fmt.Errorf("%s must be an integer", ctx)
	}
	v, err := strconv.ParseInt(string(n.Raw), 10, 64)
	if err != nil {
		return 0, fmt.Errorf("%s must be an int64", ctx)
	}
	return v, nil
}

// DecodeFloat decodes a strict JSON finite number node into float64.
func DecodeFloat(n *JsonNode, ctx string) (float64, error) {
	if n == nil || n.Kind != JSONNumber {
		return 0, fmt.Errorf("%s must be a number", ctx)
	}
	v, err := strconv.ParseFloat(string(n.Raw), 64)
	if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, fmt.Errorf("%s must be a finite float64", ctx)
	}
	return v, nil
}

// DecodeStrings decodes a strict JSON array of strings.
func DecodeStrings(n *JsonNode, ctx string) ([]string, error) {
	if n == nil || n.Kind != JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]string, 0, len(n.Elems))
	for i, el := range n.Elems {
		s, err := DecodeString(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, s)
	}
	return out, nil
}

// DecodeInts decodes a strict JSON array of int64 values.
func DecodeInts(n *JsonNode, ctx string) ([]int64, error) {
	if n == nil || n.Kind != JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]int64, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := DecodeInt(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

// DecodeFloats decodes a strict JSON array of finite float64 values.
func DecodeFloats(n *JsonNode, ctx string) ([]float64, error) {
	if n == nil || n.Kind != JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]float64, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := DecodeFloat(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

// DecodeBools decodes a strict JSON array of booleans.
func DecodeBools(n *JsonNode, ctx string) ([]bool, error) {
	if n == nil || n.Kind != JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]bool, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := DecodeBool(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

// DecodeStringMap decodes a strict JSON object mapping string keys to string values.
func DecodeStringMap(n *JsonNode, ctx string) (map[string]string, error) {
	if n == nil || n.Kind != JSONObject {
		return nil, fmt.Errorf("%s must be an object", ctx)
	}
	out := make(map[string]string, len(n.Fields))
	for _, f := range n.Fields {
		s, err := DecodeString(f.Node, ctx+"."+f.Key)
		if err != nil {
			return nil, err
		}
		out[f.Key] = s
	}
	return out, nil
}

// IsLowerSHA256Hex reports whether s is a 64-character lowercase hexadecimal SHA-256 digest.
func IsLowerSHA256Hex(s string) bool {
	if len(s) != 64 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}
