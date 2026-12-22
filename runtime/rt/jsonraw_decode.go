package rt

import (
	"fmt"
	"math"
	"strconv"
)

func parseInt64Bytes(raw []byte) (int64, bool) {
	if len(raw) == 0 {
		return 0, false
	}
	neg := false
	i := 0
	if raw[0] == '-' {
		neg = true
		i = 1
	} else if raw[0] == '+' {
		i = 1
	}
	if i >= len(raw) {
		return 0, false
	}
	const maxPos = uint64(math.MaxInt64)
	const maxNeg = uint64(1) << 63
	limit := maxPos
	if neg {
		limit = maxNeg
	}
	var acc uint64
	for ; i < len(raw); i++ {
		c := raw[i]
		if c < '0' || c > '9' {
			return 0, false
		}
		d := uint64(c - '0')
		if acc > (limit-d)/10 {
			return 0, false
		}
		acc = acc*10 + d
	}
	if neg {
		if acc == maxNeg {
			return math.MinInt64, true
		}
		return -int64(acc), true
	}
	return int64(acc), true
}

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
	v, ok := parseInt64Bytes(n.Raw)
	if !ok {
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
	out := make([]string, len(n.Elems))
	for i, el := range n.Elems {
		if el == nil || el.Kind != JSONString {
			return nil, fmt.Errorf("%s[%d] must be a string", ctx, i)
		}
		out[i] = el.Str
	}
	return out, nil
}

// DecodeInts decodes a strict JSON array of int64 values.
func DecodeInts(n *JsonNode, ctx string) ([]int64, error) {
	if n == nil || n.Kind != JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]int64, len(n.Elems))
	for i, el := range n.Elems {
		if el == nil || el.Kind != JSONNumber {
			return nil, fmt.Errorf("%s[%d] must be an integer", ctx, i)
		}
		v, ok := parseInt64Bytes(el.Raw)
		if !ok {
			return nil, fmt.Errorf("%s[%d] must be an int64", ctx, i)
		}
		out[i] = v
	}
	return out, nil
}

// DecodeFloats decodes a strict JSON array of finite float64 values.
func DecodeFloats(n *JsonNode, ctx string) ([]float64, error) {
	if n == nil || n.Kind != JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]float64, len(n.Elems))
	for i, el := range n.Elems {
		if el == nil || el.Kind != JSONNumber {
			return nil, fmt.Errorf("%s[%d] must be a number", ctx, i)
		}
		v, err := strconv.ParseFloat(string(el.Raw), 64)
		if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
			return nil, fmt.Errorf("%s[%d] must be a finite float64", ctx, i)
		}
		out[i] = v
	}
	return out, nil
}

// DecodeBools decodes a strict JSON array of booleans.
func DecodeBools(n *JsonNode, ctx string) ([]bool, error) {
	if n == nil || n.Kind != JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]bool, len(n.Elems))
	for i, el := range n.Elems {
		if el == nil || el.Kind != JSONBool {
			return nil, fmt.Errorf("%s[%d] must be a boolean", ctx, i)
		}
		out[i] = el.Bool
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
		if f.Node == nil || f.Node.Kind != JSONString {
			return nil, fmt.Errorf("%s.%s must be a string", ctx, f.Key)
		}
		out[f.Key] = f.Node.Str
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
