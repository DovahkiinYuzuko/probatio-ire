package rt

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
)

func parseEvalNumber(raw string) (evVal, error) {
	if !strings.ContainsAny(raw, ".eE") {
		iv, err := strconv.ParseInt(raw, 10, 64)
		if err != nil {
			return evVal{}, fmt.Errorf("integer literal %q overflows int64", raw)
		}
		return evVal{kind: evInt, i: iv}, nil
	}
	fv, err := strconv.ParseFloat(raw, 64)
	if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
		return evVal{}, fmt.Errorf("invalid float literal %q", raw)
	}
	return evVal{kind: evFloat, f: fv}, nil
}

func jsonBytesToEvalVal(name string, raw []byte) (evVal, error) {
	n, err := ParseStrictJSON(raw)
	if err != nil {
		return evVal{}, fmt.Errorf("identifier %q has invalid JSON: %w", name, err)
	}
	switch n.Kind {
	case JSONNull:
		return evVal{kind: evNull}, nil
	case JSONBool:
		return evVal{kind: evBool, b: n.Bool}, nil
	case JSONString:
		return evVal{kind: evString, s: n.Str}, nil
	case JSONNumber:
		return parseEvalNumber(string(n.Raw))
	default:
		return evVal{}, errProvesUnsupported
	}
}

func isNumericKind(k evKind) bool { return k == evInt || k == evFloat }

func toBigRat(v evVal) (*big.Rat, bool) {
	if v.kind == evInt {
		return new(big.Rat).SetInt64(v.i), true
	}
	r := new(big.Rat).SetFloat64(v.f)
	return r, r != nil
}

func compareNumbers(a, b evVal) (int, error) {
	if a.kind == evInt && b.kind == evInt {
		switch {
		case a.i < b.i:
			return -1, nil
		case a.i > b.i:
			return 1, nil
		default:
			return 0, nil
		}
	}
	if a.kind == evFloat && b.kind == evFloat {
		switch {
		case a.f < b.f:
			return -1, nil
		case a.f > b.f:
			return 1, nil
		default:
			return 0, nil
		}
	}
	ra, okA := toBigRat(a)
	rb, okB := toBigRat(b)
	if !okA || !okB {
		return 0, fmt.Errorf("non-finite float comparison")
	}
	return ra.Cmp(rb), nil
}

func evalEqual(a, b evVal) (bool, error) {
	if a.kind == evNull || b.kind == evNull {
		return a.kind == b.kind, nil
	}
	if isNumericKind(a.kind) && isNumericKind(b.kind) {
		cmp, err := compareNumbers(a, b)
		return cmp == 0, err
	}
	if a.kind != b.kind {
		return false, nil
	}
	switch a.kind {
	case evBool:
		return a.b == b.b, nil
	case evString:
		return a.s == b.s, nil
	default:
		return false, errProvesUnsupported
	}
}

func evalCompare(a, b evVal) (int, error) {
	if isNumericKind(a.kind) && isNumericKind(b.kind) {
		return compareNumbers(a, b)
	}
	if a.kind == evString && b.kind == evString {
		return strings.Compare(a.s, b.s), nil
	}
	return 0, fmt.Errorf("incompatible types for ordering comparison")
}

func checkedIntUnary(fn func(int64) int64, a int64) (res int64, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("%v", r)
		}
	}()
	return fn(a), nil
}

func checkedIntBinary(fn func(int64, int64) int64, a, b int64) (res int64, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("%v", r)
		}
	}()
	return fn(a, b), nil
}

func evalArith(op pTokKind, a, b evVal) (evVal, error) {
	if op == ptPlus && a.kind == evString && b.kind == evString {
		return evVal{kind: evString, s: a.s + b.s}, nil
	}
	if !isNumericKind(a.kind) || !isNumericKind(b.kind) {
		return evVal{}, fmt.Errorf("arithmetic operator requires numeric operands")
	}
	if a.kind == evInt && b.kind == evInt {
		var fn func(int64, int64) int64
		switch op {
		case ptPlus:
			fn = SafeAdd
		case ptMinus:
			fn = SafeSub
		case ptStar:
			fn = SafeMul
		case ptSlash:
			fn = SafeDiv
		case ptPercent:
			fn = SafeMod
		}
		res, err := checkedIntBinary(fn, a.i, b.i)
		if err != nil {
			return evVal{}, err
		}
		return evVal{kind: evInt, i: res}, nil
	}
	if op == ptPercent {
		return evVal{}, fmt.Errorf("modulo operator requires integer operands")
	}
	fa, fb := a.f, b.f
	if a.kind == evInt {
		fa = float64(a.i)
	}
	if b.kind == evInt {
		fb = float64(b.i)
	}
	var res float64
	switch op {
	case ptPlus:
		res = fa + fb
	case ptMinus:
		res = fa - fb
	case ptStar:
		res = fa * fb
	case ptSlash:
		if fb == 0 {
			return evVal{}, fmt.Errorf("division by zero")
		}
		res = fa / fb
	}
	if math.IsNaN(res) || math.IsInf(res, 0) {
		return evVal{}, fmt.Errorf("non-finite floating-point arithmetic result")
	}
	return evVal{kind: evFloat, f: res}, nil
}
