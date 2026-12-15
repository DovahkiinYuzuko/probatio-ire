package rt

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

const maxProvesDepth = 128

var errProvesUnsupported = errors.New("unsupported proves expression")

type pTokKind int

const (
	ptEOF pTokKind = iota
	ptLParen
	ptRParen
	ptImplies
	ptOr
	ptAnd
	ptNot
	ptEQ
	ptNE
	ptLT
	ptLE
	ptGT
	ptGE
	ptPlus
	ptMinus
	ptStar
	ptSlash
	ptPercent
	ptBool
	ptNull
	ptNumber
	ptString
	ptIdent
)

type pTok struct {
	kind pTokKind
	text string
	bval bool
	sval string
}

func lexProves(src string) ([]pTok, error) {
	var toks []pTok
	i := 0
	for i < len(src) {
		c := src[i]
		if c == ' ' || c == '\t' || c == '\r' || c == '\n' {
			i++
			continue
		}
		if i+1 < len(src) {
			two := src[i : i+2]
			switch two {
			case "||":
				toks = append(toks, pTok{kind: ptOr, text: two})
				i += 2
				continue
			case "&&":
				toks = append(toks, pTok{kind: ptAnd, text: two})
				i += 2
				continue
			case "==":
				toks = append(toks, pTok{kind: ptEQ, text: two})
				i += 2
				continue
			case "!=":
				toks = append(toks, pTok{kind: ptNE, text: two})
				i += 2
				continue
			case "<=":
				toks = append(toks, pTok{kind: ptLE, text: two})
				i += 2
				continue
			case ">=":
				toks = append(toks, pTok{kind: ptGE, text: two})
				i += 2
				continue
			case "=>":
				toks = append(toks, pTok{kind: ptImplies, text: two})
				i += 2
				continue
			case "->":
				return nil, errProvesUnsupported
			}
		}
		switch c {
		case '(':
			toks = append(toks, pTok{kind: ptLParen, text: "("})
			i++
		case ')':
			toks = append(toks, pTok{kind: ptRParen, text: ")"})
			i++
		case '!':
			toks = append(toks, pTok{kind: ptNot, text: "!"})
			i++
		case '<':
			toks = append(toks, pTok{kind: ptLT, text: "<"})
			i++
		case '>':
			toks = append(toks, pTok{kind: ptGT, text: ">"})
			i++
		case '+':
			toks = append(toks, pTok{kind: ptPlus, text: "+"})
			i++
		case '-':
			toks = append(toks, pTok{kind: ptMinus, text: "-"})
			i++
		case '*':
			toks = append(toks, pTok{kind: ptStar, text: "*"})
			i++
		case '/':
			toks = append(toks, pTok{kind: ptSlash, text: "/"})
			i++
		case '%':
			toks = append(toks, pTok{kind: ptPercent, text: "%"})
			i++
		case '"':
			s, consumed, err := parseDoubleQuotedEscaped(src[i:], false, false, false, true, false)
			if err != nil {
				return nil, fmt.Errorf("invalid string literal at offset %d: %w", i, err)
			}
			toks = append(toks, pTok{kind: ptString, text: src[i : i+consumed], sval: s})
			i += consumed
		case '\'':
			s, consumed, err := parseYamlSingleQuoted(src[i:])
			if err != nil {
				return nil, fmt.Errorf("invalid string literal at offset %d: %w", i, err)
			}
			toks = append(toks, pTok{kind: ptString, text: src[i : i+consumed], sval: s})
			i += consumed
		default:
			if c >= '0' && c <= '9' {
				start := i
				for i < len(src) && src[i] >= '0' && src[i] <= '9' {
					i++
				}
				if i < len(src) && src[i] == '.' && i+1 < len(src) && src[i+1] >= '0' && src[i+1] <= '9' {
					i++
					for i < len(src) && src[i] >= '0' && src[i] <= '9' {
						i++
					}
				}
				if i < len(src) && (src[i] == 'e' || src[i] == 'E') {
					i++
					if i < len(src) && (src[i] == '+' || src[i] == '-') {
						i++
					}
					expStart := i
					for i < len(src) && src[i] >= '0' && src[i] <= '9' {
						i++
					}
					if i == expStart {
						return nil, fmt.Errorf("invalid exponent in number at offset %d", start)
					}
				}
				if i < len(src) && isIdentStart(src[i]) {
					return nil, errProvesUnsupported
				}
				toks = append(toks, pTok{kind: ptNumber, text: src[start:i]})
				continue
			}
			if isIdentStart(c) {
				start := i
				for i < len(src) && isIdentPart(src[i]) {
					i++
				}
				for i < len(src) && src[i] == '.' {
					if i+1 >= len(src) || !isIdentStart(src[i+1]) {
						return nil, fmt.Errorf("invalid dotted identifier at offset %d", start)
					}
					i++
					for i < len(src) && isIdentPart(src[i]) {
						i++
					}
				}
				word := src[start:i]
				switch word {
				case "true":
					toks = append(toks, pTok{kind: ptBool, text: word, bval: true})
				case "false":
					toks = append(toks, pTok{kind: ptBool, text: word, bval: false})
				case "null":
					toks = append(toks, pTok{kind: ptNull, text: word})
				case "forall", "exists", "in", "matches", "let", "if", "then", "else":
					return nil, errProvesUnsupported
				default:
					toks = append(toks, pTok{kind: ptIdent, text: word})
				}
				continue
			}
			return nil, errProvesUnsupported
		}
	}
	toks = append(toks, pTok{kind: ptEOF})
	return toks, nil
}

func isIdentStart(c byte) bool {
	return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_'
}

func isIdentPart(c byte) bool {
	return isIdentStart(c) || (c >= '0' && c <= '9')
}

type evKind int

const (
	evNull evKind = iota
	evBool
	evInt
	evFloat
	evString
)

type evVal struct {
	kind evKind
	b    bool
	i    int64
	f    float64
	s    string
}

type provesParser struct {
	toks     []pTok
	pos      int
	depth    int
	env      map[string][]byte
	twoState bool
	oldEnv   map[string][]byte
	newEnv   map[string][]byte
	oldRefs  map[string]bool
	newRefs  map[string]bool
}

func (p *provesParser) peek() pTok { return p.toks[p.pos] }
func (p *provesParser) next() pTok { t := p.toks[p.pos]; p.pos++; return t }

func (p *provesParser) enter() error {
	p.depth++
	if p.depth > maxProvesDepth {
		return fmt.Errorf("expression nesting exceeds %d", maxProvesDepth)
	}
	return nil
}

func (p *provesParser) leave() { p.depth-- }

// EvalSimpleProves evaluates a boolean/comparison/arithmetic witness `proves`
// expression against env ("Schema.key" -> strict RFC 8259 JSON raw bytes).
// It uses checked int64 arithmetic via SafeAdd/SafeSub/SafeMul/SafeDiv.
// Returns (result, supported, err). Unsupported language forms yield (false, false, nil).
func EvalSimpleProves(expr string, env map[string][]byte) (bool, bool, error) {
	if strings.TrimSpace(expr) == "" {
		return false, false, fmt.Errorf("empty proves expression")
	}
	toks, err := lexProves(expr)
	if err != nil {
		if errors.Is(err, errProvesUnsupported) {
			return false, false, nil
		}
		return false, true, err
	}
	p := &provesParser{toks: toks, env: env}
	val, err := p.parseImplies(true)
	if err != nil {
		if errors.Is(err, errProvesUnsupported) {
			return false, false, nil
		}
		return false, true, err
	}
	if p.peek().kind != ptEOF {
		return false, true, fmt.Errorf("unexpected token %q", p.peek().text)
	}
	if val.kind != evBool {
		return false, true, fmt.Errorf("proves expression must evaluate to bool")
	}
	return val.b, true, nil
}

// ExtractTwoStateRefs parses a 2-state invariant expression and returns the
// sorted unique Schema.key references inside old(...) and new(...).
// Bare unadorned identifiers and malformed old/new calls are rejected.
func ExtractTwoStateRefs(expr string) (oldKeys []string, newKeys []string, err error) {
	if strings.TrimSpace(expr) == "" {
		return nil, nil, fmt.Errorf("empty invariant expression")
	}
	toks, err := lexProves(expr)
	if err != nil {
		return nil, nil, err
	}
	p := &provesParser{
		toks:     toks,
		twoState: true,
		oldRefs:  make(map[string]bool),
		newRefs:  make(map[string]bool),
	}
	if _, err := p.parseImplies(false); err != nil {
		return nil, nil, err
	}
	if p.peek().kind != ptEOF {
		return nil, nil, fmt.Errorf("unexpected token %q", p.peek().text)
	}
	for k := range p.oldRefs {
		oldKeys = append(oldKeys, k)
	}
	for k := range p.newRefs {
		newKeys = append(newKeys, k)
	}
	sort.Strings(oldKeys)
	sort.Strings(newKeys)
	return oldKeys, newKeys, nil
}

// EvalTwoStateInvariant evaluates a 2-state invariant expression using old(...)
// lookups from oldEnv and new(...) lookups from newEnv.
// Returns (result, supported, err).
func EvalTwoStateInvariant(expr string, oldEnv, newEnv map[string][]byte) (bool, bool, error) {
	if strings.TrimSpace(expr) == "" {
		return false, false, fmt.Errorf("empty invariant expression")
	}
	toks, err := lexProves(expr)
	if err != nil {
		if errors.Is(err, errProvesUnsupported) {
			return false, false, nil
		}
		return false, true, err
	}
	p := &provesParser{
		toks:     toks,
		twoState: true,
		oldEnv:   oldEnv,
		newEnv:   newEnv,
		oldRefs:  make(map[string]bool),
		newRefs:  make(map[string]bool),
	}
	val, err := p.parseImplies(true)
	if err != nil {
		if errors.Is(err, errProvesUnsupported) {
			return false, false, nil
		}
		return false, true, err
	}
	if p.peek().kind != ptEOF {
		return false, true, fmt.Errorf("unexpected token %q", p.peek().text)
	}
	if val.kind != evBool {
		return false, true, fmt.Errorf("invariant expression must evaluate to bool")
	}
	return val.b, true, nil
}

func (p *provesParser) parseImplies(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	left, err := p.parseOr(eval)
	if err != nil {
		return evVal{}, err
	}
	if p.peek().kind == ptImplies {
		p.next()
		if eval && left.kind != evBool {
			return evVal{}, fmt.Errorf("operator '=>' requires bool operand")
		}
		rhsEval := eval && left.b
		right, err := p.parseImplies(rhsEval)
		if err != nil {
			return evVal{}, err
		}
		if eval {
			if !left.b {
				return evVal{kind: evBool, b: true}, nil
			}
			if right.kind != evBool {
				return evVal{}, fmt.Errorf("operator '=>' requires bool operand")
			}
			return evVal{kind: evBool, b: right.b}, nil
		}
	}
	return left, nil
}

func (p *provesParser) parseOr(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	left, err := p.parseAnd(eval)
	if err != nil {
		return evVal{}, err
	}
	for p.peek().kind == ptOr {
		p.next()
		if eval && left.kind != evBool {
			return evVal{}, fmt.Errorf("operator '||' requires bool operand")
		}
		rhsEval := eval && !left.b
		right, err := p.parseAnd(rhsEval)
		if err != nil {
			return evVal{}, err
		}
		if eval {
			if left.b {
				left = evVal{kind: evBool, b: true}
			} else {
				if right.kind != evBool {
					return evVal{}, fmt.Errorf("operator '||' requires bool operand")
				}
				left = evVal{kind: evBool, b: right.b}
			}
		}
	}
	return left, nil
}

func (p *provesParser) parseAnd(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	left, err := p.parseEq(eval)
	if err != nil {
		return evVal{}, err
	}
	for p.peek().kind == ptAnd {
		p.next()
		if eval && left.kind != evBool {
			return evVal{}, fmt.Errorf("operator '&&' requires bool operand")
		}
		rhsEval := eval && left.b
		right, err := p.parseEq(rhsEval)
		if err != nil {
			return evVal{}, err
		}
		if eval {
			if !left.b {
				left = evVal{kind: evBool, b: false}
			} else {
				if right.kind != evBool {
					return evVal{}, fmt.Errorf("operator '&&' requires bool operand")
				}
				left = evVal{kind: evBool, b: right.b}
			}
		}
	}
	return left, nil
}

func (p *provesParser) parseEq(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	left, err := p.parseRel(eval)
	if err != nil {
		return evVal{}, err
	}
	for p.peek().kind == ptEQ || p.peek().kind == ptNE {
		op := p.next().kind
		right, err := p.parseRel(eval)
		if err != nil {
			return evVal{}, err
		}
		if eval {
			eq, err := evalEqual(left, right)
			if err != nil {
				return evVal{}, err
			}
			if op == ptNE {
				eq = !eq
			}
			left = evVal{kind: evBool, b: eq}
		}
	}
	return left, nil
}

func (p *provesParser) parseRel(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	left, err := p.parseAdd(eval)
	if err != nil {
		return evVal{}, err
	}
	for {
		k := p.peek().kind
		if k != ptLT && k != ptLE && k != ptGT && k != ptGE {
			break
		}
		p.next()
		right, err := p.parseAdd(eval)
		if err != nil {
			return evVal{}, err
		}
		if eval {
			cmp, err := evalCompare(left, right)
			if err != nil {
				return evVal{}, err
			}
			var res bool
			switch k {
			case ptLT:
				res = cmp < 0
			case ptLE:
				res = cmp <= 0
			case ptGT:
				res = cmp > 0
			case ptGE:
				res = cmp >= 0
			}
			left = evVal{kind: evBool, b: res}
		}
	}
	return left, nil
}

func (p *provesParser) parseAdd(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	left, err := p.parseMul(eval)
	if err != nil {
		return evVal{}, err
	}
	for p.peek().kind == ptPlus || p.peek().kind == ptMinus {
		op := p.next().kind
		right, err := p.parseMul(eval)
		if err != nil {
			return evVal{}, err
		}
		if eval {
			v, err := evalArith(op, left, right)
			if err != nil {
				return evVal{}, err
			}
			left = v
		}
	}
	return left, nil
}

func (p *provesParser) parseMul(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	left, err := p.parseUnary(eval)
	if err != nil {
		return evVal{}, err
	}
	for p.peek().kind == ptStar || p.peek().kind == ptSlash || p.peek().kind == ptPercent {
		op := p.next().kind
		right, err := p.parseUnary(eval)
		if err != nil {
			return evVal{}, err
		}
		if eval {
			v, err := evalArith(op, left, right)
			if err != nil {
				return evVal{}, err
			}
			left = v
		}
	}
	return left, nil
}

func (p *provesParser) parseUnary(eval bool) (evVal, error) {
	if err := p.enter(); err != nil {
		return evVal{}, err
	}
	defer p.leave()
	switch p.peek().kind {
	case ptNot:
		p.next()
		v, err := p.parseUnary(eval)
		if err != nil {
			return evVal{}, err
		}
		if !eval {
			return evVal{}, nil
		}
		if v.kind != evBool {
			return evVal{}, fmt.Errorf("operator '!' requires bool operand")
		}
		return evVal{kind: evBool, b: !v.b}, nil
	case ptMinus:
		p.next()
		// Handle -9223372036854775808 (math.MinInt64) without overflowing int64 parsing.
		if p.peek().kind == ptNumber && p.peek().text == "9223372036854775808" {
			p.next()
			return evVal{kind: evInt, i: math.MinInt64}, nil
		}
		v, err := p.parseUnary(eval)
		if err != nil {
			return evVal{}, err
		}
		if !eval {
			return evVal{}, nil
		}
		switch v.kind {
		case evInt:
			res, err := checkedIntUnary(SafeNeg, v.i)
			if err != nil {
				return evVal{}, err
			}
			return evVal{kind: evInt, i: res}, nil
		case evFloat:
			return evVal{kind: evFloat, f: -v.f}, nil
		default:
			return evVal{}, fmt.Errorf("unary '-' requires numeric operand")
		}
	default:
		return p.parsePrimary(eval)
	}
}

func (p *provesParser) parsePrimary(eval bool) (evVal, error) {
	t := p.peek()
	switch t.kind {
	case ptLParen:
		p.next()
		v, err := p.parseImplies(eval)
		if err != nil {
			return evVal{}, err
		}
		if p.peek().kind != ptRParen {
			return evVal{}, fmt.Errorf("expected closing ')'")
		}
		p.next()
		return v, nil
	case ptBool:
		p.next()
		return evVal{kind: evBool, b: t.bval}, nil
	case ptNull:
		p.next()
		return evVal{kind: evNull}, nil
	case ptString:
		p.next()
		return evVal{kind: evString, s: t.sval}, nil
	case ptNumber:
		p.next()
		return parseEvalNumber(t.text)
	case ptIdent:
		p.next()
		if p.twoState {
			if (t.text == "old" || t.text == "new") && p.peek().kind == ptLParen {
				p.next()
				arg := p.peek()
				if arg.kind != ptIdent || !strings.Contains(arg.text, ".") {
					return evVal{}, fmt.Errorf("%s(...) requires a Schema.key field reference", t.text)
				}
				p.next()
				if p.peek().kind != ptRParen {
					return evVal{}, fmt.Errorf("%s(%s) expects closing ')'", t.text, arg.text)
				}
				p.next()
				if t.text == "old" {
					if p.oldRefs != nil {
						p.oldRefs[arg.text] = true
					}
					if !eval {
						return evVal{}, nil
					}
					raw, ok := p.oldEnv[arg.text]
					if !ok {
						return evVal{}, fmt.Errorf("unknown old field reference %q", arg.text)
					}
					return jsonBytesToEvalVal("old("+arg.text+")", raw)
				}
				if p.newRefs != nil {
					p.newRefs[arg.text] = true
				}
				if !eval {
					return evVal{}, nil
				}
				raw, ok := p.newEnv[arg.text]
				if !ok {
					return evVal{}, fmt.Errorf("unknown new field reference %q", arg.text)
				}
				return jsonBytesToEvalVal("new("+arg.text+")", raw)
			}
			return evVal{}, fmt.Errorf("two-state invariant requires old(Schema.key) or new(Schema.key), got %q", t.text)
		}
		if p.peek().kind == ptLParen {
			return evVal{}, errProvesUnsupported
		}
		if !eval {
			return evVal{}, nil
		}
		raw, ok := p.env[t.text]
		if !ok {
			return evVal{}, fmt.Errorf("unknown identifier %q", t.text)
		}
		return jsonBytesToEvalVal(t.text, raw)
	default:
		return evVal{}, fmt.Errorf("unexpected token %q", t.text)
	}
}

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
