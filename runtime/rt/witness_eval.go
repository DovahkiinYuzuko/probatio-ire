package rt

import (
	"errors"
	"fmt"
	"math"
	"sort"
	"strings"
)

const maxProvesDepth = 128

var errProvesUnsupported = errors.New("unsupported proves expression")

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
