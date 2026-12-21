package rt

import (
	"fmt"
)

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
