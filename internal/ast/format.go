package ast

import (
	"fmt"
	"strconv"
	"strings"
)

// FormatExpr renders a deterministic, canonical string representation of an expression.
func FormatExpr(e Expr) string {
	if e == nil {
		return ""
	}
	switch x := e.(type) {
	case *LitExpr:
		switch x.Lit.Kind {
		case LitInt:
			return strconv.FormatInt(x.Lit.Int, 10)
		case LitFloat:
			return strconv.FormatFloat(x.Lit.Float, 'g', -1, 64)
		case LitBool:
			if x.Lit.Bool {
				return "true"
			}
			return "false"
		case LitString:
			return strconv.Quote(x.Lit.Str)
		default:
			return ""
		}
	case *IdentExpr:
		return x.Name
	case *FieldExpr:
		return FormatExpr(x.X) + "." + x.Field
	case *UnaryExpr:
		inner := FormatExpr(x.X)
		if _, isBin := x.X.(*BinaryExpr); isBin {
			return x.Op + "(" + inner + ")"
		}
		return x.Op + inner
	case *BinaryExpr:
		l := formatSubExpr(x.X, x.Op, binPrec(x.Op), false)
		r := formatSubExpr(x.Y, x.Op, binPrec(x.Op), true)
		return l + " " + x.Op + " " + r
	case *CallExpr:
		args := make([]string, len(x.Args))
		for i, a := range x.Args {
			args[i] = FormatExpr(a)
		}
		return fmt.Sprintf("%s(%s)", FormatExpr(x.Fun), strings.Join(args, ", "))
	case *TryExpr:
		return FormatExpr(x.X) + "?"
	default:
		return fmt.Sprintf("<%T>", e)
	}
}

func binPrec(op string) int {
	switch op {
	case "=>":
		return 0
	case "||":
		return 1
	case "&&":
		return 2
	case "==", "!=":
		return 3
	case "<", "<=", ">", ">=":
		return 4
	case "+", "-":
		return 5
	case "*", "/", "%":
		return 6
	default:
		return -1
	}
}

func formatSubExpr(e Expr, parentOp string, parentPrec int, isRight bool) string {
	s := FormatExpr(e)
	if b, ok := e.(*BinaryExpr); ok {
		p := binPrec(b.Op)
		if p < parentPrec || (parentOp == "=>" && !isRight && p == parentPrec) || (isRight && p == parentPrec && parentOp != "&&" && parentOp != "||" && parentOp != "=>") {
			return "(" + s + ")"
		}
	}
	return s
}

// FormatTerminalDecl renders a canonical top-level terminal state declaration.
func FormatTerminalDecl(d *TerminalDecl) string {
	if d == nil || len(d.Tags) == 0 {
		return "terminal"
	}
	return "terminal " + strings.Join(d.Tags, ", ")
}

// FlattenFieldChain returns the dot-separated identifier components if e is a pure a.b.c field chain.
func FlattenFieldChain(e Expr) ([]string, bool) {
	switch x := e.(type) {
	case *IdentExpr:
		return []string{x.Name}, true
	case *FieldExpr:
		head, ok := FlattenFieldChain(x.X)
		if !ok {
			return nil, false
		}
		return append(head, x.Field), true
	default:
		return nil, false
	}
}
