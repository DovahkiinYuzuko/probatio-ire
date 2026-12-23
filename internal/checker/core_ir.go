package checker

import (
	"fmt"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/types"
)

// CoreAtomKind classifies atomic (effect-free, flat) operands in Core IR.
type CoreAtomKind int

const (
	CoreAtomUnit CoreAtomKind = iota
	CoreAtomLit
	CoreAtomConst
	CoreAtomSym
	CoreAtomTemp
	CoreAtomSchemaRead
	CoreAtomGlobal
)

// CoreAtom is a side-effect-free ANF operand produced by BuildCoreProgram.
type CoreAtom struct {
	Kind         CoreAtomKind
	Name         string
	SymID        int
	Lit          ast.Literal
	Const        *ConstVal
	Schema       string
	Key          string
	Type         *types.Type
	Pos          ast.Pos
	Coercion     Coercion
	NarrowedType *types.Type
	SourceExpr   ast.Expr
}

// String renders a deterministic canonical debug representation of a.
func (a CoreAtom) String() string {
	switch a.Kind {
	case CoreAtomUnit:
		return "Unit"
	case CoreAtomLit:
		return types.FormatLiteral(a.Lit)
	case CoreAtomConst:
		return "const:" + a.Name
	case CoreAtomSym:
		return fmt.Sprintf("%s#%d", a.Name, a.SymID)
	case CoreAtomTemp:
		return a.Name
	case CoreAtomSchemaRead:
		return fmt.Sprintf("read(%s.%s)", a.Schema, a.Key)
	case CoreAtomGlobal:
		return a.Name
	default:
		return "<atom>"
	}
}

// CoreOp classifies normalized effectful or binding operations in Core IR.
type CoreOp int

const (
	CoreOpBind CoreOp = iota
	CoreOpAssign
	CoreOpUnary
	CoreOpBinary
	CoreOpShortCircuit
	CoreOpTry
	CoreOpCall
	CoreOpSchemaRead
	CoreOpField
	CoreOpStructLit
	CoreOpWith
	CoreOpListLit
	CoreOpMapLit
	CoreOpInterp
	CoreOpEmit
	CoreOpBlock
	CoreOpIf
	CoreOpForIn
	CoreOpWhile
	CoreOpMatch
	CoreOpBranch
	CoreOpReturn
	CoreOpExpr
)

// CoreCallKind classifies a CoreOpCall target deterministically.
type CoreCallKind int

const (
	CoreCallUnknown CoreCallKind = iota
	CoreCallFunc
	CoreCallFlow
	CoreCallExtern
	CoreCallBuiltin
	CoreCallMethod
	CoreCallTypeParse
	CoreCallTypeWiden
	CoreCallSchemaView
)

// CoreBranch represents one guarded branch of a CoreOpIf statement.
type CoreBranch struct {
	Pos  ast.Pos
	Prep []CoreStmt
	Cond CoreAtom
	Body []CoreStmt
}

// CoreArm represents one arm of a CoreOpMatch statement.
type CoreArm struct {
	Pos      ast.Pos
	Pattern  ast.Pattern
	BindSym  int
	BindName string
	BindType *types.Type
	Body     []CoreStmt
	Result   *CoreAtom
}

// CoreStmt is a single flattened statement in Core IR.
type CoreStmt struct {
	Op                CoreOp
	Pos               ast.Pos
	Dest              string // target local or synthetic temporary name
	DestSym           int    // non-zero unique SymID for source locals
	Mutable           bool
	Text              string // operator, callee name, field/struct name, or branch kind
	CallKind          CoreCallKind
	IsFlowCall        bool
	DirectLive        bool
	ValueMode         bool
	ProvedSafe        bool
	Schema            string
	Key               string
	Origin            string
	Allow             []string
	EmitKind          ast.EmitKind
	TryKind           types.Kind
	TargetType        *types.Type
	Coercion          Coercion
	Args              []CoreAtom
	RHSPrep           []CoreStmt
	FieldNames        []string // parallel to Args for StructLit / With (excluding base at Args[0])
	Branches          []CoreBranch
	Else              []CoreStmt
	IterVar           string
	IterSym           int
	LoopPrep          []CoreStmt
	Body              []CoreStmt
	Arms              []CoreArm
	PendingTags       []string
	ConsumedTags      []string
	InvalidatedTags   []string
	WriteInvalidation *WriteInvalidation
	DeferredTarget    []DeferredTagSlot
	ClearedDeferred   []DeferredTagSlot
	TransferredTags   []DeferredTagSlot
	Type              *types.Type
	SourceStmt        ast.Stmt
	SourceExpr        ast.Expr
}

// CoreParam describes a lowered function or flow parameter.
type CoreParam struct {
	Name  string
	SymID int
	Type  *types.Type
}

// CoreFunc is the ANF-normalized representation of a checked fn or flow declaration.
type CoreFunc struct {
	Name     string
	IsFlow   bool
	Params   []CoreParam
	Return   *types.Type
	Reads    []string
	Writes   []string
	Requires []string
	Consumes []string
	Produces []string
	Body     []CoreStmt
}

// CoreProgram holds deterministically lowered CoreFuncs for every function/flow
// in a CheckedProgram.
type CoreProgram struct {
	FuncOrder []string
	Funcs     map[string]*CoreFunc
}

// CoreCollectMutatedSyms returns the set of local symbol IDs assigned anywhere in stmts.
func CoreCollectMutatedSyms(stmts []CoreStmt) map[int]bool {
	out := make(map[int]bool)
	var walk func([]CoreStmt)
	walk = func(list []CoreStmt) {
		for _, st := range list {
			if st.Op == CoreOpAssign && st.DestSym > 0 {
				out[st.DestSym] = true
			}
			walk(st.RHSPrep)
			for _, br := range st.Branches {
				walk(br.Prep)
				walk(br.Body)
			}
			walk(st.Else)
			walk(st.LoopPrep)
			walk(st.Body)
			for _, arm := range st.Arms {
				walk(arm.Body)
			}
		}
	}
	walk(stmts)
	return out
}

// CoreCollectFlowCalls walks stmts in evaluation order and returns all CoreOpCall
// statements targeting declared flows.
func CoreCollectFlowCalls(stmts []CoreStmt) []*CoreStmt {
	var out []*CoreStmt
	var walk func([]CoreStmt)
	walk = func(list []CoreStmt) {
		for i := range list {
			st := &list[i]
			walk(st.RHSPrep)
			for j := range st.Branches {
				walk(st.Branches[j].Prep)
				walk(st.Branches[j].Body)
			}
			walk(st.Else)
			walk(st.LoopPrep)
			walk(st.Body)
			for j := range st.Arms {
				walk(st.Arms[j].Body)
			}
			if st.Op == CoreOpCall && (st.CallKind == CoreCallFlow || st.IsFlowCall) {
				out = append(out, st)
			}
		}
	}
	walk(stmts)
	return out
}

// CoreContainsMatch reports whether stmts contains any CoreOpMatch statement.
func CoreContainsMatch(stmts []CoreStmt) bool {
	for i := range stmts {
		st := &stmts[i]
		if st.Op == CoreOpMatch {
			return true
		}
		if CoreContainsMatch(st.RHSPrep) || CoreContainsMatch(st.Else) || CoreContainsMatch(st.LoopPrep) || CoreContainsMatch(st.Body) {
			return true
		}
		for j := range st.Branches {
			if CoreContainsMatch(st.Branches[j].Prep) || CoreContainsMatch(st.Branches[j].Body) {
				return true
			}
		}
		for j := range st.Arms {
			if CoreContainsMatch(st.Arms[j].Body) {
				return true
			}
		}
	}
	return false
}
