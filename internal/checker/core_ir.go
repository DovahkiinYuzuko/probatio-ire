package checker

import (
	"fmt"
	"sort"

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
	Op              CoreOp
	Pos             ast.Pos
	Dest            string // target local or synthetic temporary name
	DestSym         int    // non-zero unique SymID for source locals
	Mutable         bool
	Text            string // operator, callee name, field/struct name, or branch kind
	CallKind        CoreCallKind
	IsFlowCall      bool
	DirectLive      bool
	ValueMode       bool
	ProvedSafe      bool
	Schema          string
	Key             string
	Origin          string
	Allow           []string
	EmitKind        ast.EmitKind
	TryKind         types.Kind
	TargetType      *types.Type
	Coercion        Coercion
	Args            []CoreAtom
	RHSPrep         []CoreStmt
	FieldNames      []string // parallel to Args for StructLit / With (excluding base at Args[0])
	Branches        []CoreBranch
	Else            []CoreStmt
	IterVar         string
	IterSym         int
	LoopPrep        []CoreStmt
	Body            []CoreStmt
	Arms            []CoreArm
	PendingTags     []string
	ConsumedTags    []string
	InvalidatedTags []string
	WriteInvalidation *WriteInvalidation
	DeferredTarget  []DeferredTagSlot
	ClearedDeferred []DeferredTagSlot
	TransferredTags []DeferredTagSlot
	Type            *types.Type
	SourceStmt      ast.Stmt
	SourceExpr      ast.Expr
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

type coreLowerer struct {
	cp     *CheckedProgram
	tmpSeq int
}

func (l *coreLowerer) nextTemp() string {
	l.tmpSeq++
	return fmt.Sprintf("$t%d", l.tmpSeq)
}

// BuildCoreProgram lowers every checked function and flow declaration in cp into
// a deterministic, ANF-oriented CoreProgram where nested expressions are flattened
// into atomic operands and explicit effectful steps.
func BuildCoreProgram(cp *CheckedProgram) *CoreProgram {
	out := &CoreProgram{
		Funcs: make(map[string]*CoreFunc),
	}
	if cp == nil {
		return out
	}
	order := append([]string(nil), cp.FuncOrder...)
	if len(order) == 0 && len(cp.Funcs) > 0 {
		for name := range cp.Funcs {
			order = append(order, name)
		}
		sort.Strings(order)
	}
	out.FuncOrder = order
	for _, name := range order {
		fi := cp.Funcs[name]
		if fi == nil || fi.Decl == nil {
			continue
		}
		l := &coreLowerer{cp: cp}
		cf := &CoreFunc{
			Name:     name,
			IsFlow:   fi.Decl.IsFlow,
			Return:   fi.Return,
			Reads:    append([]string(nil), fi.Reads...),
			Writes:   append([]string(nil), fi.Writes...),
			Requires: append([]string(nil), fi.Requires...),
			Consumes: append([]string(nil), fi.Consumes...),
			Produces: append([]string(nil), fi.Produces...),
		}
		for i := range fi.Decl.Params {
			p := &fi.Decl.Params[i]
			var pt *types.Type
			if i < len(fi.Params) {
				pt = fi.Params[i]
			}
			cf.Params = append(cf.Params, CoreParam{
				Name:  p.Name,
				SymID: cp.DeclSymID[p],
				Type:  pt,
			})
		}
		cf.Body = l.lowerBlock(fi.Decl.Body)
		out.Funcs[name] = cf
	}
	return out
}

func (l *coreLowerer) exprType(e ast.Expr) *types.Type {
	if l.cp == nil || e == nil {
		return nil
	}
	return l.cp.ExprTypes[e]
}

func (l *coreLowerer) exprCoercion(e ast.Expr) Coercion {
	if l.cp == nil || e == nil {
		return Coercion{}
	}
	return l.cp.Coercions[e]
}

func (l *coreLowerer) lowerBlock(b *ast.BlockStmt) []CoreStmt {
	if b == nil {
		return nil
	}
	var out []CoreStmt
	for _, st := range b.Stmts {
		out = append(out, l.lowerStmt(st)...)
	}
	return out
}

func (l *coreLowerer) lowerStmt(st ast.Stmt) []CoreStmt {
	if st == nil {
		return nil
	}
	switch x := st.(type) {
	case *ast.BlockStmt:
		return []CoreStmt{{
			Op:         CoreOpBlock,
			Pos:        x.Pos,
			Body:       l.lowerBlock(x),
			SourceStmt: x,
		}}
	case *ast.LetStmt:
		val, pre := l.lowerExpr(x.Value)
		var declSym int
		var varType *types.Type
		if l.cp != nil {
			declSym = l.cp.DeclSymID[x]
			varType = l.cp.VarTypes[x]
		}
		pre = append(pre, CoreStmt{
			Op:         CoreOpBind,
			Pos:        x.Pos,
			Dest:       x.Name,
			DestSym:    declSym,
			Mutable:    x.Mutable,
			Args:       []CoreAtom{val},
			Type:       varType,
			SourceStmt: x,
			SourceExpr: x.Value,
		})
		return pre
	case *ast.AssignStmt:
		val, pre := l.lowerExpr(x.Value)
		var assignSym int
		var cleared []DeferredTagSlot
		if l.cp != nil {
			assignSym = l.cp.AssignSymID[x]
			if len(l.cp.AssignClearedDeferred[x]) > 0 {
				cleared = append([]DeferredTagSlot(nil), l.cp.AssignClearedDeferred[x]...)
			}
		}
		pre = append(pre, CoreStmt{
			Op:              CoreOpAssign,
			Pos:             x.Pos,
			Dest:            x.Name,
			DestSym:         assignSym,
			Args:            []CoreAtom{val},
			ClearedDeferred: cleared,
			Type:            l.exprType(x.Value),
			SourceStmt:      x,
			SourceExpr:      x.Value,
		})
		return pre
	case *ast.ReturnStmt:
		if x.Value == nil {
			return []CoreStmt{{
				Op:         CoreOpReturn,
				Pos:        x.Pos,
				SourceStmt: x,
			}}
		}
		val, pre := l.lowerExpr(x.Value)
		pre = append(pre, CoreStmt{
			Op:         CoreOpReturn,
			Pos:        x.Pos,
			Args:       []CoreAtom{val},
			Type:       l.exprType(x.Value),
			SourceStmt: x,
			SourceExpr: x.Value,
		})
		return pre
	case *ast.EmitStmt:
		var pre []CoreStmt
		var args []CoreAtom
		if x.KeyExp != nil {
			ka, kp := l.lowerExpr(x.KeyExp)
			pre = append(pre, kp...)
			args = append(args, ka)
		}
		if x.Value != nil {
			va, vp := l.lowerExpr(x.Value)
			pre = append(pre, vp...)
			args = append(args, va)
		}
		var origin string
		var fieldType *types.Type
		var invTags []string
		var winv *WriteInvalidation
		if l.cp != nil {
			if ei := l.cp.EmitInfos[x]; ei != nil {
				origin = ei.Origin
				fieldType = ei.FieldType
			}
			if len(l.cp.EmitInvalidatedTags[x]) > 0 {
				invTags = append([]string(nil), l.cp.EmitInvalidatedTags[x]...)
			}
			winv = l.cp.EmitWriteInvalidations[x]
		}
		pre = append(pre, CoreStmt{
			Op:              CoreOpEmit,
			Pos:             x.Pos,
			Schema:          x.Schema,
			Key:             x.Key,
			Origin:          origin,
			EmitKind:        x.Kind,
			Args:            args,
			InvalidatedTags: invTags,
			WriteInvalidation: winv,
			Type:            fieldType,
			SourceStmt:      x,
		})
		return pre
	case *ast.IfStmt:
		branches := make([]CoreBranch, 0, len(x.Branches))
		for _, br := range x.Branches {
			cond, prep := l.lowerExpr(br.Cond)
			branches = append(branches, CoreBranch{
				Pos:  br.Pos,
				Prep: prep,
				Cond: cond,
				Body: l.lowerBlock(br.Body),
			})
		}
		return []CoreStmt{{
			Op:         CoreOpIf,
			Pos:        x.Pos,
			Branches:   branches,
			Else:       l.lowerBlock(x.Else),
			SourceStmt: x,
		}}
	case *ast.ForInStmt:
		iterAtom, pre := l.lowerExpr(x.Iter)
		var iterSym int
		var varType *types.Type
		if l.cp != nil {
			iterSym = l.cp.DeclSymID[x]
			varType = l.cp.VarTypes[x]
		}
		pre = append(pre, CoreStmt{
			Op:         CoreOpForIn,
			Pos:        x.Pos,
			IterVar:    x.Var,
			IterSym:    iterSym,
			Args:       []CoreAtom{iterAtom},
			Body:       l.lowerBlock(x.Body),
			Type:       varType,
			SourceStmt: x,
		})
		return pre
	case *ast.WhileStmt:
		cond, prep := l.lowerExpr(x.Cond)
		return []CoreStmt{{
			Op:         CoreOpWhile,
			Pos:        x.Pos,
			LoopPrep:   prep,
			Args:       []CoreAtom{cond},
			Body:       l.lowerBlock(x.Body),
			SourceStmt: x,
		}}
	case *ast.BranchStmt:
		return []CoreStmt{{
			Op:         CoreOpBranch,
			Pos:        x.Pos,
			Text:       x.Kind,
			SourceStmt: x,
		}}
	case *ast.ExprStmt:
		if m, ok := x.Expr.(*ast.MatchExpr); ok {
			bind := false
			if l.cp != nil {
				if vm, known := l.cp.MatchValueMode[m]; known {
					bind = vm
				}
			}
			atom, stmts := l.lowerMatch(m, x, bind)
			if bind && atom.Kind == CoreAtomTemp {
				stmts = append(stmts, CoreStmt{
					Op:         CoreOpExpr,
					Pos:        x.Pos,
					Args:       []CoreAtom{atom},
					Type:       l.exprType(x.Expr),
					SourceStmt: x,
					SourceExpr: x.Expr,
				})
			}
			return stmts
		}
		atom, pre := l.lowerExpr(x.Expr)
		if len(pre) == 0 || atom.Kind != CoreAtomTemp {
			pre = append(pre, CoreStmt{
				Op:         CoreOpExpr,
				Pos:        x.Pos,
				Args:       []CoreAtom{atom},
				Type:       l.exprType(x.Expr),
				SourceStmt: x,
				SourceExpr: x.Expr,
			})
		}
		return pre
	}
	return nil
}

func (l *coreLowerer) lowerMatch(m *ast.MatchExpr, srcStmt ast.Stmt, bindResult bool) (CoreAtom, []CoreStmt) {
	subj, pre := l.lowerExpr(m.Subject)
	hasOkArm := false
	for i := range m.Arms {
		if m.Arms[i].Pattern.Kind == ast.PatOk {
			hasOkArm = true
			break
		}
	}
	if hasOkArm {
		if _, isCall := m.Subject.(*ast.CallExpr); isCall && len(pre) > 0 {
			last := &pre[len(pre)-1]
			if last.Op == CoreOpCall && last.SourceExpr == m.Subject {
				last.DirectLive = true
			}
		}
	}
	arms := make([]CoreArm, 0, len(m.Arms))
	for i := range m.Arms {
		arm := &m.Arms[i]
		var bindSym int
		var bindType *types.Type
		if l.cp != nil {
			bindSym = l.cp.DeclSymID[arm]
			bindType = l.cp.VarTypes[arm]
		}
		ca := CoreArm{
			Pos:      arm.Pos,
			Pattern:  arm.Pattern,
			BindSym:  bindSym,
			BindName: arm.Pattern.Bind,
			BindType: bindType,
		}
		if arm.Body != nil {
			ca.Body = l.lowerBlock(arm.Body)
		} else if arm.Expr != nil {
			ra, rp := l.lowerExpr(arm.Expr)
			ca.Body = rp
			if bindResult {
				rCopy := ra
				ca.Result = &rCopy
			} else if len(rp) == 0 || ra.Kind != CoreAtomTemp {
				ca.Body = append(ca.Body, CoreStmt{
					Op:         CoreOpExpr,
					Pos:        arm.Expr.GetPos(),
					Args:       []CoreAtom{ra},
					Type:       l.exprType(arm.Expr),
					SourceExpr: arm.Expr,
				})
			}
		}
		arms = append(arms, ca)
	}
	var transferred []DeferredTagSlot
	if l.cp != nil && len(l.cp.MatchTransferredTags[m]) > 0 {
		transferred = append([]DeferredTagSlot(nil), l.cp.MatchTransferredTags[m]...)
	}
	coerc := l.exprCoercion(m)
	st := CoreStmt{
		Op:              CoreOpMatch,
		Pos:             m.Pos,
		ValueMode:       bindResult,
		Coercion:        coerc,
		Args:            []CoreAtom{subj},
		Arms:            arms,
		TransferredTags: transferred,
		Type:            l.exprType(m),
		SourceStmt:      srcStmt,
		SourceExpr:      m,
	}
	if bindResult {
		tmp := l.nextTemp()
		st.Dest = tmp
		pre = append(pre, st)
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: st.Type, Pos: m.Pos, SourceExpr: m}, pre
	}
	pre = append(pre, st)
	return CoreAtom{Kind: CoreAtomUnit, Type: types.TUnit, Pos: m.Pos, SourceExpr: m}, pre
}

func (l *coreLowerer) lowerExpr(e ast.Expr) (CoreAtom, []CoreStmt) {
	if e == nil {
		return CoreAtom{Kind: CoreAtomUnit, Type: types.TUnit}, nil
	}
	et := l.exprType(e)
	coerc := l.exprCoercion(e)
	pos := e.GetPos()
	switch x := e.(type) {
	case *ast.LitExpr:
		return CoreAtom{Kind: CoreAtomLit, Lit: x.Lit, Type: et, Pos: pos, Coercion: coerc, SourceExpr: x}, nil
	case *ast.IdentExpr:
		if x.Name == "Unit" {
			return CoreAtom{Kind: CoreAtomUnit, Name: "Unit", Type: types.TUnit, Pos: pos, Coercion: coerc, SourceExpr: x}, nil
		}
		var narrowed *types.Type
		if l.cp != nil {
			narrowed = l.cp.NarrowedIdents[x]
			if sid, ok := l.cp.IdentSymID[x]; ok && sid > 0 {
				return CoreAtom{Kind: CoreAtomSym, Name: x.Name, SymID: sid, Type: et, Pos: pos, Coercion: coerc, NarrowedType: narrowed, SourceExpr: x}, nil
			}
			if ci, ok := l.cp.Consts[x.Name]; ok && ci != nil {
				return CoreAtom{Kind: CoreAtomConst, Name: x.Name, Const: ci.Value, Type: ci.Type, Pos: pos, Coercion: coerc, SourceExpr: x}, nil
			}
		}
		return CoreAtom{Kind: CoreAtomGlobal, Name: x.Name, Type: et, Pos: pos, Coercion: coerc, NarrowedType: narrowed, SourceExpr: x}, nil
	case *ast.UnaryExpr:
		arg, pre := l.lowerExpr(x.X)
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpUnary,
			Pos:        pos,
			Dest:       tmp,
			Text:       x.Op,
			Coercion:   coerc,
			Args:       []CoreAtom{arg},
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.BinaryExpr:
		if x.Op == "&&" || x.Op == "||" {
			la, pre := l.lowerExpr(x.X)
			ra, rpre := l.lowerExpr(x.Y)
			tmp := l.nextTemp()
			pre = append(pre, CoreStmt{
				Op:         CoreOpShortCircuit,
				Pos:        pos,
				Dest:       tmp,
				Text:       x.Op,
				Coercion:   coerc,
				Args:       []CoreAtom{la, ra},
				RHSPrep:    rpre,
				Type:       et,
				SourceExpr: x,
			})
			return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
		}
		la, pre := l.lowerExpr(x.X)
		ra, rpre := l.lowerExpr(x.Y)
		pre = append(pre, rpre...)
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpBinary,
			Pos:        pos,
			Dest:       tmp,
			Text:       x.Op,
			Coercion:   coerc,
			Args:       []CoreAtom{la, ra},
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.TryExpr:
		inner, pre := l.lowerExpr(x.X)
		var tryKind types.Kind
		var transferred []DeferredTagSlot
		if l.cp != nil {
			tryKind = l.cp.TryKinds[x]
			if len(l.cp.TryTransferredTags[x]) > 0 {
				transferred = append([]DeferredTagSlot(nil), l.cp.TryTransferredTags[x]...)
			}
		}
		if tryKind == types.KResult {
			if _, isCall := x.X.(*ast.CallExpr); isCall && len(pre) > 0 {
				last := &pre[len(pre)-1]
				if last.Op == CoreOpCall && last.SourceExpr == x.X {
					last.DirectLive = true
				}
			}
		}
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:              CoreOpTry,
			Pos:             pos,
			Dest:            tmp,
			TryKind:         tryKind,
			Coercion:        coerc,
			Args:            []CoreAtom{inner},
			TransferredTags: transferred,
			Type:            et,
			SourceExpr:      x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.CallExpr:
		if l.cp != nil {
			if sr, ok := l.cp.SchemaReads[x]; ok && sr != nil {
				tmp := l.nextTemp()
				readAtom := CoreAtom{
					Kind:       CoreAtomSchemaRead,
					Schema:     sr.Schema,
					Key:        sr.Key,
					Type:       et,
					Pos:        pos,
					SourceExpr: x,
				}
				stmt := CoreStmt{
					Op:         CoreOpSchemaRead,
					Pos:        pos,
					Dest:       tmp,
					Schema:     sr.Schema,
					Key:        sr.Key,
					Origin:     sr.Origin,
					Coercion:   coerc,
					Args:       []CoreAtom{readAtom},
					Type:       et,
					SourceExpr: x,
				}
				return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, []CoreStmt{stmt}
			}
			if nt, ok := l.cp.TypeParses[x]; ok && nt != nil {
				var pre []CoreStmt
				args := make([]CoreAtom, 0, len(x.Args))
				for _, a := range x.Args {
					aa, apre := l.lowerExpr(a)
					pre = append(pre, apre...)
					args = append(args, aa)
				}
				tmp := l.nextTemp()
				pre = append(pre, CoreStmt{
					Op:         CoreOpCall,
					Pos:        pos,
					Dest:       tmp,
					Text:       nt.Name,
					CallKind:   CoreCallTypeParse,
					TargetType: nt,
					Coercion:   coerc,
					Args:       args,
					Type:       et,
					SourceExpr: x,
				})
				return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
			}
			if sv, ok := l.cp.SchemaViews[x]; ok && sv != nil {
				var pre []CoreStmt
				args := make([]CoreAtom, 0, len(x.Args))
				for _, a := range x.Args {
					aa, apre := l.lowerExpr(a)
					pre = append(pre, apre...)
					args = append(args, aa)
				}
				tmp := l.nextTemp()
				pre = append(pre, CoreStmt{
					Op:         CoreOpCall,
					Pos:        pos,
					Dest:       tmp,
					Text:       "view",
					CallKind:   CoreCallSchemaView,
					Schema:     sv.Schema,
					Allow:      append([]string(nil), sv.Allow...),
					Origin:     sv.Origin,
					Coercion:   coerc,
					Args:       args,
					Type:       et,
					SourceExpr: x,
				})
				return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
			}
		}
		var pre []CoreStmt
		if fe, ok := x.Fun.(*ast.FieldExpr); ok {
			recv, rpre := l.lowerExpr(fe.X)
			pre = append(pre, rpre...)
			args := make([]CoreAtom, 0, len(x.Args)+1)
			args = append(args, recv)
			for _, a := range x.Args {
				aa, apre := l.lowerExpr(a)
				pre = append(pre, apre...)
				args = append(args, aa)
			}
			tmp := l.nextTemp()
			pre = append(pre, CoreStmt{
				Op:         CoreOpCall,
				Pos:        pos,
				Dest:       tmp,
				Text:       fe.Field,
				CallKind:   CoreCallMethod,
				Coercion:   coerc,
				Args:       args,
				Type:       et,
				SourceExpr: x,
			})
			return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
		}
		calleeName := ""
		callKind := CoreCallUnknown
		isFlow := false
		if id, ok := x.Fun.(*ast.IdentExpr); ok {
			calleeName = id.Name
			switch {
			case isBuiltinValueName(id.Name):
				callKind = CoreCallBuiltin
			case l.cp != nil && l.cp.Externs[id.Name] != nil:
				callKind = CoreCallExtern
			case l.cp != nil && l.cp.Funcs[id.Name] != nil:
				fi := l.cp.Funcs[id.Name]
				if fi.Decl != nil && fi.Decl.IsFlow {
					callKind = CoreCallFlow
					isFlow = true
				} else {
					callKind = CoreCallFunc
				}
			}
		}
		args := make([]CoreAtom, 0, len(x.Args))
		for _, a := range x.Args {
			aa, apre := l.lowerExpr(a)
			pre = append(pre, apre...)
			args = append(args, aa)
		}
		tmp := l.nextTemp()
		stmt := CoreStmt{
			Op:         CoreOpCall,
			Pos:        pos,
			Dest:       tmp,
			Text:       calleeName,
			CallKind:   callKind,
			IsFlowCall: isFlow,
			Coercion:   coerc,
			Args:       args,
			Type:       et,
			SourceExpr: x,
		}
		if l.cp != nil {
			if len(l.cp.PendingTags[x]) > 0 {
				stmt.PendingTags = append([]string(nil), l.cp.PendingTags[x]...)
			}
			if len(l.cp.CallConsumedTags[x]) > 0 {
				stmt.ConsumedTags = append([]string(nil), l.cp.CallConsumedTags[x]...)
			}
			if len(l.cp.CallInvalidatedTags[x]) > 0 {
				stmt.InvalidatedTags = append([]string(nil), l.cp.CallInvalidatedTags[x]...)
			}
			stmt.WriteInvalidation = l.cp.CallWriteInvalidations[x]
			if len(l.cp.CallDeferredTarget[x]) > 0 {
				stmt.DeferredTarget = append([]DeferredTagSlot(nil), l.cp.CallDeferredTarget[x]...)
			}
			if len(l.cp.CallClearedDeferred[x]) > 0 {
				stmt.ClearedDeferred = append([]DeferredTagSlot(nil), l.cp.CallClearedDeferred[x]...)
			}
		}
		pre = append(pre, stmt)
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.FieldExpr:
		recv, pre := l.lowerExpr(x.X)
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpField,
			Pos:        pos,
			Dest:       tmp,
			Text:       x.Field,
			Coercion:   coerc,
			Args:       []CoreAtom{recv},
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.StructLitExpr:
		var pre []CoreStmt
		args := make([]CoreAtom, 0, len(x.Fields))
		names := make([]string, 0, len(x.Fields))
		for _, f := range x.Fields {
			fa, fpre := l.lowerExpr(f.Value)
			pre = append(pre, fpre...)
			args = append(args, fa)
			names = append(names, f.Name)
		}
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpStructLit,
			Pos:        pos,
			Dest:       tmp,
			Text:       x.Name,
			Coercion:   coerc,
			Args:       args,
			FieldNames: names,
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.WithExpr:
		base, pre := l.lowerExpr(x.Base)
		args := make([]CoreAtom, 0, len(x.Updates)+1)
		args = append(args, base)
		names := make([]string, 0, len(x.Updates))
		for _, u := range x.Updates {
			ua, upre := l.lowerExpr(u.Value)
			pre = append(pre, upre...)
			args = append(args, ua)
			names = append(names, u.Name)
		}
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpWith,
			Pos:        pos,
			Dest:       tmp,
			Coercion:   coerc,
			Args:       args,
			FieldNames: names,
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.ListLitExpr:
		var pre []CoreStmt
		args := make([]CoreAtom, 0, len(x.Elems))
		for _, el := range x.Elems {
			ea, epre := l.lowerExpr(el)
			pre = append(pre, epre...)
			args = append(args, ea)
		}
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpListLit,
			Pos:        pos,
			Dest:       tmp,
			Coercion:   coerc,
			Args:       args,
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.MapLitExpr:
		var pre []CoreStmt
		args := make([]CoreAtom, 0, len(x.Entries)*2)
		for _, en := range x.Entries {
			ka, kpre := l.lowerExpr(en.Key)
			pre = append(pre, kpre...)
			va, vpre := l.lowerExpr(en.Value)
			pre = append(pre, vpre...)
			args = append(args, ka, va)
		}
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpMapLit,
			Pos:        pos,
			Dest:       tmp,
			Coercion:   coerc,
			Args:       args,
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.InterpExpr:
		var pre []CoreStmt
		var args []CoreAtom
		for _, p := range x.Parts {
			if p.IsExpr {
				pa, ppre := l.lowerExpr(p.Expr)
				pre = append(pre, ppre...)
				args = append(args, pa)
			} else {
				args = append(args, CoreAtom{
					Kind: CoreAtomLit,
					Lit:  ast.Literal{Kind: ast.LitString, Str: p.Text},
					Type: types.TString,
				})
			}
		}
		tmp := l.nextTemp()
		pre = append(pre, CoreStmt{
			Op:         CoreOpInterp,
			Pos:        pos,
			Dest:       tmp,
			Coercion:   coerc,
			Args:       args,
			Type:       et,
			SourceExpr: x,
		})
		return CoreAtom{Kind: CoreAtomTemp, Name: tmp, Type: et, Pos: pos, SourceExpr: x}, pre
	case *ast.MatchExpr:
		bind := true
		if l.cp != nil {
			if vm, known := l.cp.MatchValueMode[x]; known {
				bind = vm
			} else if et != nil && et.Kind == types.KUnit {
				bind = false
			}
		} else if et != nil && et.Kind == types.KUnit {
			bind = false
		}
		return l.lowerMatch(x, nil, bind)
	}
	return CoreAtom{Kind: CoreAtomUnit, Type: et, Pos: pos, Coercion: coerc, SourceExpr: e}, nil
}

func joinDot(parts []string) string {
	if len(parts) == 0 {
		return ""
	}
	n := len(parts) - 1
	for _, p := range parts {
		n += len(p)
	}
	buf := make([]byte, 0, n)
	for i, p := range parts {
		if i > 0 {
			buf = append(buf, '.')
		}
		buf = append(buf, p...)
	}
	return string(buf)
}

// CollectFlowCallsInExpr walks every subexpression (and embedded match arm block)
// reachable from e in strict left-to-right evaluation order (callee, arguments left
// to right, then the call itself) and returns all calls targeting declared flows.
func CollectFlowCallsInExpr(cp *CheckedProgram, e ast.Expr) []*ast.CallExpr {
	if cp == nil || e == nil {
		return nil
	}
	var out []*ast.CallExpr
	var walkExpr func(ast.Expr)
	var walkBlock func(*ast.BlockStmt)
	var walkStmt func(ast.Stmt)

	walkExpr = func(expr ast.Expr) {
		if expr == nil {
			return
		}
		switch x := expr.(type) {
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
			}
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.TryExpr:
			walkExpr(x.X)
		case *ast.CallExpr:
			walkExpr(x.Fun)
			for _, arg := range x.Args {
				walkExpr(arg)
			}
			if id, ok := x.Fun.(*ast.IdentExpr); ok {
				if fi, exists := cp.Funcs[id.Name]; exists && fi != nil && fi.Decl != nil && fi.Decl.IsFlow {
					out = append(out, x)
				}
			}
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ast.WithExpr:
			walkExpr(x.Base)
			for _, u := range x.Updates {
				walkExpr(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkExpr(en.Key)
				walkExpr(en.Value)
			}
		case *ast.MatchExpr:
			walkExpr(x.Subject)
			for i := range x.Arms {
				if x.Arms[i].Body != nil {
					walkBlock(x.Arms[i].Body)
				}
				walkExpr(x.Arms[i].Expr)
			}
		}
	}
	walkStmt = func(st ast.Stmt) {
		if st == nil {
			return
		}
		switch x := st.(type) {
		case *ast.BlockStmt:
			walkBlock(x)
		case *ast.LetStmt:
			walkExpr(x.Value)
		case *ast.AssignStmt:
			walkExpr(x.Value)
		case *ast.ReturnStmt:
			walkExpr(x.Value)
		case *ast.EmitStmt:
			walkExpr(x.KeyExp)
			walkExpr(x.Value)
		case *ast.IfStmt:
			for _, br := range x.Branches {
				walkExpr(br.Cond)
				walkBlock(br.Body)
			}
			walkBlock(x.Else)
		case *ast.ForInStmt:
			walkExpr(x.Iter)
			walkBlock(x.Body)
		case *ast.WhileStmt:
			walkExpr(x.Cond)
			walkBlock(x.Body)
		case *ast.ExprStmt:
			walkExpr(x.Expr)
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil {
			return
		}
		for _, st := range b.Stmts {
			walkStmt(st)
		}
	}

	walkExpr(e)
	return out
}

// ExprMutatedSyms returns the set of local symbol IDs (from cp.AssignSymID) assigned
// inside any nested block or match arm reachable from e.
func ExprMutatedSyms(cp *CheckedProgram, e ast.Expr) map[int]bool {
	out := make(map[int]bool)
	if cp == nil || e == nil {
		return out
	}
	collectMutatedSymsExpr(cp, e, out)
	return out
}

// BlockMutatedSyms returns the set of local symbol IDs (from cp.AssignSymID) assigned
// anywhere in b, including nested statements and expressions such as embedded MatchExpr arms.
func BlockMutatedSyms(cp *CheckedProgram, b *ast.BlockStmt) map[int]bool {
	out := make(map[int]bool)
	if cp == nil || b == nil {
		return out
	}
	collectMutatedSymsBlock(cp, b, out)
	return out
}

func collectMutatedSymsExpr(cp *CheckedProgram, e ast.Expr, out map[int]bool) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *ast.InterpExpr:
		for _, p := range x.Parts {
			if p.IsExpr {
				collectMutatedSymsExpr(cp, p.Expr, out)
			}
		}
	case *ast.UnaryExpr:
		collectMutatedSymsExpr(cp, x.X, out)
	case *ast.BinaryExpr:
		collectMutatedSymsExpr(cp, x.X, out)
		collectMutatedSymsExpr(cp, x.Y, out)
	case *ast.TryExpr:
		collectMutatedSymsExpr(cp, x.X, out)
	case *ast.CallExpr:
		collectMutatedSymsExpr(cp, x.Fun, out)
		for _, arg := range x.Args {
			collectMutatedSymsExpr(cp, arg, out)
		}
	case *ast.FieldExpr:
		collectMutatedSymsExpr(cp, x.X, out)
	case *ast.StructLitExpr:
		for _, f := range x.Fields {
			collectMutatedSymsExpr(cp, f.Value, out)
		}
	case *ast.WithExpr:
		collectMutatedSymsExpr(cp, x.Base, out)
		for _, u := range x.Updates {
			collectMutatedSymsExpr(cp, u.Value, out)
		}
	case *ast.ListLitExpr:
		for _, el := range x.Elems {
			collectMutatedSymsExpr(cp, el, out)
		}
	case *ast.MapLitExpr:
		for _, en := range x.Entries {
			collectMutatedSymsExpr(cp, en.Key, out)
			collectMutatedSymsExpr(cp, en.Value, out)
		}
	case *ast.MatchExpr:
		collectMutatedSymsExpr(cp, x.Subject, out)
		for i := range x.Arms {
			if x.Arms[i].Body != nil {
				collectMutatedSymsBlock(cp, x.Arms[i].Body, out)
			}
			collectMutatedSymsExpr(cp, x.Arms[i].Expr, out)
		}
	}
}

func collectMutatedSymsBlock(cp *CheckedProgram, b *ast.BlockStmt, out map[int]bool) {
	if b == nil {
		return
	}
	for _, st := range b.Stmts {
		switch x := st.(type) {
		case *ast.BlockStmt:
			collectMutatedSymsBlock(cp, x, out)
		case *ast.LetStmt:
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.AssignStmt:
			if sid, ok := cp.AssignSymID[x]; ok && sid > 0 {
				out[sid] = true
			}
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.ReturnStmt:
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.EmitStmt:
			collectMutatedSymsExpr(cp, x.KeyExp, out)
			collectMutatedSymsExpr(cp, x.Value, out)
		case *ast.IfStmt:
			for _, br := range x.Branches {
				collectMutatedSymsExpr(cp, br.Cond, out)
				collectMutatedSymsBlock(cp, br.Body, out)
			}
			collectMutatedSymsBlock(cp, x.Else, out)
		case *ast.ForInStmt:
			collectMutatedSymsExpr(cp, x.Iter, out)
			collectMutatedSymsBlock(cp, x.Body, out)
		case *ast.WhileStmt:
			collectMutatedSymsExpr(cp, x.Cond, out)
			collectMutatedSymsBlock(cp, x.Body, out)
		case *ast.ExprStmt:
			collectMutatedSymsExpr(cp, x.Expr, out)
		}
	}
}

// IsStmtModeUnitMatch reports whether e is a Unit-typed statement-mode match
// expression (containing block arms or expression arms with nested local mutations).
func IsStmtModeUnitMatch(cp *CheckedProgram, e ast.Expr) bool {
	m, ok := e.(*ast.MatchExpr)
	if !ok || m == nil {
		return false
	}
	hasBlock := false
	hasMutExpr := false
	for i := range m.Arms {
		if m.Arms[i].Body != nil {
			hasBlock = true
		} else if m.Arms[i].Expr != nil {
			if len(ExprMutatedSyms(cp, m.Arms[i].Expr)) > 0 || IsStmtModeUnitMatch(cp, m.Arms[i].Expr) {
				hasMutExpr = true
			}
		}
	}
	if !hasBlock && !hasMutExpr {
		return false
	}
	if cp != nil {
		if vm, known := cp.MatchValueMode[m]; known {
			return !vm
		}
		if t := cp.ExprTypes[m]; t != nil && t.Kind != types.KUnit && t.Kind != types.KInvalid {
			return false
		}
	}
	return true
}

func exprRefsAnySym(cp *CheckedProgram, e ast.Expr, syms map[int]bool) bool {
	if cp == nil || e == nil || len(syms) == 0 {
		return false
	}
	found := false
	var walkExpr func(ast.Expr)
	var walkBlock func(*ast.BlockStmt)
	walkExpr = func(expr ast.Expr) {
		if expr == nil || found {
			return
		}
		switch x := expr.(type) {
		case *ast.IdentExpr:
			if sid, ok := cp.IdentSymID[x]; ok && syms[sid] {
				found = true
			}
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walkExpr(p.Expr)
				}
			}
		case *ast.UnaryExpr:
			walkExpr(x.X)
		case *ast.BinaryExpr:
			walkExpr(x.X)
			walkExpr(x.Y)
		case *ast.TryExpr:
			walkExpr(x.X)
		case *ast.CallExpr:
			walkExpr(x.Fun)
			for _, a := range x.Args {
				walkExpr(a)
			}
		case *ast.FieldExpr:
			walkExpr(x.X)
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walkExpr(f.Value)
			}
		case *ast.WithExpr:
			walkExpr(x.Base)
			for _, u := range x.Updates {
				walkExpr(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walkExpr(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walkExpr(en.Key)
				walkExpr(en.Value)
			}
		case *ast.MatchExpr:
			walkExpr(x.Subject)
			for i := range x.Arms {
				walkBlock(x.Arms[i].Body)
				walkExpr(x.Arms[i].Expr)
			}
		}
	}
	walkBlock = func(b *ast.BlockStmt) {
		if b == nil || found {
			return
		}
		for _, st := range b.Stmts {
			if found {
				return
			}
			switch x := st.(type) {
			case *ast.BlockStmt:
				walkBlock(x)
			case *ast.LetStmt:
				walkExpr(x.Value)
			case *ast.AssignStmt:
				walkExpr(x.Value)
			case *ast.ReturnStmt:
				walkExpr(x.Value)
			case *ast.EmitStmt:
				walkExpr(x.KeyExp)
				walkExpr(x.Value)
			case *ast.IfStmt:
				for _, br := range x.Branches {
					walkExpr(br.Cond)
					walkBlock(br.Body)
				}
				walkBlock(x.Else)
			case *ast.ForInStmt:
				walkExpr(x.Iter)
				walkBlock(x.Body)
			case *ast.WhileStmt:
				walkExpr(x.Cond)
				walkBlock(x.Body)
			case *ast.ExprStmt:
				walkExpr(x.Expr)
			}
		}
	}
	walkExpr(e)
	return found
}

// ValidateCoreProgram checks structural invariants of prog and returns a list of
// human-readable violation messages (empty when valid).
func ValidateCoreProgram(cp *CheckedProgram, prog *CoreProgram) []string {
	var errs []string
	if prog == nil {
		return []string{"CoreProgram is nil"}
	}
	if len(prog.FuncOrder) != len(prog.Funcs) {
		errs = append(errs, fmt.Sprintf("FuncOrder length (%d) != Funcs length (%d)", len(prog.FuncOrder), len(prog.Funcs)))
	}
	seenOrder := make(map[string]bool, len(prog.FuncOrder))
	for _, fn := range prog.FuncOrder {
		if seenOrder[fn] {
			errs = append(errs, fmt.Sprintf("duplicate function %q in FuncOrder", fn))
			continue
		}
		seenOrder[fn] = true
		if prog.Funcs[fn] == nil {
			errs = append(errs, fmt.Sprintf("function %q in FuncOrder is missing from Funcs", fn))
		}
	}
	for fn := range prog.Funcs {
		if !seenOrder[fn] {
			errs = append(errs, fmt.Sprintf("function %q in Funcs is missing from FuncOrder", fn))
		}
	}
	_ = cp

	cloneTemps := func(src map[string]bool) map[string]bool {
		dst := make(map[string]bool, len(src))
		for k, v := range src {
			dst[k] = v
		}
		return dst
	}

	var validateStmts func(fnName string, stmts []CoreStmt, temps map[string]bool)
	checkAtom := func(fnName string, st CoreStmt, a CoreAtom, temps map[string]bool) {
		if a.Kind == CoreAtomTemp {
			if a.Name == "" || !temps[a.Name] {
				errs = append(errs, fmt.Sprintf("%s: temp %q used before definition in op %d", fnName, a.Name, st.Op))
			}
			if a.Coercion.Kind != CoerceNone {
				errs = append(errs, fmt.Sprintf("%s: CoreAtomTemp %q must not carry Coercion (belongs on defining CoreStmt)", fnName, a.Name))
			}
		}
	}

	validateStmts = func(fnName string, stmts []CoreStmt, temps map[string]bool) {
		for _, st := range stmts {
			switch st.Op {
			case CoreOpShortCircuit:
				if len(st.Args) >= 1 {
					checkAtom(fnName, st, st.Args[0], temps)
				}
			case CoreOpWhile:
				// Condition atom is evaluated after LoopPrep; checked inside the CoreOpWhile case below.
			default:
				for _, a := range st.Args {
					checkAtom(fnName, st, a, temps)
				}
			}
			switch st.Op {
			case CoreOpBinary:
				if st.Text == "&&" || st.Text == "||" {
					errs = append(errs, fmt.Sprintf("%s: CoreOpBinary must not contain short-circuit operator %q", fnName, st.Text))
				}
				if len(st.Args) != 2 {
					errs = append(errs, fmt.Sprintf("%s: CoreOpBinary %q expects 2 args, got %d", fnName, st.Text, len(st.Args)))
				}
			case CoreOpShortCircuit:
				if st.Text != "&&" && st.Text != "||" {
					errs = append(errs, fmt.Sprintf("%s: CoreOpShortCircuit has invalid operator %q", fnName, st.Text))
				}
				if len(st.Args) != 2 {
					errs = append(errs, fmt.Sprintf("%s: CoreOpShortCircuit expects 2 args, got %d", fnName, len(st.Args)))
				}
				rhsTemps := cloneTemps(temps)
				validateStmts(fnName, st.RHSPrep, rhsTemps)
				if len(st.Args) == 2 {
					checkAtom(fnName, st, st.Args[1], rhsTemps)
				}
			case CoreOpCall:
				if st.CallKind == CoreCallMethod {
					if len(st.Args) < 1 {
						errs = append(errs, fmt.Sprintf("%s: CoreCallMethod %q missing receiver arg", fnName, st.Text))
					} else if st.Args[0].Kind == CoreAtomUnit {
						errs = append(errs, fmt.Sprintf("%s: CoreCallMethod %q has Unit receiver", fnName, st.Text))
					}
				}
			case CoreOpSchemaRead:
				if st.Schema == "" || st.Key == "" {
					errs = append(errs, fmt.Sprintf("%s: CoreOpSchemaRead missing Schema or Key", fnName))
				}
			case CoreOpEmit:
				switch st.EmitKind {
				case ast.EmitSet:
					if len(st.Args) != 1 {
						errs = append(errs, fmt.Sprintf("%s: EmitSet expects 1 arg, got %d", fnName, len(st.Args)))
					}
				case ast.EmitSetDynamic:
					if len(st.Args) != 2 {
						errs = append(errs, fmt.Sprintf("%s: EmitSetDynamic expects 2 args, got %d", fnName, len(st.Args)))
					}
				case ast.EmitDeleteDynamic:
					if len(st.Args) != 1 {
						errs = append(errs, fmt.Sprintf("%s: EmitDeleteDynamic expects 1 arg, got %d", fnName, len(st.Args)))
					}
				}
			case CoreOpTry:
				if len(st.Args) != 1 {
					errs = append(errs, fmt.Sprintf("%s: CoreOpTry expects 1 arg, got %d", fnName, len(st.Args)))
				}
			case CoreOpBlock:
				validateStmts(fnName, st.Body, cloneTemps(temps))
			case CoreOpIf:
				for _, br := range st.Branches {
					brTemps := cloneTemps(temps)
					validateStmts(fnName, br.Prep, brTemps)
					checkAtom(fnName, st, br.Cond, brTemps)
					validateStmts(fnName, br.Body, cloneTemps(brTemps))
				}
				validateStmts(fnName, st.Else, cloneTemps(temps))
			case CoreOpWhile:
				loopTemps := cloneTemps(temps)
				validateStmts(fnName, st.LoopPrep, loopTemps)
				if len(st.Args) == 1 {
					checkAtom(fnName, st, st.Args[0], loopTemps)
				}
				validateStmts(fnName, st.Body, cloneTemps(loopTemps))
			case CoreOpForIn:
				validateStmts(fnName, st.Body, cloneTemps(temps))
			case CoreOpMatch:
				if st.ValueMode && st.Dest == "" {
					errs = append(errs, fmt.Sprintf("%s: value-mode CoreOpMatch missing Dest", fnName))
				}
				for _, arm := range st.Arms {
					armTemps := cloneTemps(temps)
					validateStmts(fnName, arm.Body, armTemps)
					if arm.Result != nil {
						checkAtom(fnName, st, *arm.Result, armTemps)
					}
				}
			}
			// Wait: for CoreOpShortCircuit, Args[1] is evaluated AFTER RHSPrep, so the initial
			// Args check above should skip Args[1] on CoreOpShortCircuit; instead we already checked
			// Args[1] against rhsTemps inside the CoreOpShortCircuit case.
			if st.Dest != "" && st.Op != CoreOpBind && st.Op != CoreOpAssign {
				temps[st.Dest] = true
			}
		}
	}

	for _, fnName := range prog.FuncOrder {
		cf := prog.Funcs[fnName]
		if cf == nil {
			continue
		}
		validateStmts(fnName, cf.Body, make(map[string]bool))
	}
	return errs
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
