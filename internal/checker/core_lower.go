package checker

import (
	"fmt"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/types"
	"sort"
)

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
		if cf := lowerSingleCoreFunc(cp, name, cp.Funcs[name]); cf != nil {
			out.Funcs[name] = cf
		}
	}
	return out
}

func lowerSingleCoreFunc(cp *CheckedProgram, name string, fi *FuncInfo) *CoreFunc {
	if fi == nil || fi.Decl == nil {
		return nil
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
	return cf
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
			Op:                CoreOpEmit,
			Pos:               x.Pos,
			Schema:            x.Schema,
			Key:               x.Key,
			Origin:            origin,
			EmitKind:          x.Kind,
			Args:              args,
			InvalidatedTags:   invTags,
			WriteInvalidation: winv,
			Type:              fieldType,
			SourceStmt:        x,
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
			if wi, ok := l.cp.TypeWidens[x]; ok && wi != nil && wi.To != nil {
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
					Text:       wi.To.Name,
					CallKind:   CoreCallTypeWiden,
					TargetType: wi.To,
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
