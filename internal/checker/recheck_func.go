package checker

import (
	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/interval"
	"probatio-ire/internal/types"
)

// RecheckFunc re-typechecks, lowers to Core IR, and runs interval analysis for
// a single function or flow fnName against base's already-resolved declaration
// tables. It never mutates base and produces an independent CheckedProgram
// suitable for downstream tag-proof verification of fnName.
func RecheckFunc(base *CheckedProgram, fnName string) (*CheckedProgram, []diag.Diagnostic) {
	if base == nil {
		return nil, nil
	}
	fi := base.Funcs[fnName]
	if fi == nil || fi.Decl == nil {
		return nil, nil
	}

	cp := &CheckedProgram{
		Program:                base.Program,
		Types:                  base.Types,
		TypeOrder:              base.TypeOrder,
		AcceptCounts:           base.AcceptCounts,
		RejectCounts:           base.RejectCounts,
		Structs:                base.Structs,
		StructOrder:            base.StructOrder,
		Opaques:                base.Opaques,
		OpaqueOrder:            base.OpaqueOrder,
		OpaqueFromStdlib:       base.OpaqueFromStdlib,
		Schemas:                base.Schemas,
		SchemaOrder:            base.SchemaOrder,
		Tags:                   base.Tags,
		TagParams:              base.TagParams,
		TagParamNames:          base.TagParamNames,
		TagParamTypes:          base.TagParamTypes,
		TagDecls:               base.TagDecls,
		TagProves:              base.TagProves,
		TagProvesText:          base.TagProvesText,
		TagProvesReads:         base.TagProvesReads,
		TagParents:             base.TagParents,
		TagDescendants:         base.TagDescendants,
		TagOrder:               base.TagOrder,
		Terminals:              base.Terminals,
		Invariants:             base.Invariants,
		InvariantOrder:         base.InvariantOrder,
		Consts:                 base.Consts,
		ConstOrder:             base.ConstOrder,
		Externs:                base.Externs,
		ExternOrder:            base.ExternOrder,
		Funcs:                  base.Funcs,
		FuncOrder:              base.FuncOrder,
		CallGraph:              make(map[string][]string, 1),
		ExprTypes:              make(map[ast.Expr]*types.Type),
		Coercions:              make(map[ast.Expr]Coercion),
		NarrowedIdents:         make(map[*ast.IdentExpr]*types.Type),
		SchemaReads:            make(map[*ast.CallExpr]*SchemaReadInfo),
		SchemaViews:            make(map[*ast.CallExpr]*SchemaViewInfo),
		EmitInfos:              make(map[*ast.EmitStmt]*EmitInfo),
		TypeParses:             make(map[*ast.CallExpr]*types.Type),
		TypeWidens:             make(map[*ast.CallExpr]*TypeWidenInfo),
		TryKinds:               make(map[*ast.TryExpr]types.Kind),
		MatchValueMode:         make(map[*ast.MatchExpr]bool),
		VarTypes:               make(map[any]*types.Type),
		PendingTags:            make(map[*ast.CallExpr][]string),
		EmitInvalidatedTags:    make(map[*ast.EmitStmt][]string),
		CallInvalidatedTags:    make(map[*ast.CallExpr][]string),
		CallConsumedTags:       make(map[*ast.CallExpr][]string),
		FuncDeferredTags:       make(map[string][]DeferredTagSlot),
		CallDeferredTarget:     make(map[*ast.CallExpr][]DeferredTagSlot),
		CallClearedDeferred:    make(map[*ast.CallExpr][]DeferredTagSlot),
		AssignClearedDeferred:  make(map[*ast.AssignStmt][]DeferredTagSlot),
		TryTransferredTags:     make(map[*ast.TryExpr][]DeferredTagSlot),
		MatchTransferredTags:   make(map[*ast.MatchExpr][]DeferredTagSlot),
		EmitWriteInvalidations: make(map[*ast.EmitStmt]*WriteInvalidation),
		CallWriteInvalidations: make(map[*ast.CallExpr]*WriteInvalidation),
		ProvedSafeOps:          make(map[ast.Expr]bool),
		ExprIntervals:          make(map[ast.Expr]interval.Interval),
		IdentSymID:             make(map[*ast.IdentExpr]int),
		DeclSymID:              make(map[any]int),
		AssignSymID:            make(map[*ast.AssignStmt]int),
	}

	// Copy checked ExprTypes/IdentSymID for all tag `proves (...)` AST nodes so
	// downstream tag-proof encoders observe identical predicate typing.
	for _, td := range base.TagDecls {
		if td != nil && td.Proves != nil {
			copyExprAnnotations(base, cp, td.Proves)
		}
	}

	ec := &envChecker{
		cp:           cp,
		seenCall:     make(map[string]map[string]bool),
		pendingFacts: make(map[*ast.CallExpr][]tagFact),
	}
	ec.checkSingleFuncBody(fi)

	coreFuncs := make(map[string]*CoreFunc, len(base.Funcs))
	if base.Core != nil {
		for k, v := range base.Core.Funcs {
			if k != fnName {
				coreFuncs[k] = v
			}
		}
	}
	if cf := lowerSingleCoreFunc(cp, fnName, fi); cf != nil {
		coreFuncs[fnName] = cf
	}
	cp.Core = &CoreProgram{
		FuncOrder: []string{fnName},
		Funcs:     coreFuncs,
	}

	runIntervalAnalysis(cp, &ec.diags)
	diag.Sort(ec.diags)
	return cp, ec.diags
}

func copyExprAnnotations(src, dst *CheckedProgram, root ast.Expr) {
	if src == nil || dst == nil || root == nil {
		return
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		if t, ok := src.ExprTypes[e]; ok {
			dst.ExprTypes[e] = t
		}
		switch x := e.(type) {
		case *ast.IdentExpr:
			if sid, ok := src.IdentSymID[x]; ok {
				dst.IdentSymID[x] = sid
			}
		case *ast.UnaryExpr:
			walk(x.X)
		case *ast.BinaryExpr:
			walk(x.X)
			walk(x.Y)
		case *ast.FieldExpr:
			walk(x.X)
		case *ast.TryExpr:
			walk(x.X)
		case *ast.CallExpr:
			walk(x.Fun)
			for _, a := range x.Args {
				walk(a)
			}
		case *ast.InterpExpr:
			for _, p := range x.Parts {
				if p.IsExpr {
					walk(p.Expr)
				}
			}
		case *ast.StructLitExpr:
			for _, f := range x.Fields {
				walk(f.Value)
			}
		case *ast.WithExpr:
			walk(x.Base)
			for _, u := range x.Updates {
				walk(u.Value)
			}
		case *ast.ListLitExpr:
			for _, el := range x.Elems {
				walk(el)
			}
		case *ast.MapLitExpr:
			for _, en := range x.Entries {
				walk(en.Key)
				walk(en.Value)
			}
		}
	}
	walk(root)
}
