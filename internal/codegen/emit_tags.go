package codegen

import (
	"fmt"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"sort"
	"strings"
)

func capCovers(granted []string, schema, key string) bool {
	full := schema + "." + key
	for _, g := range granted {
		if g == schema || g == full || strings.HasPrefix(full, g+".") {
			return true
		}
	}
	return false
}

func (em *emitter) transitiveReadCaps(start string) []string {
	visited := map[string]bool{}
	caps := map[string]bool{}
	var dfs func(string)
	dfs = func(name string) {
		if visited[name] {
			return
		}
		visited[name] = true
		fi, ok := em.cp.Funcs[name]
		if !ok || !fi.Decl.IsFlow {
			return
		}
		for _, r := range fi.Reads {
			caps[r] = true
		}
		for _, cname := range em.cp.CallGraph[name] {
			dfs(cname)
		}
	}
	dfs(start)
	return mapKeysSorted(caps)
}

func schemaCapKeys(granted []string, schema string) []string {
	seen := map[string]bool{}
	for _, g := range granted {
		if g == schema {
			return []string{""}
		}
		if strings.HasPrefix(g, schema+".") {
			seen[strings.TrimPrefix(g, schema+".")] = true
		}
	}
	return mapKeysSorted(seen)
}

func paramIndexByName(fi *checker.FuncInfo, name string) int {
	for i, p := range fi.Decl.Params {
		if p.Name == name {
			return i
		}
	}
	return 0
}

func (em *emitter) paramGoVar(fi *checker.FuncInfo, name string) string {
	idx := paramIndexByName(fi, name)
	p := &fi.Decl.Params[idx]
	return localSymName(p.Name, em.cp.DeclSymID[p])
}

func (em *emitter) paramTagKeyExpr(fi *checker.FuncInfo, argNames []string) string {
	vars := make([]string, len(argNames))
	for i, a := range argNames {
		vars[i] = em.paramGoVar(fi, a)
	}
	return fmt.Sprintf("rt.CanonicalTagKey(%s)", strings.Join(vars, ", "))
}

func callTagKeyExpr(fi *checker.FuncInfo, argNames []string, evalArgs []string) string {
	exprs := make([]string, len(argNames))
	for i, a := range argNames {
		exprs[i] = evalArgs[paramIndexByName(fi, a)]
	}
	return fmt.Sprintf("rt.CanonicalTagKey(%s)", strings.Join(exprs, ", "))
}

func (em *emitter) mintCallExpr(fi *checker.FuncInfo, prod string) string {
	base := tagBaseName(prod)
	if argNames := checker.TagArgNames(prod); len(argNames) > 0 {
		return fmt.Sprintf("wcap.Mint_%s(%s)", base, em.paramTagKeyExpr(fi, argNames))
	}
	return fmt.Sprintf("wcap.Mint_%s()", base)
}

func (em *emitter) witnessProvesText(base string) string {
	expr := em.cp.TagProves[base]
	if expr == nil {
		return ""
	}
	paramSet := make(map[string]bool)
	for _, p := range em.cp.TagParamNames[base] {
		paramSet[p] = true
	}
	hasParam := false
	var walk func(ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		if e == nil {
			return nil
		}
		switch x := e.(type) {
		case *ast.IdentExpr:
			if paramSet[x.Name] {
				hasParam = true
				return x
			}
			if ci, ok := em.cp.Consts[x.Name]; ok && ci.Value != nil {
				cv := ci.Value
				lit := ast.Literal{Pos: x.Pos, Kind: cv.Kind, Str: cv.Str, Int: cv.Int, Float: cv.Float, Bool: cv.Bool}
				return &ast.LitExpr{Lit: lit}
			}
			return x
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Pos: x.Pos, Op: x.Op, X: walk(x.X)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Pos: x.Pos, Op: x.Op, X: walk(x.X), Y: walk(x.Y)}
		default:
			return e
		}
	}
	inlined := walk(expr)
	if hasParam {
		return ""
	}
	return ast.FormatExpr(inlined)
}

func (em *emitter) emitWitnessRefArgs() ([]string, []string) {
	if em.curFn == nil || !em.curFn.Decl.IsFlow {
		return nil, nil
	}
	reqs, consSet := flowInputTags(em.curFn)
	var exprs []string
	var consumedToClear []string
	inReqs := make(map[string]bool, len(reqs))
	for _, r := range reqs {
		base := tagBaseName(r)
		inReqs[base] = true
		exprs = append(exprs, "_wid_"+base)
		if consSet[base] {
			consumedToClear = append(consumedToClear, base)
		}
	}
	calleeConsumed := make(map[string]bool)
	for _, cname := range em.cp.CallGraph[em.curFn.Decl.Name] {
		if callee, ok := em.cp.Funcs[cname]; ok && callee.Decl.IsFlow {
			for _, c := range callee.Consumes {
				calleeConsumed[tagBaseName(c)] = true
			}
		}
	}
	for _, base := range mapKeysSorted(em.curFnTags) {
		if inReqs[base] || em.cp.TagParams[base] != "" || calleeConsumed[base] {
			continue
		}
		exprs = append(exprs, "_wtag_"+base+".ID()")
	}
	return exprs, consumedToClear
}

func (em *emitter) collectFnDepBases(fi *checker.FuncInfo) map[string]bool {
	if fi == nil || fi.Decl == nil || !fi.Decl.IsFlow || em.cp == nil || em.cp.Core == nil {
		return nil
	}
	cf := em.cp.Core.Funcs[fi.Decl.Name]
	if cf == nil {
		return nil
	}
	deps := map[string]bool{}
	record := func(winv *checker.WriteInvalidation) {
		if winv == nil {
			return
		}
		for b, list := range winv.LivePrune {
			if len(list) > 0 && em.cp.TagParams[b] != "" {
				deps[b] = true
			}
		}
	}
	var walkStmts func([]checker.CoreStmt)
	walkStmts = func(stmts []checker.CoreStmt) {
		for i := range stmts {
			st := &stmts[i]
			if st.Op == checker.CoreOpCall || st.Op == checker.CoreOpEmit {
				record(st.WriteInvalidation)
			}
			walkStmts(st.RHSPrep)
			walkStmts(st.LoopPrep)
			walkStmts(st.Body)
			for j := range st.Branches {
				walkStmts(st.Branches[j].Prep)
				walkStmts(st.Branches[j].Body)
			}
			walkStmts(st.Else)
			for j := range st.Arms {
				walkStmts(st.Arms[j].Body)
			}
		}
	}
	walkStmts(cf.Body)
	return deps
}

func (em *emitter) hasWriteInvalidation(winv *checker.WriteInvalidation) bool {
	return !winv.Empty()
}

func (em *emitter) emitClearLiveTag(base string) {
	if !em.curFnTags[base] {
		return
	}
	if em.cp.TagParams[base] != "" {
		em.linef("for _k := range _wtags_%s { delete(_wtags_%s, _k) }", base, base)
		if em.curFnDepBases[base] {
			em.linef("for _k := range _wdeps_%s { delete(_wdeps_%s, _k) }", base, base)
		}
	} else {
		em.linef("_wtag_%s = sealed.ZeroTag_%s()", base, base)
	}
}

func (em *emitter) emitClearDeferredSlots(slots []checker.DeferredTagSlot, skip map[deferredKey]bool) {
	for _, slot := range slots {
		k := deferredKey{symID: slot.SymID, base: slot.Base}
		if skip[k] || !em.curFnDeferredSet[k] {
			continue
		}
		symStr := localSymName(slot.VarName, slot.SymID)
		if em.cp.TagParams[slot.Base] != "" {
			em.linef("for _k := range _wtags_def_%s_%s { delete(_wtags_def_%s_%s, _k) }", symStr, slot.Base, symStr, slot.Base)
			if em.curFnDepBases[slot.Base] {
				em.linef("for _k := range _wdeps_def_%s_%s { delete(_wdeps_def_%s_%s, _k) }", symStr, slot.Base, symStr, slot.Base)
			}
		} else {
			em.linef("_wtag_def_%s_%s = sealed.ZeroTag_%s()", symStr, slot.Base, slot.Base)
		}
	}
}

func (em *emitter) emitClearDescendants(parentBases, skipBases []string) {
	descs := em.cp.DescendantsOfAll(parentBases)
	if len(descs) == 0 {
		return
	}
	skip := make(map[string]bool, len(skipBases))
	for _, b := range skipBases {
		skip[b] = true
	}
	descSet := make(map[string]bool, len(descs))
	for _, d := range descs {
		if skip[d] {
			continue
		}
		descSet[d] = true
		em.emitClearLiveTag(d)
	}
	if len(descSet) == 0 || len(em.curFnDeferredBySym) == 0 {
		return
	}
	symIDs := make([]int, 0, len(em.curFnDeferredBySym))
	for sid := range em.curFnDeferredBySym {
		symIDs = append(symIDs, sid)
	}
	sort.Ints(symIDs)
	var defToClear []checker.DeferredTagSlot
	for _, sid := range symIDs {
		for _, slot := range em.curFnDeferredBySym[sid] {
			if descSet[slot.Base] {
				defToClear = append(defToClear, slot)
			}
		}
	}
	if len(defToClear) > 0 {
		em.emitClearDeferredSlots(defToClear, nil)
	}
}

func (em *emitter) emitTransferDeferredSlots(slots []checker.DeferredTagSlot) {
	if len(slots) > 0 {
		batchBases := make([]string, 0, len(slots))
		for _, slot := range slots {
			batchBases = append(batchBases, slot.Base)
		}
		em.emitClearDescendants(batchBases, batchBases)
	}
	for _, slot := range slots {
		k := deferredKey{symID: slot.SymID, base: slot.Base}
		if !em.curFnDeferredSet[k] {
			continue
		}
		symStr := localSymName(slot.VarName, slot.SymID)
		if em.cp.TagParams[slot.Base] != "" {
			em.linef("for _k := range _wtags_def_%s_%s {", symStr, slot.Base)
			em.indent++
			if em.curFnTags[slot.Base] {
				em.linef("_wtags_%s[_k] = _wtags_def_%s_%s[_k]", slot.Base, symStr, slot.Base)
			}
			em.linef("delete(_wtags_def_%s_%s, _k)", symStr, slot.Base)
			if em.curFnDepBases[slot.Base] {
				if em.curFnTags[slot.Base] {
					em.linef("_wdeps_%s[_k] = _wdeps_def_%s_%s[_k]", slot.Base, symStr, slot.Base)
				}
				em.linef("delete(_wdeps_def_%s_%s, _k)", symStr, slot.Base)
			}
			em.indent--
			em.line("}")
		} else {
			if em.curFnTags[slot.Base] {
				em.linef("_wtag_%s = _wtag_def_%s_%s", slot.Base, symStr, slot.Base)
			}
			em.linef("_wtag_def_%s_%s = sealed.ZeroTag_%s()", symStr, slot.Base, slot.Base)
		}
	}
}

func (em *emitter) emitWriteInvalidation(winv *checker.WriteInvalidation) {
	if winv.Empty() {
		return
	}
	em.emitTagInvalidations(winv.LiveFull)
	if len(winv.LivePrune) > 0 {
		bases := make([]string, 0, len(winv.LivePrune))
		for b := range winv.LivePrune {
			bases = append(bases, b)
		}
		sort.Strings(bases)
		for _, base := range bases {
			if !em.curFnTags[base] {
				continue
			}
			deps := winv.LivePrune[base]
			if em.cp.TagParams[base] == "" || !em.curFnDepBases[base] || len(deps) == 0 {
				em.emitClearLiveTag(base)
				continue
			}
			conds := make([]string, len(deps))
			for i, d := range deps {
				conds[i] = fmt.Sprintf("_wdeps_%s[_k] == %q", base, d)
			}
			em.linef("for _k := range _wtags_%s {", base)
			em.indent++
			em.linef("if %s {", strings.Join(conds, " || "))
			em.indent++
			em.linef("delete(_wtags_%s, _k)", base)
			em.linef("delete(_wdeps_%s, _k)", base)
			em.indent--
			em.line("}")
			em.indent--
			em.line("}")
		}
	}
	em.emitClearDeferredSlots(winv.Deferred, nil)
}

func (em *emitter) emitTagInvalidations(bases []string) {
	for _, base := range bases {
		em.emitClearLiveTag(base)
	}
}

func flowInputTags(fi *checker.FuncInfo) ([]string, map[string]bool) {
	all := make([]string, 0, len(fi.Requires)+len(fi.Consumes))
	all = append(all, fi.Requires...)
	all = append(all, fi.Consumes...)
	sort.Strings(all)
	cons := make(map[string]bool, len(fi.Consumes))
	for _, c := range fi.Consumes {
		cons[tagBaseName(c)] = true
	}
	return all, cons
}

func tagBaseName(s string) string {
	if idx := strings.IndexByte(s, '('); idx >= 0 {
		return s[:idx]
	}
	return s
}
