package eval

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"math/big"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

// Options configures a direct Core IR interpreter execution.
type Options struct {
	DryRun           bool
	PlanOut          string
	TraceLock        string
	UserArgs         []string
	PrebuiltManifest *manifest.Manifest
	Stdout           io.Writer
	Stderr           io.Writer
}

type tagToken struct {
	ok       bool
	bound    string
	hasBound bool
	scope    string
	id       string
}

type deferredKey struct {
	symID int
	base  string
}

type signalKind int

const (
	sigNone signalKind = iota
	sigReturn
	sigBreak
	sigContinue
)

type flowSignal struct {
	kind    signalKind
	retVal  any
	retTags []tagToken
}

type frame struct {
	fn          *checker.FuncInfo
	locals      map[int]any    // SymID -> value
	temps       map[string]any // synthetic temporary name -> value
	reqWids     map[string]string
	curTags     map[string]bool
	depBases    map[string]bool
	liveBare    map[string]tagToken
	liveBound   map[string]map[string]tagToken
	liveDeps    map[string]map[string]string
	defSet      map[deferredKey]bool
	defBySym    map[int][]checker.DeferredTagSlot
	defBare     map[deferredKey]tagToken
	defBound    map[deferredKey]map[string]tagToken
	defDeps     map[deferredKey]map[string]string
}

type runner struct {
	cp             *checker.CheckedProgram
	tx             *rt.Tx
	consts         map[string]any
	userArgs       []string
	stdout         io.Writer
	stderr         io.Writer
	schemaFieldMap map[string]checker.SchemaField
}

// Run directly executes cp.Core's `main` flow without generating or compiling Go code,
// producing identical stdout, stderr, exit code, Plan JSON, Witness, and Trace outputs.
func Run(cp *checker.CheckedProgram, opts Options) (exitCode int, err error) {
	if cp == nil || cp.Core == nil {
		return 1, fmt.Errorf("missing CoreProgram")
	}
	stdout := opts.Stdout
	if stdout == nil {
		stdout = os.Stdout
	}
	stderr := opts.Stderr
	if stderr == nil {
		stderr = os.Stderr
	}
	mainFn, hasMain := cp.Funcs["main"]
	if !hasMain {
		fmt.Fprintln(stderr, "error: no flow main() entry point defined")
		return 1, nil
	}

	dryRun := opts.DryRun || opts.PlanOut != ""
	schemas := buildRuntimeSchemas(cp)
	tx, txErr := rt.NewTx(schemas, dryRun, opts.TraceLock != "")
	if txErr != nil {
		fmt.Fprintln(stderr, "error:", txErr.Error())
		return 1, nil
	}

	m := opts.PrebuiltManifest
	if m == nil {
		m = manifest.Build(cp)
	}
	if msha, derr := manifest.DigestJSON(m); derr == nil && msha != "" {
		tx.SetPlanMetadata(msha, opts.UserArgs)
	}
	if len(cp.InvariantOrder) > 0 {
		tx.SetInvariants(buildRuntimeInvariants(cp))
	}

	var planBuf bytes.Buffer
	if opts.PlanOut != "" {
		tx.SetDryRunWriter(&planBuf)
	} else {
		tx.SetDryRunWriter(stdout)
	}

	r := &runner{
		cp:             cp,
		tx:             tx,
		consts:         make(map[string]any, len(cp.ConstOrder)),
		userArgs:       append([]string(nil), opts.UserArgs...),
		stdout:         stdout,
		stderr:         stderr,
		schemaFieldMap: make(map[string]checker.SchemaField),
	}
	for _, sname := range cp.SchemaOrder {
		sc := cp.Schemas[sname]
		for _, f := range sc.Fields {
			r.schemaFieldMap[sname+"."+f.Path] = f
		}
	}

	panicked := false
	func() {
		defer func() {
			if rec := recover(); rec != nil {
				panicked = true
				tx.Discard()
				fmt.Fprintf(stderr, "error: panic (staged plan discarded): %v\n", rec)
			}
		}()

		for _, name := range cp.ConstOrder {
			ci := cp.Consts[name]
			r.consts[name] = r.evalConstExpr(ci.Decl.Value)
		}

		resVal, _ := r.callFunc(mainFn, nil, nil)
		if mainFn.Return.Kind == types.KResult {
			rv := resVal.(ResultVal)
			if !rv.IsOk {
				tx.Discard()
				fmt.Fprintln(stderr, "error:", rv.Err)
				panicked = true
				return
			}
		}
	}()

	if panicked {
		return 1, nil
	}

	if cerr := tx.Commit(); cerr != nil {
		fmt.Fprintln(stderr, "error:", cerr.Error())
		return 1, nil
	}
	if opts.PlanOut != "" {
		if werr := rt.WriteFileAtomic(opts.PlanOut, planBuf.Bytes(), 0644); werr != nil {
			fmt.Fprintln(stderr, "error:", werr.Error())
			return 1, nil
		}
	}
	if opts.TraceLock != "" {
		if terr := tx.WriteTrace(opts.TraceLock); terr != nil {
			fmt.Fprintln(stderr, "error:", terr.Error())
			return 1, nil
		}
	}
	return 0, nil
}

func buildRuntimeSchemas(cp *checker.CheckedProgram) []*rt.SchemaSpec {
	out := make([]*rt.SchemaSpec, 0, len(cp.SchemaOrder))
	for _, name := range cp.SchemaOrder {
		sc := cp.Schemas[name]
		scCopy := sc
		normFile := filepath.ToSlash(filepath.Clean(strings.ReplaceAll(sc.File, "\\", "/")))
		rule := manifest.BuildSchemaRule(sc)
		out = append(out, &rt.SchemaSpec{
			Name: sc.Name,
			File: normFile,
			Validate: func(root *rt.JsonNode) error {
				return validateSchemaRoot(scCopy, root)
			},
			Rule: &rule,
		})
	}
	return out
}

func buildRuntimeInvariants(cp *checker.CheckedProgram) []rt.InvariantRule {
	names := sortedCopy(cp.InvariantOrder)
	out := make([]rt.InvariantRule, 0, len(names))
	for _, name := range names {
		inv := cp.Invariants[name]
		if inv == nil {
			continue
		}
		out = append(out, rt.InvariantRule{
			Name:    name,
			Expr:    inv.ExprText,
			Schemas: append([]string(nil), inv.Schemas...),
		})
	}
	return out
}

func (r *runner) evalConstExpr(expr ast.Expr) any {
	if expr == nil {
		return rt.Unit{}
	}
	var raw any
	switch x := expr.(type) {
	case *ast.LitExpr:
		raw = evalLiteral(x.Lit)
	case *ast.IdentExpr:
		if x.Name == "None" {
			t := r.cp.ExprTypes[x]
			var elem *types.Type
			if t != nil {
				elem = t.Elem
			}
			raw = NoneVal(elem)
		} else if x.Name == "Unit" {
			raw = rt.Unit{}
		} else {
			raw = r.consts[x.Name]
		}
	case *ast.UnaryExpr:
		inner := r.evalConstExpr(x.X)
		xt := r.cp.ExprTypes[x.X]
		raw = evalUnaryOp(x.Op, inner, xt)
	case *ast.BinaryExpr:
		lv := r.evalConstExpr(x.X)
		rv := r.evalConstExpr(x.Y)
		lt := r.cp.ExprTypes[x.X]
		raw = evalBinaryOp(x.Op, lv, rv, lt)
	default:
		raw = rt.Unit{}
	}
	return applyCoercion(raw, r.cp.Coercions[expr], r.cp.ExprTypes[expr], false)
}

func (r *runner) callFunc(fi *checker.FuncInfo, args []any, reqTags map[string]tagToken) (any, []tagToken) {
	cf := r.cp.Core.Funcs[fi.Decl.Name]
	fr := &frame{
		fn:       fi,
		locals:   make(map[int]any, len(cf.Params)+8),
		temps:    make(map[string]any, 16),
		reqWids:  make(map[string]string),
		curTags:  make(map[string]bool),
		depBases: r.collectFnDepBases(fi),
		liveBare: make(map[string]tagToken),
		liveBound: make(map[string]map[string]tagToken),
		liveDeps:  make(map[string]map[string]string),
		defSet:    make(map[deferredKey]bool),
		defBySym:  make(map[int][]checker.DeferredTagSlot),
		defBare:   make(map[deferredKey]tagToken),
		defBound:  make(map[deferredKey]map[string]tagToken),
		defDeps:   make(map[deferredKey]map[string]string),
	}

	for i, p := range cf.Params {
		fr.locals[p.SymID] = cloneValue(args[i])
	}

	if fi.Decl.IsFlow {
		reqs, consSet := flowInputTags(fi)
		reqRef := make(map[string]string, len(reqs))
		for _, req := range reqs {
			base := tagBaseName(req)
			fr.curTags[base] = true
			reqRef[base] = req
		}
		for _, cname := range r.cp.CallGraph[fi.Decl.Name] {
			if callee, ok := r.cp.Funcs[cname]; ok && callee.Decl.IsFlow {
				for _, p := range callee.Produces {
					fr.curTags[tagBaseName(p)] = true
				}
				for _, rq := range callee.Requires {
					fr.curTags[tagBaseName(rq)] = true
				}
				for _, c := range callee.Consumes {
					fr.curTags[tagBaseName(c)] = true
				}
			}
		}

		for _, req := range reqs {
			base := tagBaseName(req)
			tok := reqTags[base]
			if argNames := checker.TagArgNames(req); len(argNames) > 0 {
				expected := r.paramTagKey(fr, fi, argNames)
				if !tok.ok || !tok.hasBound || tok.bound != expected {
					panic(fmt.Sprintf("Probatio Ire security error: proof witness mismatch for %s", base))
				}
			} else {
				if !tok.ok {
					panic(fmt.Sprintf("Probatio Ire security error: unverified proof witness for %s", base))
				}
			}
			if !tok.ok || (tok.scope != "" && !r.tx.CheckTagScope(tok.scope)) {
				panic(fmt.Sprintf("Probatio Ire security error: stale proof witness for %s", base))
			}
		}
		for _, req := range reqs {
			base := tagBaseName(req)
			tok := reqTags[base]
			fr.reqWids[base] = tok.id
			if consSet[base] {
				r.tx.MarkWitnessConsumed(tok.id)
			}
		}
		for _, base := range mapKeysSorted(fr.curTags) {
			req, isReq := reqRef[base]
			if r.cp.TagParams[base] != "" {
				fr.liveBound[base] = make(map[string]tagToken)
				if fr.depBases[base] {
					fr.liveDeps[base] = make(map[string]string)
				}
				if isReq {
					argNames := checker.TagArgNames(req)
					k := r.paramTagKey(fr, fi, argNames)
					fr.liveBound[base][k] = reqTags[base]
					if fr.depBases[base] {
						fr.liveDeps[base][k] = checker.CanonicalReadDeps(r.cp.AllProducerReads(base))
					}
				}
			} else if isReq {
				fr.liveBare[base] = reqTags[base]
			}
		}
		for _, slot := range r.cp.FuncDeferredTags[fi.Decl.Name] {
			dk := deferredKey{symID: slot.SymID, base: slot.Base}
			if fr.defSet[dk] {
				continue
			}
			fr.defSet[dk] = true
			fr.defBySym[slot.SymID] = append(fr.defBySym[slot.SymID], slot)
			if r.cp.TagParams[slot.Base] != "" {
				fr.defBound[dk] = make(map[string]tagToken)
				if fr.depBases[slot.Base] {
					fr.defDeps[dk] = make(map[string]string)
				}
			}
		}
	}

	sig := r.execStmts(fr, cf.Body)
	if sig.kind == sigReturn {
		return sig.retVal, sig.retTags
	}
	if fi.Return.Kind == types.KUnit {
		return r.makeReturn(fr, rt.Unit{})
	}
	panic("Probatio Ire internal error: unreachable")
}

func (r *runner) makeReturn(fr *frame, val any) (any, []tagToken) {
	prods := sortedCopy(fr.fn.Produces)
	if !fr.fn.Decl.IsFlow || len(prods) == 0 {
		return val, nil
	}
	if fr.fn.Return.Kind == types.KResult {
		rv := val.(ResultVal)
		tags := make([]tagToken, len(prods))
		if rv.IsOk {
			for i, p := range prods {
				tags[i] = r.mintTag(fr, p)
			}
		}
		return val, tags
	}
	tags := make([]tagToken, len(prods))
	for i, p := range prods {
		tags[i] = r.mintTag(fr, p)
	}
	return val, tags
}

func (r *runner) mintTag(fr *frame, prod string) tagToken {
	base := tagBaseName(prod)
	readCaps := r.transitiveReadCaps(fr.fn.Decl.Name)
	scope := ""
	if len(readCaps) > 0 {
		scope = r.tx.TagScope(readCaps...)
	}
	provesLit := r.witnessProvesText(base)
	if argNames := checker.TagArgNames(prod); len(argNames) > 0 {
		bound := r.paramTagKey(fr, fr.fn, argNames)
		wid := r.tx.RecordMintWitness(fr.fn.Decl.Name, base, bound, provesLit, scope, readCaps)
		return tagToken{ok: true, bound: bound, hasBound: true, scope: scope, id: wid}
	}
	wid := r.tx.RecordMintWitness(fr.fn.Decl.Name, base, "", provesLit, scope, readCaps)
	return tagToken{ok: true, scope: scope, id: wid}
}

func (r *runner) execStmts(fr *frame, stmts []checker.CoreStmt) flowSignal {
	var prev *checker.CoreStmt
	for i := range stmts {
		sig := r.execStmt(fr, &stmts[i], prev)
		if sig.kind != sigNone {
			return sig
		}
		prev = &stmts[i]
	}
	return flowSignal{}
}

func (r *runner) evalAtom(fr *frame, at checker.CoreAtom) any {
	var raw any
	switch at.Kind {
	case checker.CoreAtomUnit:
		raw = rt.Unit{}
	case checker.CoreAtomLit:
		raw = evalLiteral(at.Lit)
	case checker.CoreAtomConst:
		raw = r.consts[at.Name]
	case checker.CoreAtomSym:
		raw = fr.locals[at.SymID]
		if at.NarrowedType != nil {
			raw = raw.(OptionVal).Unwrap()
		}
	case checker.CoreAtomTemp:
		raw = fr.temps[at.Name]
	case checker.CoreAtomGlobal:
		switch at.Name {
		case "None":
			var elem *types.Type
			if at.Type != nil {
				elem = at.Type.Elem
			}
			raw = NoneVal(elem)
		case "Unit":
			raw = rt.Unit{}
		default:
			raw = r.consts[at.Name]
		}
	default:
		raw = rt.Unit{}
	}
	effType := at.Type
	if at.NarrowedType != nil {
		effType = at.NarrowedType
	}
	return applyCoercion(raw, at.Coercion, effType, at.NarrowedType != nil)
}

func (r *runner) bindDest(fr *frame, st *checker.CoreStmt, raw any) {
	val := applyCoercion(raw, st.Coercion, st.Type, false)
	if st.Dest == "" {
		return
	}
	fr.temps[st.Dest] = val
}

func (r *runner) execStmt(fr *frame, st *checker.CoreStmt, prev *checker.CoreStmt) flowSignal {
	switch st.Op {
	case checker.CoreOpBlock:
		return r.execStmts(fr, st.Body)

	case checker.CoreOpBind:
		if len(st.RHSPrep) > 0 {
			if sig := r.execStmts(fr, st.RHSPrep); sig.kind != sigNone {
				return sig
			}
		}
		val := r.evalAtom(fr, st.Args[0])
		if st.Dest != "_" {
			fr.locals[st.DestSym] = val
		}

	case checker.CoreOpAssign:
		if len(st.RHSPrep) > 0 {
			if sig := r.execStmts(fr, st.RHSPrep); sig.kind != sigNone {
				return sig
			}
		}
		val := r.evalAtom(fr, st.Args[0])
		var skip map[deferredKey]bool
		if st.Args[0].Kind == checker.CoreAtomTemp {
			var srcCall *checker.CoreStmt
			if len(st.RHSPrep) > 0 {
				last := &st.RHSPrep[len(st.RHSPrep)-1]
				if last.Op == checker.CoreOpCall && last.Dest == st.Args[0].Name {
					srcCall = last
				}
			} else if prev != nil && prev.Op == checker.CoreOpCall && prev.Dest == st.Args[0].Name {
				srcCall = prev
			}
			if srcCall != nil && len(srcCall.DeferredTarget) > 0 {
				skip = make(map[deferredKey]bool, len(srcCall.DeferredTarget))
				for _, slot := range srcCall.DeferredTarget {
					skip[deferredKey{symID: slot.SymID, base: slot.Base}] = true
				}
			}
		}
		r.clearDeferredSlots(fr, fr.defBySym[st.DestSym], skip)
		fr.locals[st.DestSym] = val

	case checker.CoreOpReturn:
		var val any = rt.Unit{}
		if len(st.Args) > 0 {
			val = r.evalAtom(fr, st.Args[0])
		}
		rv, tags := r.makeReturn(fr, val)
		return flowSignal{kind: sigReturn, retVal: rv, retTags: tags}

	case checker.CoreOpEmit:
		wrefs, consumedToClear := r.collectWitnessRefs(fr)
		sc := r.cp.Schemas[st.Schema]
		switch st.EmitKind {
		case ast.EmitSet:
			val := r.evalAtom(fr, st.Args[0])
			f := r.schemaFieldMap[st.Schema+"."+st.Key]
			fmtKind := rt.DetectFormat(sc.File)
			if f.Optional && (fmtKind == "env" || fmtKind == "toml") {
				o := val.(OptionVal)
				if !o.Some {
					r.tx.StageDeleteWithWitnesses(fr.fn.Decl.Name, st.Schema, st.Key, st.Origin, wrefs)
				} else {
					r.tx.StageSetWithWitnesses(fr.fn.Decl.Name, st.Schema, st.Key, encodeValueJSON(o.Val, f.Type.Elem), st.Origin, wrefs)
				}
			} else {
				r.tx.StageSetWithWitnesses(fr.fn.Decl.Name, st.Schema, st.Key, encodeValueJSON(val, f.Type), st.Origin, wrefs)
			}
		case ast.EmitSetDynamic:
			key := asString(r.evalAtom(fr, st.Args[0]))
			jv := r.evalAtom(fr, st.Args[1]).(rt.JsonVal)
			allow := schemaCapKeys(fr.fn.Writes, st.Schema)
			r.tx.StageSetDynamicWithWitnesses(fr.fn.Decl.Name, st.Schema, allow, key, jv, st.Origin, wrefs)
		case ast.EmitDeleteDynamic:
			key := asString(r.evalAtom(fr, st.Args[0]))
			allow := schemaCapKeys(fr.fn.Writes, st.Schema)
			r.tx.StageDeleteDynamicWithWitnesses(fr.fn.Decl.Name, st.Schema, allow, key, st.Origin, wrefs)
		}
		for _, base := range consumedToClear {
			fr.reqWids[base] = ""
		}
		if st.WriteInvalidation != nil {
			r.applyWriteInvalidation(fr, st.WriteInvalidation)
		} else {
			r.clearLiveTags(fr, st.InvalidatedTags)
		}

	case checker.CoreOpIf:
		matched := false
		for i := range st.Branches {
			br := &st.Branches[i]
			if len(br.Prep) > 0 {
				if sig := r.execStmts(fr, br.Prep); sig.kind != sigNone {
					return sig
				}
			}
			if asBool(r.evalAtom(fr, br.Cond)) {
				matched = true
				return r.execStmts(fr, br.Body)
			}
		}
		if !matched && len(st.Else) > 0 {
			return r.execStmts(fr, st.Else)
		}

	case checker.CoreOpForIn:
		lv := r.evalAtom(fr, st.Args[0]).(ListVal)
		for _, item := range lv.Items {
			if st.IterVar != "_" {
				fr.locals[st.IterSym] = item
			}
			sig := r.execStmts(fr, st.Body)
			if sig.kind == sigReturn {
				return sig
			}
			if sig.kind == sigBreak {
				break
			}
			if sig.kind == sigContinue {
				continue
			}
		}

	case checker.CoreOpWhile:
		for {
			if len(st.LoopPrep) > 0 {
				if sig := r.execStmts(fr, st.LoopPrep); sig.kind != sigNone {
					return sig
				}
			}
			if !asBool(r.evalAtom(fr, st.Args[0])) {
				break
			}
			sig := r.execStmts(fr, st.Body)
			if sig.kind == sigReturn {
				return sig
			}
			if sig.kind == sigBreak {
				break
			}
			if sig.kind == sigContinue {
				continue
			}
		}

	case checker.CoreOpBranch:
		if st.Text == "break" {
			return flowSignal{kind: sigBreak}
		}
		return flowSignal{kind: sigContinue}

	case checker.CoreOpExpr:
		if len(st.Args) > 0 {
			_ = r.evalAtom(fr, st.Args[0])
		}

	case checker.CoreOpMatch:
		subj := r.evalAtom(fr, st.Args[0])
		for i := range st.Arms {
			arm := &st.Arms[i]
			if !matchPattern(subj, arm.Pattern) {
				continue
			}
			if arm.BindName != "" && arm.BindName != "_" {
				switch arm.Pattern.Kind {
				case ast.PatSome:
					fr.locals[arm.BindSym] = subj.(OptionVal).Val
				case ast.PatOk:
					fr.locals[arm.BindSym] = subj.(ResultVal).Val
				case ast.PatErr:
					fr.locals[arm.BindSym] = subj.(ResultVal).Err
				}
			}
			if arm.Pattern.Kind == ast.PatOk {
				r.transferDeferredSlots(fr, st.TransferredTags)
			}
			if len(arm.Body) > 0 {
				if sig := r.execStmts(fr, arm.Body); sig.kind != sigNone {
					return sig
				}
			}
			if arm.Result != nil {
				ev := r.evalAtom(fr, *arm.Result)
				if st.ValueMode {
					r.bindDest(fr, st, ev)
				}
			}
			break
		}

	case checker.CoreOpUnary:
		x := st.Args[0]
		inner := r.evalAtom(fr, x)
		xt := x.Type
		if x.NarrowedType != nil {
			xt = x.NarrowedType
		}
		r.bindDest(fr, st, evalUnaryOp(st.Text, inner, xt))

	case checker.CoreOpBinary:
		ax, ay := st.Args[0], st.Args[1]
		if ay.Kind == checker.CoreAtomGlobal && ay.Name == "None" {
			lv := r.evalAtom(fr, ax).(OptionVal)
			if st.Text == "==" {
				r.bindDest(fr, st, !lv.Some)
			} else {
				r.bindDest(fr, st, lv.Some)
			}
			return flowSignal{}
		}
		if ax.Kind == checker.CoreAtomGlobal && ax.Name == "None" {
			rv := r.evalAtom(fr, ay).(OptionVal)
			if st.Text == "==" {
				r.bindDest(fr, st, !rv.Some)
			} else {
				r.bindDest(fr, st, rv.Some)
			}
			return flowSignal{}
		}
		lv := r.evalAtom(fr, ax)
		rv := r.evalAtom(fr, ay)
		lt := ax.Type
		if ax.NarrowedType != nil {
			lt = ax.NarrowedType
		}
		r.bindDest(fr, st, evalBinaryOp(st.Text, lv, rv, lt))

	case checker.CoreOpShortCircuit:
		sc := asBool(r.evalAtom(fr, st.Args[0]))
		if (st.Text == "&&" && sc) || (st.Text == "||" && !sc) {
			if len(st.RHSPrep) > 0 {
				if sig := r.execStmts(fr, st.RHSPrep); sig.kind != sigNone {
					return sig
				}
			}
			sc = asBool(r.evalAtom(fr, st.Args[1]))
		}
		r.bindDest(fr, st, sc)

	case checker.CoreOpTry:
		val := r.evalAtom(fr, st.Args[0])
		if st.TryKind == types.KResult {
			rv := val.(ResultVal)
			if !rv.IsOk {
				retVal, tags := r.makeReturn(fr, ErrVal(rv.Err, fr.fn.Return.Elem))
				return flowSignal{kind: sigReturn, retVal: retVal, retTags: tags}
			}
			r.transferDeferredSlots(fr, st.TransferredTags)
			r.bindDest(fr, st, rv.Val)
		} else {
			ov := val.(OptionVal)
			if !ov.Some {
				retVal, tags := r.makeReturn(fr, NoneVal(fr.fn.Return.Elem))
				return flowSignal{kind: sigReturn, retVal: retVal, retTags: tags}
			}
			r.bindDest(fr, st, ov.Val)
		}

	case checker.CoreOpSchemaRead:
		r.bindDest(fr, st, r.evalSchemaRead(fr, st))

	case checker.CoreOpField:
		recv := r.evalAtom(fr, st.Args[0])
		if nv, ok := recv.(NamedVal); ok && st.Text == "raw" {
			r.bindDest(fr, st, nv.Value())
		} else {
			r.bindDest(fr, st, recv.(StructVal).Get(st.Text))
		}

	case checker.CoreOpStructLit:
		stInfo := r.cp.Structs[st.Text]
		fields := make(map[string]any, len(stInfo.Fields))
		order := make([]string, len(stInfo.Fields))
		for i, sf := range stInfo.Fields {
			order[i] = sf.Name
		}
		for i, fn := range st.FieldNames {
			fields[fn] = cloneValue(r.evalAtom(fr, st.Args[i]))
		}
		r.bindDest(fr, st, StructVal{
			TypeName:   st.Text,
			FieldOrder: order,
			Fields:     fields,
			OK:         true,
		})

	case checker.CoreOpWith:
		sv := r.evalAtom(fr, st.Args[0]).(StructVal)
		for i, fn := range st.FieldNames {
			sv = sv.With(fn, r.evalAtom(fr, st.Args[i+1]))
		}
		r.bindDest(fr, st, sv)

	case checker.CoreOpListLit:
		items := make([]any, len(st.Args))
		for i, a := range st.Args {
			items[i] = r.evalAtom(fr, a)
		}
		r.bindDest(fr, st, NewListVal(st.Type.Elem, items...))

	case checker.CoreOpMapLit:
		entries := make(map[string]any, len(st.Args)/2)
		for i := 0; i+1 < len(st.Args); i += 2 {
			k := asString(r.evalAtom(fr, st.Args[i]))
			v := r.evalAtom(fr, st.Args[i+1])
			entries[k] = v
		}
		r.bindDest(fr, st, NewMapVal(st.Type.Elem, entries))

	case checker.CoreOpInterp:
		var b strings.Builder
		for _, a := range st.Args {
			if a.Kind == checker.CoreAtomLit && a.Lit.Kind == ast.LitString {
				b.WriteString(a.Lit.Str)
			} else {
				b.WriteString(evalToString(r.evalAtom(fr, a)))
			}
		}
		r.bindDest(fr, st, b.String())

	case checker.CoreOpCall:
		res := r.execCall(fr, st)
		r.bindDest(fr, st, res)
	}
	return flowSignal{}
}

func (r *runner) evalSchemaRead(fr *frame, st *checker.CoreStmt) ResultVal {
	f := r.schemaFieldMap[st.Schema+"."+st.Key]
	node, err := r.tx.ReadNode(fr.fn.Decl.Name, st.Schema, st.Key, st.Origin)
	if f.Optional {
		if err != nil {
			if errors.Is(err, rt.ErrFieldMissing) {
				return OkVal(NoneVal(f.Type.Elem), f.Type)
			}
			return ErrVal(err.Error(), f.Type)
		}
		if node.Kind == rt.JSONNull {
			return OkVal(NoneVal(f.Type.Elem), f.Type)
		}
		dec := decodeNodeValue(node, f.Type.Elem, st.Schema+"."+st.Key)
		if !dec.IsOk {
			return ErrVal(st.Origin+": "+dec.Err, f.Type)
		}
		return OkVal(SomeVal(dec.Val, f.Type.Elem), f.Type)
	}
	if err != nil {
		return ErrVal(err.Error(), f.Type)
	}
	if node.Kind == rt.JSONNull {
		return ErrVal(fmt.Sprintf("%s: %s.%s is null", st.Origin, st.Schema, st.Key), f.Type)
	}
	dec := decodeNodeValue(node, f.Type, st.Schema+"."+st.Key)
	if !dec.IsOk {
		return ErrVal(st.Origin+": "+dec.Err, f.Type)
	}
	return dec
}

func (r *runner) execCall(fr *frame, st *checker.CoreStmt) any {
	switch st.CallKind {
	case checker.CoreCallTypeParse:
		return parseNamed(st.TargetType, r.evalAtom(fr, st.Args[0]))

	case checker.CoreCallTypeWiden:
		return r.evalAtom(fr, st.Args[0])

	case checker.CoreCallSchemaView:
		allow := schemaCapKeys(fr.fn.Reads, st.Schema)
		for _, k := range st.Allow {
			if !rt.KeyAllowed(allow, k) {
				return ErrVal(fmt.Sprintf("%s: key %q outside read boundary", st.Origin, k), types.TJsonView)
			}
		}
		res := r.tx.ViewKeys(fr.fn.Decl.Name, st.Schema, st.Origin, st.Allow...)
		if !res.IsOk {
			return ErrVal(res.Err, types.TJsonView)
		}
		return OkVal(res.Val, types.TJsonView)

	case checker.CoreCallMethod:
		recv := r.evalAtom(fr, st.Args[0])
		margs := make([]any, len(st.Args)-1)
		for i, a := range st.Args[1:] {
			margs[i] = r.evalAtom(fr, a)
		}
		return evalMethodCall(recv, st.Text, margs, st.Type)

	case checker.CoreCallBuiltin:
		return r.evalBuiltinCall(fr, st)

	case checker.CoreCallExtern:
		ei := r.cp.Externs[st.Text]
		args := make([]any, len(st.Args))
		for i, a := range st.Args {
			args[i] = r.evalAtom(fr, a)
		}
		return invokeExtern(ei, args)
	}

	fi := r.cp.Funcs[st.Text]
	evalArgs := make([]any, len(st.Args))
	for i, a := range st.Args {
		evalArgs[i] = r.evalAtom(fr, a)
	}

	reqs, consumedBases := flowInputTags(fi)
	prods := sortedCopy(fi.Produces)
	var passedTags map[string]tagToken
	if fi.Decl.IsFlow && len(reqs) > 0 {
		passedTags = make(map[string]tagToken, len(reqs))
		for _, req := range reqs {
			base := tagBaseName(req)
			isCons := consumedBases[base]
			if argNames := checker.TagArgNames(req); len(argNames) > 0 {
				k := callTagKey(fi, argNames, evalArgs)
				tok := fr.liveBound[base][k]
				if isCons {
					delete(fr.liveBound[base], k)
					if fr.depBases[base] {
						delete(fr.liveDeps[base], k)
					}
				}
				passedTags[base] = tok
			} else {
				tok := fr.liveBare[base]
				if isCons {
					fr.liveBare[base] = tagToken{}
				}
				passedTags[base] = tok
			}
		}
	}

	resVal, retTags := r.callFunc(fi, evalArgs, passedTags)

	applyCallInv := func(skip map[deferredKey]bool) {
		if st.WriteInvalidation != nil {
			r.applyWriteInvalidation(fr, st.WriteInvalidation)
		} else {
			r.clearLiveTags(fr, st.InvalidatedTags)
		}
		r.clearDeferredSlots(fr, st.ClearedDeferred, skip)
	}

	if fi.Decl.IsFlow && len(prods) > 0 {
		defSlots := st.DeferredTarget
		const (
			targetDiscard = iota
			targetLive
			targetDeferred
		)
		target := targetDiscard
		if fi.Return.Kind != types.KResult || st.DirectLive {
			target = targetLive
		} else if len(defSlots) > 0 {
			target = targetDeferred
		}

		if target == targetDiscard {
			applyCallInv(nil)
			return resVal
		}
		depKey := checker.CanonicalReadDeps(fi.Reads)
		if target == targetDeferred {
			skip := make(map[deferredKey]bool, len(defSlots))
			for _, slot := range defSlots {
				skip[deferredKey{symID: slot.SymID, base: slot.Base}] = true
			}
			applyCallInv(skip)
			r.clearDeferredSlots(fr, defSlots, nil)
			if rv, ok := resVal.(ResultVal); ok && rv.IsOk {
				symID := defSlots[0].SymID
				for i, p := range prods {
					base := tagBaseName(p)
					dk := deferredKey{symID: symID, base: base}
					if argNames := checker.TagArgNames(p); len(argNames) > 0 {
						k := callTagKey(fi, argNames, evalArgs)
						if fr.defBound[dk] == nil {
							fr.defBound[dk] = make(map[string]tagToken)
						}
						fr.defBound[dk][k] = retTags[i]
						if fr.depBases[base] {
							if fr.defDeps[dk] == nil {
								fr.defDeps[dk] = make(map[string]string)
							}
							fr.defDeps[dk][k] = depKey
						}
					} else {
						fr.defBare[dk] = retTags[i]
					}
				}
			}
			return resVal
		}

		applyCallInv(nil)
		storeLive := func() {
			batchBases := make([]string, 0, len(prods))
			for _, p := range prods {
				batchBases = append(batchBases, tagBaseName(p))
			}
			r.clearDescendants(fr, batchBases, batchBases)
			for i, p := range prods {
				base := tagBaseName(p)
				if argNames := checker.TagArgNames(p); len(argNames) > 0 {
					k := callTagKey(fi, argNames, evalArgs)
					if fr.liveBound[base] == nil {
						fr.liveBound[base] = make(map[string]tagToken)
					}
					fr.liveBound[base][k] = retTags[i]
					if fr.depBases[base] {
						if fr.liveDeps[base] == nil {
							fr.liveDeps[base] = make(map[string]string)
						}
						fr.liveDeps[base][k] = depKey
					}
				} else {
					fr.liveBare[base] = retTags[i]
				}
			}
		}
		if fi.Return.Kind == types.KResult {
			if rv, ok := resVal.(ResultVal); ok && rv.IsOk {
				storeLive()
			}
		} else {
			storeLive()
		}
		return resVal
	}

	if fi.Decl.IsFlow && (!st.WriteInvalidation.Empty() || len(st.InvalidatedTags) > 0 || len(st.ClearedDeferred) > 0) {
		applyCallInv(nil)
	}
	return resVal
}

func (r *runner) evalBuiltinCall(fr *frame, st *checker.CoreStmt) any {
	switch st.Text {
	case "Some":
		return SomeVal(r.evalAtom(fr, st.Args[0]), st.Type.Elem)
	case "Ok":
		return OkVal(r.evalAtom(fr, st.Args[0]), st.Type.Elem)
	case "Err":
		return ErrVal(asString(r.evalAtom(fr, st.Args[0])), st.Type.Elem)
	case "error":
		return asString(r.evalAtom(fr, st.Args[0]))
	case "unit":
		return rt.Unit{}
	case "len":
		arg := r.evalAtom(fr, st.Args[0])
		if nv, ok := arg.(NamedVal); ok {
			arg = nv.Value()
		}
		switch x := arg.(type) {
		case string:
			return rt.RuneLen(x)
		case []byte:
			return rt.BytesLen(x)
		case ListVal:
			return x.Len()
		case MapVal:
			return x.Len()
		default:
			panic(fmt.Sprintf("Probatio Ire eval error: len unsupported on %T", arg))
		}
	case "toString":
		return evalToString(r.evalAtom(fr, st.Args[0]))
	case "jsonStr":
		return rt.JsonStr(asString(r.evalAtom(fr, st.Args[0])))
	case "jsonInt":
		return rt.JsonInt(asInt64(r.evalAtom(fr, st.Args[0])))
	case "jsonFloat":
		return rt.JsonFloat(asFloat64(r.evalAtom(fr, st.Args[0])))
	case "jsonBool":
		return rt.JsonBool(asBool(r.evalAtom(fr, st.Args[0])))
	case "jsonNull":
		return rt.JsonNull()
	case "bytesFromString":
		return rt.StringToBytes(asString(r.evalAtom(fr, st.Args[0])))
	case "bytesToString":
		return rt.BytesToString(r.evalAtom(fr, st.Args[0]).([]byte))
	case "bytesEqual":
		return rt.BytesEqual(r.evalAtom(fr, st.Args[0]).([]byte), r.evalAtom(fr, st.Args[1]).([]byte))
	case "uint64FromInt":
		return rt.IntToUint64(asInt64(r.evalAtom(fr, st.Args[0])))
	case "uint64ToInt":
		return rt.Uint64ToInt(r.evalAtom(fr, st.Args[0]).(uint64))
	case "print":
		fmt.Fprintln(r.stdout, evalToString(r.evalAtom(fr, st.Args[0])))
		return rt.Unit{}
	case "envArg":
		idx := asInt64(r.evalAtom(fr, st.Args[0]))
		if idx < 0 || idx >= int64(len(r.userArgs)) {
			return NoneVal(types.TString)
		}
		return SomeVal(r.userArgs[idx], types.TString)
	case "envArgs":
		items := make([]any, len(r.userArgs))
		for i, a := range r.userArgs {
			items[i] = a
		}
		return NewListVal(types.TString, items...)
	default:
		panic(fmt.Sprintf("Probatio Ire eval error: unknown builtin %q", st.Text))
	}
}

func evalMethodCall(recv any, method string, args []any, retType *types.Type) any {
	switch x := recv.(type) {
	case ListVal:
		switch method {
		case "len":
			return x.Len()
		case "get":
			return x.Get(asInt64(args[0]))
		case "append":
			return x.Append(args[0])
		case "string":
			return x.String()
		}
	case MapVal:
		switch method {
		case "len":
			return x.Len()
		case "get":
			return x.Get(asString(args[0]))
		case "has":
			return x.Has(asString(args[0]))
		case "set":
			return x.Set(asString(args[0]), args[1])
		case "string":
			return x.String()
		}
	case rt.JsonView:
		switch method {
		case "has":
			return x.Has(asString(args[0]))
		case "get":
			o := x.Get(asString(args[0]))
			if !o.Some {
				return NoneVal(types.TJsonVal)
			}
			return SomeVal(o.Val, types.TJsonVal)
		case "getString":
			o := x.GetString(asString(args[0]))
			if !o.Some {
				return NoneVal(types.TString)
			}
			return SomeVal(o.Val, types.TString)
		case "getInt":
			o := x.GetInt(asString(args[0]))
			if !o.Some {
				return NoneVal(types.TInt)
			}
			return SomeVal(o.Val, types.TInt)
		case "getBool":
			o := x.GetBool(asString(args[0]))
			if !o.Some {
				return NoneVal(types.TBool)
			}
			return SomeVal(o.Val, types.TBool)
		}
	case rt.JsonVal:
		if method == "string" {
			return x.String()
		}
	case OpaqueVal:
		switch x.FullGo {
		case "math/big.Int":
			a := x.Unwrap().(*big.Int)
			switch method {
			case "add":
				b := args[0].(OpaqueVal).Unwrap().(*big.Int)
				return OpaqueVal{TypeName: x.TypeName, FullGo: x.FullGo, IsPointer: true, Val: new(big.Int).Add(a, b), OK: true}
			case "sub":
				b := args[0].(OpaqueVal).Unwrap().(*big.Int)
				return OpaqueVal{TypeName: x.TypeName, FullGo: x.FullGo, IsPointer: true, Val: new(big.Int).Sub(a, b), OK: true}
			case "mul":
				b := args[0].(OpaqueVal).Unwrap().(*big.Int)
				return OpaqueVal{TypeName: x.TypeName, FullGo: x.FullGo, IsPointer: true, Val: new(big.Int).Mul(a, b), OK: true}
			case "cmp":
				b := args[0].(OpaqueVal).Unwrap().(*big.Int)
				return int64(a.Cmp(b))
			case "string":
				return a.String()
			}
		case "math/big.Rat":
			a := x.Unwrap().(*big.Rat)
			switch method {
			case "add":
				b := args[0].(OpaqueVal).Unwrap().(*big.Rat)
				return OpaqueVal{TypeName: x.TypeName, FullGo: x.FullGo, IsPointer: true, Val: new(big.Rat).Add(a, b), OK: true}
			case "sub":
				b := args[0].(OpaqueVal).Unwrap().(*big.Rat)
				return OpaqueVal{TypeName: x.TypeName, FullGo: x.FullGo, IsPointer: true, Val: new(big.Rat).Sub(a, b), OK: true}
			case "mul":
				b := args[0].(OpaqueVal).Unwrap().(*big.Rat)
				return OpaqueVal{TypeName: x.TypeName, FullGo: x.FullGo, IsPointer: true, Val: new(big.Rat).Mul(a, b), OK: true}
			case "quo":
				b := args[0].(OpaqueVal).Unwrap().(*big.Rat)
				var elemT *types.Type
				if retType != nil {
					elemT = retType.Elem
				}
				if b.Sign() == 0 {
					return ErrVal("division by zero", elemT)
				}
				return OkVal(OpaqueVal{TypeName: x.TypeName, FullGo: x.FullGo, IsPointer: true, Val: new(big.Rat).Quo(a, b), OK: true}, elemT)
			case "cmp":
				b := args[0].(OpaqueVal).Unwrap().(*big.Rat)
				return int64(a.Cmp(b))
			case "string":
				return a.String()
			case "ratString":
				return a.RatString()
			}
		}
	}
	panic(fmt.Sprintf("Probatio Ire eval error: unsupported method %q on %T", method, recv))
}

func evalUnaryOp(op string, inner any, xt *types.Type) any {
	if op == "!" {
		return !asBool(inner)
	}
	if op == "-" {
		if xt != nil && xt.PrimitiveKind() == types.KInt {
			return rt.SafeNeg(asInt64(inner))
		}
		if xt != nil && xt.PrimitiveKind() == types.KFloat {
			return -asFloat64(inner)
		}
		switch v := inner.(type) {
		case int64:
			return rt.SafeNeg(v)
		case NamedVal:
			if iv, ok := v.Value().(int64); ok {
				return rt.SafeNeg(iv)
			}
			return -asFloat64(v.Value())
		default:
			return -asFloat64(inner)
		}
	}
	panic(fmt.Sprintf("Probatio Ire eval error: unsupported unary op %q", op))
}

func evalBinaryOp(op string, lv, rv any, lt *types.Type) any {
	switch op {
	case "==":
		return evalEqual(lv, rv)
	case "!=":
		return !evalEqual(lv, rv)
	}
	if nv, ok := lv.(NamedVal); ok {
		lv = nv.Value()
	}
	if nv, ok := rv.(NamedVal); ok {
		rv = nv.Value()
	}
	var kind types.Kind
	hasKind := false
	if lt != nil {
		kind = lt.PrimitiveKind()
		hasKind = true
	}
	if (hasKind && kind == types.KInt) || (!hasKind && isInt64(lv)) {
		a, b := asInt64(lv), asInt64(rv)
		switch op {
		case "+":
			return rt.SafeAdd(a, b)
		case "-":
			return rt.SafeSub(a, b)
		case "*":
			return rt.SafeMul(a, b)
		case "/":
			return rt.SafeDiv(a, b)
		case "%":
			return rt.SafeMod(a, b)
		case "<":
			return a < b
		case "<=":
			return a <= b
		case ">":
			return a > b
		case ">=":
			return a >= b
		}
	}
	if kind == types.KUint64 {
		a, b := lv.(uint64), rv.(uint64)
		switch op {
		case "+":
			return a + b
		case "-":
			return a - b
		case "*":
			return a * b
		case "/":
			return a / b
		case "%":
			return a % b
		case "<":
			return a < b
		case "<=":
			return a <= b
		case ">":
			return a > b
		case ">=":
			return a >= b
		}
	}
	if kind == types.KFloat {
		a, b := asFloat64(lv), asFloat64(rv)
		switch op {
		case "+":
			return a + b
		case "-":
			return a - b
		case "*":
			return a * b
		case "/":
			return a / b
		case "<":
			return a < b
		case "<=":
			return a <= b
		case ">":
			return a > b
		case ">=":
			return a >= b
		}
	}
	if kind == types.KString {
		a, b := asString(lv), asString(rv)
		switch op {
		case "+":
			return a + b
		case "<":
			return a < b
		case "<=":
			return a <= b
		case ">":
			return a > b
		case ">=":
			return a >= b
		}
	}
	panic(fmt.Sprintf("Probatio Ire eval error: unsupported binary op %q on %T and %T", op, lv, rv))
}

func isInt64(v any) bool {
	_, ok := v.(int64)
	return ok
}

func matchPattern(subj any, p ast.Pattern) bool {
	switch p.Kind {
	case ast.PatWildcard:
		return true
	case ast.PatSome:
		return subj.(OptionVal).Some
	case ast.PatNone:
		return !subj.(OptionVal).Some
	case ast.PatOk:
		return subj.(ResultVal).IsOk
	case ast.PatErr:
		return !subj.(ResultVal).IsOk
	case ast.PatLiterals:
		lhs := subj
		if nv, ok := lhs.(NamedVal); ok {
			lhs = nv.Value()
		}
		for _, lit := range p.Literals {
			if evalEqual(lhs, evalLiteral(lit)) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func (r *runner) collectWitnessRefs(fr *frame) ([]string, []string) {
	if fr.fn == nil || !fr.fn.Decl.IsFlow {
		return nil, nil
	}
	reqs, consSet := flowInputTags(fr.fn)
	var refs []string
	var consumedToClear []string
	inReqs := make(map[string]bool, len(reqs))
	for _, req := range reqs {
		base := tagBaseName(req)
		inReqs[base] = true
		refs = append(refs, fr.reqWids[base])
		if consSet[base] {
			consumedToClear = append(consumedToClear, base)
		}
	}
	calleeConsumed := make(map[string]bool)
	for _, cname := range r.cp.CallGraph[fr.fn.Decl.Name] {
		if callee, ok := r.cp.Funcs[cname]; ok && callee.Decl.IsFlow {
			for _, c := range callee.Consumes {
				calleeConsumed[tagBaseName(c)] = true
			}
		}
	}
	for _, base := range mapKeysSorted(fr.curTags) {
		if inReqs[base] || r.cp.TagParams[base] != "" || calleeConsumed[base] {
			continue
		}
		refs = append(refs, fr.liveBare[base].id)
	}
	return refs, consumedToClear
}

func (r *runner) clearLiveTag(fr *frame, base string) {
	if !fr.curTags[base] {
		return
	}
	if r.cp.TagParams[base] != "" {
		clear(fr.liveBound[base])
		if fr.depBases[base] {
			clear(fr.liveDeps[base])
		}
	} else {
		fr.liveBare[base] = tagToken{}
	}
}

func (r *runner) clearLiveTags(fr *frame, bases []string) {
	for _, base := range bases {
		r.clearLiveTag(fr, base)
	}
}

func (r *runner) clearDeferredSlots(fr *frame, slots []checker.DeferredTagSlot, skip map[deferredKey]bool) {
	for _, slot := range slots {
		dk := deferredKey{symID: slot.SymID, base: slot.Base}
		if skip[dk] || !fr.defSet[dk] {
			continue
		}
		if r.cp.TagParams[slot.Base] != "" {
			clear(fr.defBound[dk])
			if fr.depBases[slot.Base] {
				clear(fr.defDeps[dk])
			}
		} else {
			fr.defBare[dk] = tagToken{}
		}
	}
}

func (r *runner) clearDescendants(fr *frame, parentBases, skipBases []string) {
	descs := r.cp.DescendantsOfAll(parentBases)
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
		r.clearLiveTag(fr, d)
	}
	if len(descSet) == 0 {
		return
	}
	for dk := range fr.defSet {
		if !descSet[dk.base] {
			continue
		}
		if r.cp.TagParams[dk.base] != "" {
			clear(fr.defBound[dk])
			if fr.depBases[dk.base] {
				clear(fr.defDeps[dk])
			}
		} else {
			fr.defBare[dk] = tagToken{}
		}
	}
}

func (r *runner) transferDeferredSlots(fr *frame, slots []checker.DeferredTagSlot) {
	if len(slots) > 0 {
		batchBases := make([]string, 0, len(slots))
		for _, slot := range slots {
			batchBases = append(batchBases, slot.Base)
		}
		r.clearDescendants(fr, batchBases, batchBases)
	}
	for _, slot := range slots {
		dk := deferredKey{symID: slot.SymID, base: slot.Base}
		if !fr.defSet[dk] {
			continue
		}
		if r.cp.TagParams[slot.Base] != "" {
			for k, tok := range fr.defBound[dk] {
				if fr.curTags[slot.Base] {
					if fr.liveBound[slot.Base] == nil {
						fr.liveBound[slot.Base] = make(map[string]tagToken)
					}
					fr.liveBound[slot.Base][k] = tok
				}
				delete(fr.defBound[dk], k)
				if fr.depBases[slot.Base] {
					if fr.curTags[slot.Base] {
						if fr.liveDeps[slot.Base] == nil {
							fr.liveDeps[slot.Base] = make(map[string]string)
						}
						fr.liveDeps[slot.Base][k] = fr.defDeps[dk][k]
					}
					delete(fr.defDeps[dk], k)
				}
			}
		} else {
			if fr.curTags[slot.Base] {
				fr.liveBare[slot.Base] = fr.defBare[dk]
			}
			fr.defBare[dk] = tagToken{}
		}
	}
}

func (r *runner) applyWriteInvalidation(fr *frame, winv *checker.WriteInvalidation) {
	if winv.Empty() {
		return
	}
	r.clearLiveTags(fr, winv.LiveFull)
	if len(winv.LivePrune) > 0 {
		bases := make([]string, 0, len(winv.LivePrune))
		for b := range winv.LivePrune {
			bases = append(bases, b)
		}
		sort.Strings(bases)
		for _, base := range bases {
			if !fr.curTags[base] {
				continue
			}
			deps := winv.LivePrune[base]
			if r.cp.TagParams[base] == "" || !fr.depBases[base] || len(deps) == 0 {
				r.clearLiveTag(fr, base)
				continue
			}
			depSet := make(map[string]bool, len(deps))
			for _, d := range deps {
				depSet[d] = true
			}
			for k := range fr.liveBound[base] {
				if depSet[fr.liveDeps[base][k]] {
					delete(fr.liveBound[base], k)
					delete(fr.liveDeps[base], k)
				}
			}
		}
	}
	r.clearDeferredSlots(fr, winv.Deferred, nil)
}

func (r *runner) collectFnDepBases(fi *checker.FuncInfo) map[string]bool {
	if fi == nil || fi.Decl == nil || !fi.Decl.IsFlow || r.cp == nil || r.cp.Core == nil {
		return nil
	}
	cf := r.cp.Core.Funcs[fi.Decl.Name]
	if cf == nil {
		return nil
	}
	deps := map[string]bool{}
	record := func(winv *checker.WriteInvalidation) {
		if winv == nil {
			return
		}
		for b, list := range winv.LivePrune {
			if len(list) > 0 && r.cp.TagParams[b] != "" {
				deps[b] = true
			}
		}
	}
	var walk func([]checker.CoreStmt)
	walk = func(stmts []checker.CoreStmt) {
		for i := range stmts {
			st := &stmts[i]
			if st.Op == checker.CoreOpCall || st.Op == checker.CoreOpEmit {
				record(st.WriteInvalidation)
			}
			walk(st.RHSPrep)
			walk(st.LoopPrep)
			walk(st.Body)
			walk(st.Else)
			for j := range st.Branches {
				walk(st.Branches[j].Prep)
				walk(st.Branches[j].Body)
			}
			for j := range st.Arms {
				walk(st.Arms[j].Body)
			}
		}
	}
	walk(cf.Body)
	return deps
}

func (r *runner) transitiveReadCaps(start string) []string {
	visited := map[string]bool{}
	caps := map[string]bool{}
	var dfs func(string)
	dfs = func(name string) {
		if visited[name] {
			return
		}
		visited[name] = true
		fi, ok := r.cp.Funcs[name]
		if !ok || !fi.Decl.IsFlow {
			return
		}
		for _, rc := range fi.Reads {
			caps[rc] = true
		}
		for _, cname := range r.cp.CallGraph[name] {
			dfs(cname)
		}
	}
	dfs(start)
	return mapKeysSorted(caps)
}

func (r *runner) witnessProvesText(base string) string {
	expr := r.cp.TagProves[base]
	if expr == nil {
		return ""
	}
	paramSet := make(map[string]bool)
	for _, p := range r.cp.TagParamNames[base] {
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
			if ci, ok := r.cp.Consts[x.Name]; ok && ci.Value != nil {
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

func (r *runner) paramTagKey(fr *frame, fi *checker.FuncInfo, argNames []string) string {
	vals := make([]any, len(argNames))
	for i, name := range argNames {
		idx := paramIndexByName(fi, name)
		p := &fi.Decl.Params[idx]
		vals[i] = fr.locals[r.cp.DeclSymID[p]]
	}
	return rt.CanonicalTagKey(vals...)
}

func callTagKey(fi *checker.FuncInfo, argNames []string, evalArgs []any) string {
	vals := make([]any, len(argNames))
	for i, name := range argNames {
		vals[i] = evalArgs[paramIndexByName(fi, name)]
	}
	return rt.CanonicalTagKey(vals...)
}

func paramIndexByName(fi *checker.FuncInfo, name string) int {
	for i, p := range fi.Decl.Params {
		if p.Name == name {
			return i
		}
	}
	return 0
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

func sortedCopy(in []string) []string {
	out := make([]string, len(in))
	copy(out, in)
	sort.Strings(out)
	return out
}

func mapKeysSorted(m map[string]bool) []string {
	if len(m) == 0 {
		return nil
	}
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}
