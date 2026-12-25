package codegen

import (
	"fmt"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/types"
	"sort"
	"strings"
	"unicode"
)

type exportedPureFn struct {
	ireName    string
	goName     string
	fi         *checker.FuncInfo
	unwrapRes  bool
	retOutType *types.Type // nil when void/Unit (only error returned)
}

func exportPublicIdent(name string) string {
	if name == "" {
		return "Exported"
	}
	r := []rune(name)
	r[0] = unicode.ToUpper(r[0])
	return string(r)
}

func facadeTypeSupported(t *types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case types.KUnit, types.KString, types.KInt, types.KFloat, types.KBool, types.KUint64, types.KBytes, types.KNamed, types.KJsonVal:
		return true
	case types.KOption, types.KList, types.KMap, types.KResult:
		return facadeTypeSupported(t.Elem)
	case types.KStruct:
		for _, f := range t.Fields {
			if !facadeTypeSupported(f.Type) {
				return false
			}
		}
		return true
	case types.KOpaque:
		return t.GoPkg != "" && t.GoType != ""
	default:
		return false
	}
}

func (em *emitter) collectExportedPureFuncs() ([]exportedPureFn, map[string]string) {
	reserved := map[string]bool{
		"Run":        true,
		"RunOptions": true,
		"RunResult":  true,
	}
	structGoNames := make(map[string]string, len(em.cp.StructOrder))
	for _, sname := range em.cp.StructOrder {
		cand := exportPublicIdent(sname)
		if reserved[cand] {
			cand = "Struct_" + sname
		}
		reserved[cand] = true
		structGoNames[sname] = cand
	}

	var out []exportedPureFn
	for _, name := range em.cp.FuncOrder {
		fi := em.cp.Funcs[name]
		if fi == nil || fi.Decl.IsFlow {
			continue
		}
		ok := true
		for _, pt := range fi.Params {
			if !facadeTypeSupported(pt) {
				ok = false
				break
			}
		}
		if !ok || !facadeTypeSupported(fi.Return) {
			continue
		}
		goName := exportPublicIdent(name)
		if reserved[goName] {
			goName = "Fn_" + name
		}
		reserved[goName] = true
		ef := exportedPureFn{
			ireName: name,
			goName:  goName,
			fi:      fi,
		}
		if fi.Return.Kind == types.KResult {
			ef.unwrapRes = true
			if fi.Return.Elem != nil && fi.Return.Elem.Kind != types.KUnit {
				ef.retOutType = fi.Return.Elem
			}
		} else if fi.Return.Kind != types.KUnit {
			ef.retOutType = fi.Return
		}
		out = append(out, ef)
	}
	return out, structGoNames
}

type facadeEmitter struct {
	em            *emitter
	w             bufWriter
	structGoNames map[string]string
	opaqueAliases map[string]string
	opaquePkgs    []string
	needErrors    bool
	needFmt       bool
	needJSON      bool
	needRT        bool
	needSealed    bool
	needCaps      bool
	tmpSeq        int
}

func (fe *facadeEmitter) nextTmp(prefix string) string {
	fe.tmpSeq++
	return fmt.Sprintf("_%s_%d", prefix, fe.tmpSeq)
}

func (fe *facadeEmitter) ensureOpaqueAlias(goPkg string) string {
	if a, ok := fe.opaqueAliases[goPkg]; ok {
		return a
	}
	a := fmt.Sprintf("fopkg_%d", len(fe.opaquePkgs))
	fe.opaqueAliases[goPkg] = a
	fe.opaquePkgs = append(fe.opaquePkgs, goPkg)
	return a
}

func (fe *facadeEmitter) outerGoType(t *types.Type) string {
	switch t.Kind {
	case types.KUnit:
		return "struct{}"
	case types.KString:
		return "string"
	case types.KInt:
		return "int64"
	case types.KFloat:
		return "float64"
	case types.KBool:
		return "bool"
	case types.KUint64:
		return "uint64"
	case types.KBytes:
		return "[]byte"
	case types.KJsonVal:
		fe.needJSON = true
		return "json.RawMessage"
	case types.KNamed:
		return primGoType(t.Base)
	case types.KStruct:
		return fe.structGoNames[t.Name]
	case types.KOption:
		return "*" + fe.outerGoType(t.Elem)
	case types.KList:
		return "[]" + fe.outerGoType(t.Elem)
	case types.KMap:
		return "map[string]" + fe.outerGoType(t.Elem)
	case types.KOpaque:
		alias := fe.ensureOpaqueAlias(t.GoPkg)
		if t.IsPointer {
			return "*" + alias + "." + t.GoType
		}
		return alias + "." + t.GoType
	default:
		return "any"
	}
}

func (fe *facadeEmitter) emitToInternal(inExpr string, t *types.Type, label string, zeroRet string) string {
	switch t.Kind {
	case types.KUnit:
		fe.needRT = true
		return "rt.Unit{}"
	case types.KString, types.KInt, types.KFloat, types.KBool, types.KUint64:
		return inExpr
	case types.KBytes:
		fe.needRT = true
		return fmt.Sprintf("rt.CopyBytes(%s)", inExpr)
	case types.KJsonVal:
		fe.needRT = true
		fe.needErrors = true
		tmp := fe.nextTmp("jv")
		fe.w.linef("%s := rt.ParseJsonVal(string(%s))", tmp, inExpr)
		fe.w.linef("if !%s.IsOk { return %serrors.New(%q + %s.Err) }", tmp, zeroRet, label+": ", tmp)
		return tmp + ".Val"
	case types.KNamed:
		fe.needSealed = true
		fe.needErrors = true
		tmp := fe.nextTmp("p")
		fe.w.linef("%s := sealed.Parse_%s(%s)", tmp, t.Name, inExpr)
		fe.w.linef("if !%s.IsOk { return %serrors.New(%q + %s.Err) }", tmp, zeroRet, label+": ", tmp)
		return tmp + ".Val"
	case types.KOpaque:
		fe.needSealed = true
		return fmt.Sprintf("sealed.Wrap_%s(%s)", t.Name, inExpr)
	case types.KOption:
		fe.needRT = true
		optVar := fe.nextTmp("opt")
		elemGo := goTypeInPkg(t.Elem, "sealed")
		if typeRefsSealed(t.Elem) {
			fe.needSealed = true
		}
		fe.w.linef("var %s rt.Option[%s]", optVar, elemGo)
		fe.w.linef("if %s != nil {", inExpr)
		fe.w.indent++
		inner := fe.emitToInternal("*"+inExpr, t.Elem, label, zeroRet)
		fe.w.linef("%s = rt.Some(%s)", optVar, inner)
		fe.w.indent--
		fe.w.line("}")
		return optVar
	case types.KList:
		fe.needRT = true
		elemGo := goTypeInPkg(t.Elem, "sealed")
		if typeRefsSealed(t.Elem) {
			fe.needSealed = true
		}
		sliceVar := fe.nextTmp("ls")
		idxVar := fe.nextTmp("i")
		itemVar := fe.nextTmp("it")
		fe.w.linef("%s := make([]%s, len(%s))", sliceVar, elemGo, inExpr)
		fe.w.linef("for %s, %s := range %s {", idxVar, itemVar, inExpr)
		fe.w.indent++
		conv := fe.emitToInternal(itemVar, t.Elem, label, zeroRet)
		fe.w.linef("%s[%s] = %s", sliceVar, idxVar, conv)
		fe.w.indent--
		fe.w.line("}")
		return fmt.Sprintf("rt.NewList(%s...)", sliceVar)
	case types.KMap:
		fe.needRT = true
		elemGo := goTypeInPkg(t.Elem, "sealed")
		if typeRefsSealed(t.Elem) {
			fe.needSealed = true
		}
		mapVar := fe.nextTmp("mp")
		kVar := fe.nextTmp("k")
		vVar := fe.nextTmp("v")
		fe.w.linef("%s := make(map[string]%s, len(%s))", mapVar, elemGo, inExpr)
		fe.w.linef("for %s, %s := range %s {", kVar, vVar, inExpr)
		fe.w.indent++
		conv := fe.emitToInternal(vVar, t.Elem, label, zeroRet)
		fe.w.linef("%s[%s] = %s", mapVar, kVar, conv)
		fe.w.indent--
		fe.w.line("}")
		return fmt.Sprintf("rt.Map[%s]{Entries: %s}", elemGo, mapVar)
	case types.KStruct:
		fe.needSealed = true
		var fieldArgs []string
		for _, f := range t.Fields {
			arg := fe.emitToInternal(inExpr+"."+exportPublicIdent(f.Name), f.Type, label+"."+f.Name, zeroRet)
			fieldArgs = append(fieldArgs, arg)
		}
		return fmt.Sprintf("sealed.New_Probatio_%s(%s)", t.Name, strings.Join(fieldArgs, ", "))
	default:
		return inExpr
	}
}

func (fe *facadeEmitter) emitToExternal(inExpr string, t *types.Type) string {
	switch t.Kind {
	case types.KString, types.KInt, types.KFloat, types.KBool, types.KUint64:
		return inExpr
	case types.KBytes:
		fe.needRT = true
		return fmt.Sprintf("rt.CopyBytes(%s)", inExpr)
	case types.KJsonVal:
		fe.needJSON = true
		fe.needRT = true
		return fmt.Sprintf("json.RawMessage(rt.CopyBytes(%s.Raw))", inExpr)
	case types.KNamed:
		return inExpr + ".Value()"
	case types.KOpaque:
		fe.needSealed = true
		return fmt.Sprintf("sealed.Unwrap_%s(%s)", t.Name, inExpr)
	case types.KOption:
		outVar := fe.nextTmp("oout")
		elemOuter := fe.outerGoType(t.Elem)
		fe.w.linef("var %s *%s", outVar, elemOuter)
		fe.w.linef("if %s.Some {", inExpr)
		fe.w.indent++
		valExpr := fe.emitToExternal(inExpr+".Val", t.Elem)
		vTmp := fe.nextTmp("oval")
		fe.w.linef("%s := %s", vTmp, valExpr)
		fe.w.linef("%s = &%s", outVar, vTmp)
		fe.w.indent--
		fe.w.line("}")
		return outVar
	case types.KList:
		outVar := fe.nextTmp("lout")
		elemOuter := fe.outerGoType(t.Elem)
		idxVar := fe.nextTmp("li")
		itVar := fe.nextTmp("lit")
		fe.w.linef("%s := make([]%s, len(%s.Items))", outVar, elemOuter, inExpr)
		fe.w.linef("for %s, %s := range %s.Items {", idxVar, itVar, inExpr)
		fe.w.indent++
		valExpr := fe.emitToExternal(itVar, t.Elem)
		fe.w.linef("%s[%s] = %s", outVar, idxVar, valExpr)
		fe.w.indent--
		fe.w.line("}")
		return outVar
	case types.KMap:
		outVar := fe.nextTmp("mout")
		elemOuter := fe.outerGoType(t.Elem)
		kVar := fe.nextTmp("mk")
		vVar := fe.nextTmp("mv")
		fe.w.linef("%s := make(map[string]%s, len(%s.Entries))", outVar, elemOuter, inExpr)
		fe.w.linef("for %s, %s := range %s.Entries {", kVar, vVar, inExpr)
		fe.w.indent++
		valExpr := fe.emitToExternal(vVar, t.Elem)
		fe.w.linef("%s[%s] = %s", outVar, kVar, valExpr)
		fe.w.indent--
		fe.w.line("}")
		return outVar
	case types.KStruct:
		dtoName := fe.structGoNames[t.Name]
		outVar := fe.nextTmp("sout")
		fe.w.linef("var %s %s", outVar, dtoName)
		for _, f := range t.Fields {
			fExpr := fe.emitToExternal(fmt.Sprintf("%s.Get_%s()", inExpr, f.Name), f.Type)
			fe.w.linef("%s.%s = %s", outVar, exportPublicIdent(f.Name), fExpr)
		}
		return outVar
	default:
		return inExpr
	}
}

func (em *emitter) emitFacadeFile() ([]byte, error) {
	exportedFns, structGoNames := em.collectExportedPureFuncs()
	mainFn, hasMain := em.cp.Funcs["main"]

	fe := &facadeEmitter{
		em:            em,
		structGoNames: structGoNames,
		opaqueAliases: make(map[string]string),
	}

	// Emit public struct DTOs for exported structs.
	for _, sname := range em.cp.StructOrder {
		st := em.cp.Structs[sname]
		if !facadeTypeSupported(st) {
			continue
		}
		fe.w.linef("// %s is the boundary DTO for Probatio Ire struct %s.", structGoNames[sname], sname)
		fe.w.linef("type %s struct {", structGoNames[sname])
		fe.w.indent++
		for _, f := range st.Fields {
			fe.w.linef("%s %s `json:%q`", exportPublicIdent(f.Name), fe.outerGoType(f.Type), f.Name)
		}
		fe.w.indent--
		fe.w.line("}")
		fe.w.line("")
	}

	if hasMain {
		fe.needCaps = true
		fe.needRT = true
		fe.w.line("// RunOptions configures an isolated in-memory execution of flow main.")
		fe.w.line("type RunOptions struct {")
		fe.w.indent++
		fe.w.line("Args         []string          `json:\"args,omitempty\"`")
		fe.w.line("Files        map[string][]byte `json:\"files,omitempty\"`")
		fe.w.line("TraceEnabled bool              `json:\"trace_enabled,omitempty\"`")
		fe.w.indent--
		fe.w.line("}")
		fe.w.line("")
		fe.w.line("// RunResult holds the in-memory plan JSON, optional trace JSON, and captured print output.")
		fe.w.line("type RunResult struct {")
		fe.w.indent++
		fe.w.line("PlanJSON  []byte `json:\"plan_json,omitempty\"`")
		fe.w.line("TraceJSON []byte `json:\"trace_json,omitempty\"`")
		fe.w.line("Stdout    string `json:\"stdout,omitempty\"`")
		fe.w.indent--
		fe.w.line("}")
		fe.w.line("")

		prods := sortedCopy(mainFn.Produces)
		discards := ""
		for range prods {
			discards += ", _"
		}
		fe.w.line("// Run executes flow main in memory without touching the host filesystem.")
		fe.w.line("func Run(opts RunOptions) (RunResult, error) {")
		fe.w.indent++
		fe.w.line("raw, err := caps.RunMemory(caps.MemoryRunOptions{")
		fe.w.indent++
		fe.w.line("Args:         opts.Args,")
		fe.w.line("Files:        opts.Files,")
		fe.w.line("TraceEnabled: opts.TraceEnabled,")
		fe.w.indent--
		fe.w.line("}, func(wcap caps.Cap_main) rt.Result[rt.Unit] {")
		fe.w.indent++
		if mainFn.Return.Kind == types.KResult {
			fe.w.linef("res%s := wf_main(wcap)", discards)
			fe.w.line("return res")
		} else {
			fe.w.linef("_%s = wf_main(wcap)", discards)
			fe.w.line("return rt.Ok(rt.Unit{})")
		}
		fe.w.indent--
		fe.w.line("})")
		fe.w.line("if err != nil {")
		fe.w.indent++
		fe.w.line("return RunResult{}, err")
		fe.w.indent--
		fe.w.line("}")
		fe.w.line("return RunResult{")
		fe.w.indent++
		fe.w.line("PlanJSON:  raw.PlanJSON,")
		fe.w.line("TraceJSON: raw.TraceJSON,")
		fe.w.line("Stdout:    raw.Stdout,")
		fe.w.indent--
		fe.w.line("}, nil")
		fe.w.indent--
		fe.w.line("}")
		fe.w.line("")
	}

	for _, ef := range exportedFns {
		fe.needFmt = true
		var params []string
		for i, p := range ef.fi.Decl.Params {
			params = append(params, fmt.Sprintf("arg_%d %s", i, fe.outerGoType(ef.fi.Params[i])))
			_ = p
		}
		var retSig string
		var zeroRet string
		if ef.retOutType != nil {
			outGo := fe.outerGoType(ef.retOutType)
			retSig = fmt.Sprintf("(out %s, err error)", outGo)
			zeroRet = "out, "
		} else {
			retSig = "(err error)"
			zeroRet = ""
		}
		fe.w.linef("// %s validates boundary inputs and invokes pure Probatio Ire function %s.", ef.goName, ef.ireName)
		fe.w.linef("func %s(%s) %s {", ef.goName, strings.Join(params, ", "), retSig)
		fe.w.indent++
		fe.w.line("defer func() {")
		fe.w.indent++
		fe.w.line("if r := recover(); r != nil {")
		fe.w.indent++
		fe.w.line(`err = fmt.Errorf("probatio-ire panic: %v", r)`)
		fe.w.indent--
		fe.w.line("}")
		fe.w.indent--
		fe.w.line("}()")

		var callArgs []string
		for i, p := range ef.fi.Decl.Params {
			conv := fe.emitToInternal(fmt.Sprintf("arg_%d", i), ef.fi.Params[i], p.Name, zeroRet)
			callArgs = append(callArgs, conv)
		}
		if ef.unwrapRes {
			fe.needErrors = true
			fe.w.linef("_res := wf_%s(%s)", ef.ireName, strings.Join(callArgs, ", "))
			fe.w.line("if !_res.IsOk {")
			fe.w.indent++
			if ef.retOutType != nil {
				fe.w.line("return out, errors.New(_res.Err)")
			} else {
				fe.w.line("return errors.New(_res.Err)")
			}
			fe.w.indent--
			fe.w.line("}")
			if ef.retOutType != nil {
				outExpr := fe.emitToExternal("_res.Val", ef.retOutType)
				fe.w.linef("return %s, nil", outExpr)
			} else {
				fe.w.line("return nil")
			}
		} else if ef.retOutType != nil {
			fe.w.linef("_raw := wf_%s(%s)", ef.ireName, strings.Join(callArgs, ", "))
			outExpr := fe.emitToExternal("_raw", ef.retOutType)
			fe.w.linef("return %s, nil", outExpr)
		} else {
			fe.w.linef("_ = wf_%s(%s)", ef.ireName, strings.Join(callArgs, ", "))
			fe.w.line("return nil")
		}
		fe.w.indent--
		fe.w.line("}")
		fe.w.line("")
	}

	sort.Strings(fe.opaquePkgs)
	pkgName := em.emitOpts.PackageName
	if pkgName == "" {
		pkgName = "main"
	}
	var out bufWriter
	out.line("// Code generated by Probatio Ire (probatio-ire) compiler. DO NOT EDIT.")
	out.linef("package %s", pkgName)
	out.line("")
	if fe.needJSON || fe.needErrors || fe.needFmt || fe.needRT || fe.needSealed || fe.needCaps || len(fe.opaquePkgs) > 0 {
		out.line("import (")
		out.indent++
		if fe.needJSON {
			out.line(`"encoding/json"`)
		}
		if fe.needErrors {
			out.line(`"errors"`)
		}
		if fe.needFmt {
			out.line(`"fmt"`)
		}
		for _, pkg := range fe.opaquePkgs {
			out.linef("%s %q", fe.opaqueAliases[pkg], pkg)
		}
		if fe.needRT {
			out.linef("rt %q", em.modulePath+"/rt")
		}
		if fe.needSealed {
			out.linef("sealed %q", em.modulePath+"/internal/sealed")
		}
		if fe.needCaps {
			out.linef("caps %q", em.modulePath+"/internal/sealed/caps")
		}
		out.indent--
		out.line(")")
		out.line("")
	}
	out.buf.Write(fe.w.buf.Bytes())
	return out.formatGo("facade.go")
}
