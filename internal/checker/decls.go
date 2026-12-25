package checker

import (
	"fmt"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/types"
)

func (ec *envChecker) collectNames(prog *ast.Program) {
	typeNames := make(map[string]ast.Pos)
	valueNames := make(map[string]ast.Pos)
	regType := func(name string, pos ast.Pos) bool {
		if isBuiltinTypeName(name) {
			ec.err(pos, "E_REDECL", "name", diag.CatCodeFix, name, "", "cannot redefine built-in type %q", name)
			return false
		}
		if prev, dup := typeNames[name]; dup {
			ec.err(pos, "E_REDECL", "name", diag.CatCodeFix, name, "", "duplicate declaration of %q (first at %s:%d)", name, prev.File, prev.Line)
			return false
		}
		typeNames[name] = pos
		return true
	}
	regVal := func(name string, pos ast.Pos) bool {
		if isBuiltinValueName(name) {
			ec.err(pos, "E_REDECL", "name", diag.CatCodeFix, name, "", "cannot redefine built-in identifier %q", name)
			return false
		}
		if prev, dup := valueNames[name]; dup {
			ec.err(pos, "E_REDECL", "name", diag.CatCodeFix, name, "", "duplicate declaration of %q (first at %s:%d)", name, prev.File, prev.Line)
			return false
		}
		valueNames[name] = pos
		return true
	}

	seenSchemaFile := make(map[string]string)
	for _, f := range prog.Files {
		for _, d := range f.Decls {
			switch x := d.(type) {
			case *ast.ImportDecl:
				// Already expanded by parser.ResolveImports.
			case *ast.OpaqueTypeDecl:
				if regType(x.Name, x.Pos) {
					if !isValidGoImportPath(x.GoPkg) || isForbiddenOpaquePkg(x.GoPkg) {
						ec.err(x.Pos, "E_FFI_PKG", "ffi", diag.CatContractChange, x.Name,
							"Specify a valid non-forbidden Go standard library import path",
							"invalid or forbidden opaque Go import path %q", x.GoPkg)
					}
					if x.IsPointer && !types.IsCloneableOpaquePtr(x.GoPkg, x.GoType) {
						ec.err(x.Pos, "E_FFI_OPAQUE_PTR", "ffi", diag.CatContractChange, x.Name,
							"Wrap by value or use a clone-verified pointer type (*\"math/big\".Int, *\"math/big\".Rat, *\"math/big\".Float, *\"regexp\".Regexp)",
							"pointer opaque type *%s.%s cannot be safely deep-copied across the FFI boundary", x.GoPkg, x.GoType)
					} else if !x.IsPointer && !isAllowedImmutableOpaqueValue(x.GoPkg, x.GoType) {
						ec.err(x.Pos, "E_FFI_OPAQUE_MUTABLE", "ffi", diag.CatContractChange, x.Name,
							"Use an allowlisted immutable value opaque type (time.Time, time.Duration, net/netip.Addr, net/netip.AddrPort, net/netip.Prefix) or a clone-verified pointer wrapper",
							"non-pointer opaque type %s.%s is not in the immutable value opaque allowlist", x.GoPkg, x.GoType)
					}
					ec.cp.Opaques[x.Name] = &types.Type{
						Kind:      types.KOpaque,
						Name:      x.Name,
						GoPkg:     x.GoPkg,
						GoType:    x.GoType,
						IsPointer: x.IsPointer,
					}
					ec.cp.OpaqueOrder = append(ec.cp.OpaqueOrder, x.Name)
					ec.cp.OpaqueFromStdlib[x.Name] = f.IsStdlib
				}
			case *ast.TypeDecl:
				if regType(x.Name, x.Pos) {
					ec.cp.Types[x.Name] = &types.Type{Kind: types.KNamed, Name: x.Name}
					ec.cp.TypeOrder = append(ec.cp.TypeOrder, x.Name)
				}
			case *ast.StructDecl:
				if regType(x.Name, x.Pos) {
					ec.cp.Structs[x.Name] = &types.Type{Kind: types.KStruct, Name: x.Name, FieldMap: make(map[string]types.StructField)}
					ec.cp.StructOrder = append(ec.cp.StructOrder, x.Name)
				}
			case *ast.SchemaDecl:
				if regType(x.Name, x.Pos) {
					clean := filepath.Clean(x.File)
					if prev, dup := seenSchemaFile[clean]; dup {
						ec.err(x.Pos, "E_SCHEMA_ALIAS", "schema", diag.CatContractChange, x.Name,
							"Merge both schemas or bind them to separate JSON files",
							"schema %q binds the same file %q as schema %q", x.Name, clean, prev)
					} else {
						seenSchemaFile[clean] = x.Name
					}
					ec.cp.Schemas[x.Name] = &SchemaInfo{Name: x.Name, File: clean, Pos: x.Pos, FieldMap: make(map[string]SchemaField)}
					ec.cp.SchemaOrder = append(ec.cp.SchemaOrder, x.Name)
				}
			case *ast.TagDecl:
				if ec.cp.Tags[x.Name] {
					ec.err(x.Pos, "E_REDECL", "tag", diag.CatCodeFix, x.Name, "", "duplicate tag %q", x.Name)
				} else {
					ec.cp.Tags[x.Name] = true
					ec.cp.TagDecls[x.Name] = x
					var pnames []string
					seenP := map[string]bool{}
					for _, tp := range x.Params {
						if seenP[tp.Name] {
							ec.err(x.Pos, "E_REDECL", "tag", diag.CatCodeFix, x.Name, "", "duplicate parameter %q in tag %q", tp.Name, x.Name)
							continue
						}
						seenP[tp.Name] = true
						pnames = append(pnames, tp.Name)
					}
					if len(pnames) == 0 && x.Param != "" {
						pnames = []string{x.Param}
					}
					ec.cp.TagParamNames[x.Name] = pnames
					ec.cp.TagParams[x.Name] = strings.Join(pnames, ", ")
					label := x.Name
					if len(pnames) > 0 {
						label = x.Name + "(" + strings.Join(pnames, ", ") + ")"
					}
					ec.cp.TagOrder = append(ec.cp.TagOrder, label)
				}
			case *ast.InvariantDecl:
				if _, dup := ec.cp.Invariants[x.Name]; dup {
					ec.err(x.Pos, "E_REDECL", "invariant", diag.CatCodeFix, x.Name, "", "duplicate invariant %q", x.Name)
				} else {
					ec.cp.Invariants[x.Name] = &InvariantInfo{Decl: x}
					ec.cp.InvariantOrder = append(ec.cp.InvariantOrder, x.Name)
				}
			case *ast.ConstDecl:
				if regVal(x.Name, x.Pos) {
					ec.cp.Consts[x.Name] = &ConstInfo{Name: x.Name, Decl: x}
					ec.cp.ConstOrder = append(ec.cp.ConstOrder, x.Name)
				}
			case *ast.ExternDecl:
				if regVal(x.LocalName, x.Pos) {
					ec.cp.Externs[x.LocalName] = &ExternInfo{Decl: x, FromStdlib: f.IsStdlib}
					ec.cp.ExternOrder = append(ec.cp.ExternOrder, x.LocalName)
				}
			case *ast.FuncDecl:
				if regVal(x.Name, x.Pos) {
					ec.cp.Funcs[x.Name] = &FuncInfo{Decl: x}
					ec.cp.FuncOrder = append(ec.cp.FuncOrder, x.Name)
				}
			}
		}
	}
}

func (ec *envChecker) resolveDeclarations(prog *ast.Program) {
	// 1. Named type declarations
	for _, f := range prog.Files {
		for _, d := range f.Decls {
			td, ok := d.(*ast.TypeDecl)
			if !ok {
				continue
			}
			t := ec.cp.Types[td.Name]
			if t == nil {
				continue
			}
			ec.populateNamedType(t, td.Body, td.Name)
		}
	}
	// 2. Struct declarations
	for _, f := range prog.Files {
		for _, d := range f.Decls {
			sd, ok := d.(*ast.StructDecl)
			if !ok {
				continue
			}
			st := ec.cp.Structs[sd.Name]
			if st == nil {
				continue
			}
			for _, fld := range sd.Fields {
				if _, dup := st.FieldMap[fld.Name]; dup {
					ec.err(fld.Pos, "E_DUP_FIELD", "struct", diag.CatCodeFix, sd.Name, "", "duplicate field %q in struct %s", fld.Name, sd.Name)
					continue
				}
				ft := ec.resolveTypeRef(fld.Type, sd.Name+"_"+fld.Name)
				sf := types.StructField{Name: fld.Name, Type: ft}
				st.Fields = append(st.Fields, sf)
				st.FieldMap[fld.Name] = sf
			}
		}
	}
	// Check for direct recursive struct value cycles (invalid in Go value structs).
	for _, name := range ec.cp.StructOrder {
		if ec.hasStructCycle(name, name, make(map[string]bool)) {
			ec.err(ast.Pos{}, "E_RECURSIVE_STRUCT", "struct", diag.CatCodeFix, name,
				"Break the cycle using List<T> or Map<string, T>",
				"struct %q contains itself directly by value", name)
		}
	}
	// 3. Schema declarations
	for _, f := range prog.Files {
		for _, d := range f.Decls {
			sd, ok := d.(*ast.SchemaDecl)
			if !ok {
				continue
			}
			sc := ec.cp.Schemas[sd.Name]
			if sc == nil {
				continue
			}
			for _, fld := range sd.Fields {
				if _, dup := sc.FieldMap[fld.Name]; dup {
					ec.err(fld.Pos, "E_DUP_FIELD", "schema", diag.CatCodeFix, sd.Name, "", "duplicate schema path %q in %s", fld.Name, sd.Name)
					continue
				}
				hint := sd.Name + "_" + strings.ReplaceAll(fld.Name, ".", "_")
				ft := ec.resolveTypeRef(fld.Type, hint)
				if !isSchemaSupportedType(ft) {
					ec.err(fld.Pos, "E_SCHEMA_TYPE", "schema", diag.CatCodeFix, sd.Name+"."+fld.Name,
						"Use string, int, float64, bool, named union/refined types, or optional (?) forms in schema fields",
						"unsupported schema field type %s", ft.String())
					continue
				}
				sf := SchemaField{Path: fld.Name, Type: ft, Optional: ft.Kind == types.KOption, Pos: fld.Pos}
				sc.Fields = append(sc.Fields, sf)
				sc.FieldMap[fld.Name] = sf
			}
			for i := 0; i < len(sc.Fields); i++ {
				for j := 0; j < len(sc.Fields); j++ {
					if i == j {
						continue
					}
					if strings.HasPrefix(sc.Fields[j].Path, sc.Fields[i].Path+".") {
						ec.err(sc.Fields[j].Pos, "E_SCHEMA_OVERLAP", "schema", diag.CatCodeFix, sd.Name,
							"Remove the overlapping scalar/object prefix path",
							"schema %s declares overlapping paths %q and %q", sd.Name, sc.Fields[i].Path, sc.Fields[j].Path)
					}
				}
			}
		}
	}
	// 4. Extern declarations
	for _, name := range ec.cp.ExternOrder {
		ei := ec.cp.Externs[name]
		d := ei.Decl
		if !isValidGoImportPath(d.GoPkg) || isForbiddenFFIPkg(d.GoPkg) {
			ec.err(d.Pos, "E_FFI_PKG", "ffi", diag.CatContractChange, d.LocalName,
				"Specify a valid non-forbidden Go standard library import path (e.g. strings, os, path/filepath)",
				"invalid or forbidden extern Go import path %q", d.GoPkg)
		}
		for _, p := range d.Params {
			pt := ec.resolveTypeRef(p.Type, d.LocalName+"_"+p.Name)
			if !isFFIParamType(pt) {
				ec.err(p.Pos, "E_FFI_TYPE", "ffi", diag.CatContractChange, d.LocalName,
					"Pass primitives, bytes, uint64, List<T>, Map<string, V>, opaque types, or named refined types",
					"unsupported extern parameter type %s", pt.String())
			} else if !isSupportedExternContainerIntHint(pt, p.GoType) {
				ec.err(p.Pos, "E_FFI_TYPE", "ffi", diag.CatContractChange, d.LocalName,
					"Use default int or int64 elements for extern List<T> and Map<string, V> parameters",
					"unsupported extern container Go integer type hint %q for parameter type %s", p.GoType, pt.String())
			}
			ei.Params = append(ei.Params, pt)
		}
		if d.Return == nil {
			ei.Return = types.TUnit
		} else {
			rt := ec.resolveTypeRef(d.Return, d.LocalName+"_ret")
			retValid := true
			switch d.LiftMode {
			case "error":
				if rt.Kind != types.KResult || (rt.Elem.Kind != types.KUnit && rt.Elem.Kind != types.KNamed && !isFFIValueType(rt.Elem)) {
					retValid = false
					ec.err(d.Return.Pos, "E_FFI_LIFT", "ffi", diag.CatContractChange, d.LocalName,
						"Use `-> Result<T, Error> from error` where T is Unit, a refined type, primitive, bytes, uint64, List, Map, or opaque type",
						"invalid return type %s for `from error` lifting", rt.String())
				}
			case "bool":
				if rt.Kind != types.KOption || !isFFIValueType(rt.Elem) {
					retValid = false
					ec.err(d.Return.Pos, "E_FFI_LIFT", "ffi", diag.CatContractChange, d.LocalName,
						"Use `-> Option<T> from bool` (or `T? from bool`) where T is a primitive, bytes, uint64, List, Map, or opaque type",
						"invalid return type %s for `from bool` lifting", rt.String())
				}
			default:
				if rt.Kind == types.KNamed {
					retValid = false
					ec.err(d.Return.Pos, "E_FFI_REFINED_RET", "ffi", diag.CatContractChange, d.LocalName,
						fmt.Sprintf("Declare the return type as Result<%s, Error> so runtime boundary parsing runs automatically", rt.Name),
						"extern %q cannot return refined type %s directly without boundary validation", d.LocalName, rt.Name)
				} else if !isFFIReturnType(rt) {
					retValid = false
					ec.err(d.Return.Pos, "E_FFI_TYPE", "ffi", diag.CatContractChange, d.LocalName,
						"Return Unit, string, int, float64, bool, bytes, uint64, List, Map, opaque type, Result<RefinedType, Error>, or add `from error` / `from bool`",
						"unsupported extern return type %s", rt.String())
				}
			}
			if retValid && !isSupportedExternContainerIntHint(rt, d.ReturnGoType) {
				ec.err(d.Return.Pos, "E_FFI_TYPE", "ffi", diag.CatContractChange, d.LocalName,
					"Use default int or int64 elements for extern List<T> and Map<string, V> return types",
					"unsupported extern container Go integer type hint %q for return type %s", d.ReturnGoType, rt.String())
			}
			ei.Return = rt
		}
	}
	// 4b. Validate tag `scoped under` hierarchy and build transitive descendant closure
	ec.buildTagScopeGraph()

	// 5. Function and flow signatures & capabilities
	for _, name := range ec.cp.FuncOrder {
		fi := ec.cp.Funcs[name]
		d := fi.Decl
		seenParam := make(map[string]bool)
		for _, p := range d.Params {
			if seenParam[p.Name] {
				ec.err(p.Pos, "E_DUP_PARAM", "name", diag.CatCodeFix, d.Name, "", "duplicate parameter %q", p.Name)
			}
			seenParam[p.Name] = true
			pt := ec.resolveTypeRef(p.Type, d.Name+"_"+p.Name)
			fi.Params = append(fi.Params, pt)
		}
		if d.Return == nil {
			fi.Return = types.TUnit
		} else {
			fi.Return = ec.resolveTypeRef(d.Return, d.Name+"_ret")
		}
		if d.Name == "main" {
			if !d.IsFlow {
				ec.err(d.Pos, "E_MAIN_SIG", "entry", diag.CatCodeFix, "main", "Declare entry point as `flow main() -> Result<Unit, Error>` or `flow main()`", "main must be declared as a 'flow', not pure 'fn'")
			}
			if len(fi.Params) != 0 {
				ec.err(d.Pos, "E_MAIN_SIG", "entry", diag.CatCodeFix, "main", "Use envArg(i) to inspect CLI arguments inside flow main", "main must take 0 parameters")
			}
			if fi.Return.Kind != types.KUnit && !(fi.Return.Kind == types.KResult && fi.Return.Elem.Kind == types.KUnit) {
				ec.err(d.Pos, "E_MAIN_SIG", "entry", diag.CatCodeFix, "main", "Return Unit or Result<Unit, Error> from main", "main must return Unit or Result<Unit, Error>, got %s", fi.Return.String())
			}
			if len(d.Requires) > 0 {
				ec.err(d.Pos, "E_MAIN_SIG", "entry", diag.CatContractChange, "main", "Establish required proof tags inside main() by calling producing flows instead of declaring `requires` on main()", "entry flow main() cannot declare unproved `requires` tags (%s)", strings.Join(d.Requires, ", "))
			}
			if len(d.Consumes) > 0 {
				ec.err(d.Pos, "E_MAIN_SIG", "entry", diag.CatContractChange, "main", "Establish consumed proof tags inside main() by calling producing flows instead of declaring `consumes` on main()", "entry flow main() cannot declare unproved `consumes` tags (%s)", strings.Join(d.Consumes, ", "))
			}
		}
		for _, r := range d.Reads {
			if ec.validateCapRef(r, d.Name) {
				fi.Reads = append(fi.Reads, capString(r))
			}
		}
		for _, w := range d.Writes {
			if ec.validateCapRef(w, d.Name) {
				fi.Writes = append(fi.Writes, capString(w))
			}
		}
		paramTypes := make(map[string]*types.Type, len(d.Params))
		for i, p := range d.Params {
			if i < len(fi.Params) {
				paramTypes[p.Name] = fi.Params[i]
			} else {
				paramTypes[p.Name] = types.TInvalid
			}
		}
		resolveTagParamTypes := func(base string) []*types.Type {
			if cached, ok := ec.cp.TagParamTypes[base]; ok {
				return cached
			}
			td := ec.cp.TagDecls[base]
			if td == nil || len(td.Params) == 0 {
				ec.cp.TagParamTypes[base] = nil
				return nil
			}
			pts := make([]*types.Type, len(td.Params))
			for i, tp := range td.Params {
				if tp.Type != nil {
					pts[i] = ec.resolveTypeRef(tp.Type, fmt.Sprintf("__tag_%s_%s", base, tp.Name))
				}
			}
			ec.cp.TagParamTypes[base] = pts
			return pts
		}
		validateTagClause := func(clause string, refs []string) []string {
			seenBase := make(map[string]bool, len(refs))
			var out []string
			for _, ref := range refs {
				base := TagBaseName(ref)
				args := TagArgNames(ref)
				if !ec.cp.Tags[base] {
					ec.err(d.Pos, "E_UNKNOWN_TAG", "tag", diag.CatCodeFix, d.Name, fmt.Sprintf("Declare `tag %s` at top level", ref), "unknown proof tag %q in %s clause", ref, clause)
					continue
				}
				wantNames := ec.cp.TagParamNames[base]
				if len(args) != len(wantNames) {
					if len(wantNames) == 0 {
						ec.err(d.Pos, "E_TAG_ARITY", "tag", diag.CatCodeFix, d.Name, fmt.Sprintf("Use bare tag `%s %s` without arguments", clause, base), "proof tag %q in %s clause does not accept parameters", base, clause)
					} else {
						ec.err(d.Pos, "E_TAG_ARITY", "tag", diag.CatCodeFix, d.Name, fmt.Sprintf("Pass %d binding parameter(s), e.g. `%s %s(%s)`", len(wantNames), clause, base, strings.Join(wantNames, ", ")), "proof tag %q in %s clause expects %d binding parameter(s), got %d", base, clause, len(wantNames), len(args))
					}
					continue
				}
				wantTypes := resolveTagParamTypes(base)
				badArg := false
				for i, arg := range args {
					gotT, exists := paramTypes[arg]
					if !exists {
						ec.err(d.Pos, "E_UNKNOWN_TAG_ARG", "tag", diag.CatCodeFix, d.Name, fmt.Sprintf("Bind %s(...) to declared parameters of flow %q", base, d.Name), "parameter %q referenced in `%s %s` is not a parameter of flow %q", arg, clause, ref, d.Name)
						badArg = true
						continue
					}
					if i < len(wantTypes) && wantTypes[i] != nil && wantTypes[i].Kind != types.KInvalid && gotT.Kind != types.KInvalid && !types.Equal(gotT, wantTypes[i]) {
						ec.err(d.Pos, "E_TAG_ARG_TYPE", "tag", diag.CatCodeFix, d.Name, fmt.Sprintf("Pass a parameter of type %s at position %d of %s", wantTypes[i].String(), i+1, base), "parameter %q has type %s, expected %s for tag `%s` parameter %q", arg, gotT.String(), wantTypes[i].String(), base, wantNames[i])
						badArg = true
					}
				}
				if badArg {
					continue
				}
				if seenBase[base] {
					ec.err(d.Pos, "E_DUP_TAG", "tag", diag.CatCodeFix, d.Name, fmt.Sprintf("List tag %q at most once in `%s`", base, clause), "duplicate proof tag %q in %s clause", base, clause)
					continue
				}
				seenBase[base] = true
				out = append(out, ref)
			}
			return out
		}
		fi.Requires = validateTagClause("requires", d.Requires)
		fi.Consumes = validateTagClause("consumes", d.Consumes)
		fi.Produces = validateTagClause("produces", d.Produces)
		reqBases := make(map[string]bool, len(fi.Requires))
		for _, r := range fi.Requires {
			reqBases[TagBaseName(r)] = true
		}
		for _, c := range fi.Consumes {
			if reqBases[TagBaseName(c)] {
				ec.err(d.Pos, "E_DUPLICATE_TAG", "flow-order", diag.CatContractChange, d.Name,
					"Declare a proof tag in either `requires` (borrowed) or `consumes` (single-use), not both",
					"flow %q lists proof tag %q in both `requires` and `consumes`", d.Name, TagBaseName(c))
			}
		}
	}
	ec.checkTagScopeProduceContracts()
	for _, f := range prog.Files {
		for _, td := range f.Terminals {
			if td == nil {
				continue
			}
			seen := make(map[string]bool, len(td.Tags))
			norm := make([]string, 0, len(td.Tags))
			valid := true
			for _, raw := range td.Tags {
				base := TagBaseName(raw)
				if !ec.cp.Tags[base] {
					ec.err(td.Pos, "E_UNKNOWN_TAG", "tag", diag.CatCodeFix, base,
						fmt.Sprintf("Declare `tag %s` at top level", base),
						"unknown proof tag %q in terminal declaration", raw)
					valid = false
					continue
				}
				if !seen[base] {
					seen[base] = true
					norm = append(norm, base)
				}
			}
			if valid {
				sort.Strings(norm)
				ec.cp.Terminals = append(ec.cp.Terminals, norm)
			}
		}
	}
}

func (ec *envChecker) hasStructCycle(root, cur string, visiting map[string]bool) bool {
	st := ec.cp.Structs[cur]
	if st == nil {
		return false
	}
	visiting[cur] = true
	for _, f := range st.Fields {
		ft := f.Type
		for ft != nil && (ft.Kind == types.KOption || ft.Kind == types.KResult) {
			ft = ft.Elem
		}
		if ft.Kind == types.KStruct {
			if ft.Name == root {
				return true
			}
			if !visiting[ft.Name] && ec.hasStructCycle(root, ft.Name, visiting) {
				return true
			}
		}
	}
	delete(visiting, cur)
	return false
}

func (ec *envChecker) validateCapRef(c ast.CapRef, fnName string) bool {
	sc, ok := ec.cp.Schemas[c.Schema]
	if !ok {
		ec.err(c.Pos, "E_UNKNOWN_SCHEMA", "capability", diag.CatContractChange, fnName,
			fmt.Sprintf("Declare `schema %s @ \"file.json\" { ... }`", c.Schema),
			"unknown schema %q in capability clause", c.Schema)
		return false
	}
	if c.Key == "" {
		return true
	}
	if _, exact := sc.FieldMap[c.Key]; exact {
		return true
	}
	prefix := c.Key + "."
	for path := range sc.FieldMap {
		if strings.HasPrefix(path, prefix) {
			return true
		}
	}
	ec.err(c.Pos, "E_UNKNOWN_KEY", "capability", diag.CatContractChange, fnName,
		fmt.Sprintf("Check schema %s fields before adding capability %s.%s", c.Schema, c.Schema, c.Key),
		"schema %s has no field or subtree %q", c.Schema, c.Key)
	return false
}

func (ec *envChecker) populateNamedType(t *types.Type, ref *ast.TypeRef, owner string) {
	if ref.Optional {
		ec.err(ref.Pos, "E_TYPE_DEF", "type", diag.CatCodeFix, owner, "Apply '?' at field or parameter use sites instead of the base type declaration", "named type %q cannot be optional at top level", owner)
	}
	switch ref.Kind {
	case ast.TypeUnion:
		t.IsUnion = true
		seen := make(map[string]bool)
		if len(ref.Literals) == 0 {
			ec.err(ref.Pos, "E_EMPTY_UNION", "type", diag.CatCodeFix, owner, "", "union type %q must contain at least one literal", owner)
			return
		}
		if ref.Literals[0].Kind == ast.LitString {
			t.Base = types.KString
		} else {
			t.Base = types.KInt
		}
		for _, lit := range ref.Literals {
			key := types.FormatLiteral(lit)
			if seen[key] {
				ec.err(lit.Pos, "E_DUP_UNION", "type", diag.CatCodeFix, owner, "", "duplicate union literal %s in %s", key, owner)
				continue
			}
			seen[key] = true
			t.Literals = append(t.Literals, lit)
		}
	case ast.TypeRefined:
		switch ref.Name {
		case "string":
			t.Base = types.KString
		case "int":
			t.Base = types.KInt
		case "float64":
			t.Base = types.KFloat
		default:
			ec.err(ref.Pos, "E_REFINE_BASE", "type", diag.CatCodeFix, owner, "Only string, int, and float64 support 'where' constraints", "cannot refine base type %q", ref.Name)
			t.Base = types.KString
			return
		}
		t.CompiledRE = make(map[int]*regexp.Regexp)
		for i, c := range ref.Constraints {
			switch c.Kind {
			case "nonempty", "contains", "prefix", "suffix":
				if t.Base != types.KString {
					ec.err(c.Pos, "E_CONSTRAINT_TYPE", "type", diag.CatCodeFix, owner, "", "constraint %q is only valid on string types", c.Kind)
				}
			case "len":
				if t.Base != types.KString {
					ec.err(c.Pos, "E_CONSTRAINT_TYPE", "type", diag.CatCodeFix, owner, "", "constraint 'len' is only valid on string types")
				} else if c.IsFloat {
					ec.err(c.Pos, "E_CONSTRAINT_TYPE", "type", diag.CatCodeFix, owner, "Use integer bounds for len(min..max)", "constraint 'len' requires integer bounds, got %s", types.FormatConstraint(c))
				} else if c.MinInt < 0 || c.MinInt > c.MaxInt {
					ec.err(c.Pos, "E_CONSTRAINT_RANGE", "type", diag.CatCodeFix, owner, "", "invalid length range %d..%d", c.MinInt, c.MaxInt)
				}
			case "pattern":
				if t.Base != types.KString {
					ec.err(c.Pos, "E_CONSTRAINT_TYPE", "type", diag.CatCodeFix, owner, "", "constraint 'pattern' is only valid on string types")
				} else {
					re, err := regexp.Compile(c.Arg)
					if err != nil {
						ec.err(c.Pos, "E_BAD_REGEX", "type", diag.CatCodeFix, owner, "", "invalid regex %q: %v", c.Arg, err)
					} else {
						t.CompiledRE[i] = re
					}
				}
			case "range":
				if t.Base != types.KInt && t.Base != types.KFloat {
					ec.err(c.Pos, "E_CONSTRAINT_TYPE", "type", diag.CatCodeFix, owner, "", "numeric range is only valid on int or float64")
				} else if t.Base == types.KInt && c.IsFloat {
					ec.err(c.Pos, "E_CONSTRAINT_TYPE", "type", diag.CatCodeFix, owner, "Use integer bounds for int range (e.g. 1..10)", "int range requires integer bounds, got %s", types.FormatConstraint(c))
				} else if (c.IsFloat && c.MinFlt > c.MaxFlt) || (!c.IsFloat && c.MinInt > c.MaxInt) {
					ec.err(c.Pos, "E_CONSTRAINT_RANGE", "type", diag.CatCodeFix, owner, "", "range lower bound exceeds upper bound in %s", types.FormatConstraint(c))
				}
			}
			t.Constraints = append(t.Constraints, c)
		}
	case ast.TypeNamed:
		// Distinct nominal wrapper around a primitive (e.g. type UserId = string)
		switch ref.Name {
		case "string":
			t.Base = types.KString
		case "int":
			t.Base = types.KInt
		case "float64":
			t.Base = types.KFloat
		default:
			ec.err(ref.Pos, "E_TYPE_DEF", "type", diag.CatCodeFix, owner, "Define named types over string, int, float64, a literal union, or a 'where' refinement", "unsupported type definition target %q", ref.Name)
		}
	default:
		ec.err(ref.Pos, "E_TYPE_DEF", "type", diag.CatCodeFix, owner, "", "generic type aliases are not supported in 'type' declarations")
	}
}

func (ec *envChecker) resolveTypeRef(ref *ast.TypeRef, synthHint string) *types.Type {
	if ref == nil {
		return types.TInvalid
	}
	var out *types.Type
	switch ref.Kind {
	case ast.TypeNamed:
		switch ref.Name {
		case "Unit":
			out = types.TUnit
		case "string":
			out = types.TString
		case "int":
			out = types.TInt
		case "float64":
			out = types.TFloat
		case "bool":
			out = types.TBool
		case "Error":
			out = types.TError
		case "JsonVal":
			out = types.TJsonVal
		case "JsonView":
			out = types.TJsonView
		case "bytes":
			out = types.TBytes
		case "uint64":
			out = types.TUint64
		default:
			if nt, ok := ec.cp.Types[ref.Name]; ok {
				out = nt
			} else if st, ok := ec.cp.Structs[ref.Name]; ok {
				out = st
			} else if ot, ok := ec.cp.Opaques[ref.Name]; ok {
				out = ot
			} else {
				ec.err(ref.Pos, "E_UNKNOWN_TYPE", "type", diag.CatCodeFix, ref.Name, "", "unknown type %q", ref.Name)
				return types.TInvalid
			}
		}
	case ast.TypeGeneric:
		switch ref.Name {
		case "List":
			if len(ref.Args) != 1 {
				ec.err(ref.Pos, "E_GENERIC_ARITY", "type", diag.CatCodeFix, "List", "", "List expects 1 type argument, got %d", len(ref.Args))
				return types.TInvalid
			}
			out = types.List(ec.resolveTypeRef(ref.Args[0], synthHint+"_elem"))
		case "Map":
			if len(ref.Args) != 2 {
				ec.err(ref.Pos, "E_GENERIC_ARITY", "type", diag.CatCodeFix, "Map", "", "Map expects 2 type arguments (Map<string, V>), got %d", len(ref.Args))
				return types.TInvalid
			}
			kt := ec.resolveTypeRef(ref.Args[0], synthHint+"_key")
			if kt.Kind != types.KString && kt.Kind != types.KInvalid {
				ec.err(ref.Args[0].Pos, "E_MAP_KEY", "type", diag.CatCodeFix, "Map", "Use string as the Map key type", "Map keys must be string, got %s", kt.String())
			}
			out = types.Map(ec.resolveTypeRef(ref.Args[1], synthHint+"_val"))
		case "Option":
			if len(ref.Args) != 1 {
				ec.err(ref.Pos, "E_GENERIC_ARITY", "type", diag.CatCodeFix, "Option", "", "Option expects 1 type argument, got %d", len(ref.Args))
				return types.TInvalid
			}
			elemT := ec.resolveTypeRef(ref.Args[0], synthHint+"_opt")
			if elemT.Kind == types.KUnit {
				ec.err(ref.Args[0].Pos, "E_OPT_UNIT", "type", diag.CatCodeFix, "Option",
					"Use bool instead of Option<Unit> when no payload value is carried",
					"Option<Unit> is not allowed")
				return types.TInvalid
			}
			out = types.Option(elemT)
		case "Result":
			if len(ref.Args) != 2 {
				ec.err(ref.Pos, "E_GENERIC_ARITY", "type", diag.CatCodeFix, "Result", "", "Result expects 2 type arguments (Result<T, Error>), got %d", len(ref.Args))
				return types.TInvalid
			}
			okT := ec.resolveTypeRef(ref.Args[0], synthHint+"_ok")
			errT := ec.resolveTypeRef(ref.Args[1], synthHint+"_err")
			if errT.Kind != types.KError && errT.Kind != types.KInvalid {
				ec.err(ref.Args[1].Pos, "E_RESULT_ERR", "type", diag.CatCodeFix, "Result", "Use Error as the second type argument of Result", "Result error type must be Error, got %s", errT.String())
			}
			out = types.Result(okT)
		default:
			ec.err(ref.Pos, "E_UNKNOWN_TYPE", "type", diag.CatCodeFix, ref.Name, "Built-in generic types are List<T>, Map<string, V>, and Result<T, Error>", "unknown generic type %q", ref.Name)
			return types.TInvalid
		}
	case ast.TypeUnion, ast.TypeRefined:
		name := ec.uniqueSynthName(synthHint)
		nt := &types.Type{Kind: types.KNamed, Name: name}
		raw := *ref
		raw.Optional = false
		ec.populateNamedType(nt, &raw, name)
		ec.cp.Types[name] = nt
		ec.cp.TypeOrder = append(ec.cp.TypeOrder, name)
		out = nt
	}
	if ref.Optional && out != nil && out.Kind != types.KInvalid {
		if out.Kind == types.KUnit {
			ec.err(ref.Pos, "E_OPT_UNIT", "type", diag.CatCodeFix, "Unit?", "", "Unit cannot be optional")
			return types.TInvalid
		}
		out = types.Option(out)
	}
	return out
}

func (ec *envChecker) uniqueSynthName(base string) string {
	clean := strings.Map(func(r rune) rune {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			return r
		}
		return '_'
	}, base)
	if clean == "" {
		clean = "Inline"
	}
	cand := clean
	for {
		if _, exists := ec.cp.Types[cand]; !exists {
			if _, exists := ec.cp.Structs[cand]; !exists {
				if _, exists := ec.cp.Opaques[cand]; !exists {
					return cand
				}
			}
		}
		ec.synthSeq++
		cand = fmt.Sprintf("%s_%d", clean, ec.synthSeq)
	}
}

// --- Compile-time accept/reject self-tests (Gem #6) ---

func (ec *envChecker) runAcceptRejectTests(prog *ast.Program) {
	for _, f := range prog.Files {
		for _, d := range f.Decls {
			td, ok := d.(*ast.TypeDecl)
			if !ok {
				continue
			}
			t := ec.cp.Types[td.Name]
			if t == nil || t.Base == types.KInvalid {
				continue
			}
			ec.cp.AcceptCounts[td.Name] = len(td.Accepts)
			ec.cp.RejectCounts[td.Name] = len(td.Rejects)
			for _, lit := range td.Accepts {
				pass, reason := checkLiteralAgainstNamed(t, lit)
				if !pass {
					ec.err(lit.Pos, "E_ACCEPT_FAIL", "type-example", diag.CatCodeFix, td.Name,
						"Fix the type constraint/union or update the accept(...) example",
						"accept(%s) failed for %s: %s", types.FormatLiteral(lit), td.Name, reason)
				}
			}
			for _, lit := range td.Rejects {
				pass, _ := checkLiteralAgainstNamed(t, lit)
				if pass {
					ec.err(lit.Pos, "E_REJECT_FAIL", "type-example", diag.CatCodeFix, td.Name,
						"Tighten the type constraint/union or fix the reject(...) example",
						"reject(%s) was unexpectedly accepted by %s (%s)", types.FormatLiteral(lit), td.Name, t.DescribeRule())
				}
			}
		}
	}
}

func checkLiteralAgainstNamed(t *types.Type, lit ast.Literal) (bool, string) {
	switch lit.Kind {
	case ast.LitString:
		return t.CheckString(lit.Str)
	case ast.LitInt:
		return t.CheckInt(lit.Int)
	case ast.LitFloat:
		return t.CheckFloat(lit.Float)
	default:
		return false, fmt.Sprintf("literal %s cannot match %s", types.FormatLiteral(lit), t.Name)
	}
}

// --- Top-level constants ---

func (ec *envChecker) checkConsts(prog *ast.Program) {
	empty := newScope()
	for _, name := range ec.cp.ConstOrder {
		ci := ec.cp.Consts[name]
		d := ci.Decl
		var expected *types.Type
		if d.Type != nil {
			expected = ec.resolveTypeRef(d.Type, "Const_"+name)
		}
		got := ec.checkExpr(d.Value, expected, empty)
		cv, ok := ec.evalConst(d.Value, empty)
		if !ok && got.Kind != types.KInvalid {
			ec.err(d.Value.GetPos(), "E_NON_CONST", "const", diag.CatCodeFix, name,
				"Use only literals, other consts, and constant arithmetic in top-level const declarations",
				"const %q initializer must be a compile-time constant", name)
		}
		ci.Value = cv
		if expected != nil {
			ci.Type = expected
		} else {
			ci.Type = got
		}
	}
}
