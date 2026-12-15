package main

import (
	"crypto/sha256"
	"encoding/hex"
	"go/ast"
	"go/token"
	"go/types"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"

	runtimeembed "probatio-ire/runtime"
)

func (v *verifier) verifyRT(cp *checkedPkg) {
	expected := make(map[string][32]byte)
	if entries, err := fs.ReadDir(runtimeembed.FS, "rt"); err != nil {
		v.addFail("TAMPERED_RUNTIME", cp.relDir, "unable to load canonical embedded runtime: %v", err)
	} else {
		for _, e := range entries {
			if e.IsDir() {
				continue
			}
			raw, rerr := runtimeembed.FS.ReadFile("rt/" + e.Name())
			if rerr != nil {
				v.addFail("TAMPERED_RUNTIME", "rt/"+e.Name(), "unable to read embedded runtime file: %v", rerr)
				continue
			}
			expected[e.Name()] = sha256.Sum256(raw)
		}
	}
	rtDir := filepath.Join(v.modDir, "rt")
	diskEntries, err := os.ReadDir(rtDir)
	if err != nil {
		v.addFail("TAMPERED_RUNTIME", cp.relDir, "unable to read module rt directory: %v", err)
	} else {
		seen := make(map[string]bool)
		for _, e := range diskEntries {
			name := e.Name()
			if e.IsDir() {
				v.addFail("TAMPERED_RUNTIME", "rt/"+name, "unexpected subdirectory in package rt")
				continue
			}
			wantSum, ok := expected[name]
			if !ok {
				v.addFail("TAMPERED_RUNTIME", "rt/"+name, "unexpected extra file %q in package rt", name)
				continue
			}
			seen[name] = true
			gotRaw, rerr := os.ReadFile(filepath.Join(rtDir, name))
			if rerr != nil {
				v.addFail("TAMPERED_RUNTIME", "rt/"+name, "unable to read rt file: %v", rerr)
				continue
			}
			gotSum := sha256.Sum256(gotRaw)
			if gotSum != wantSum {
				v.addFail("TAMPERED_RUNTIME", "rt/"+name, "SHA-256 mismatch for rt/%s (got %s, want %s)", name, hex.EncodeToString(gotSum[:8]), hex.EncodeToString(wantSum[:8]))
			}
		}
		for name := range expected {
			if !seen[name] {
				v.addFail("TAMPERED_RUNTIME", "rt/"+name, "missing canonical runtime file %q", name)
			}
		}
	}
	for _, f := range cp.files {
		for _, imp := range f.Imports {
			ipath, _ := strconv.Unquote(imp.Path.Value)
			if rtForbiddenImports[ipath] {
				v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package rt must not import %q", ipath)
			}
		}
	}
}

func (v *verifier) verifyMint(cp *checkedPkg) {
	if len(cp.files) != 1 || len(cp.filePaths) != 1 || filepath.Base(cp.filePaths[0]) != "mint.go" {
		v.addFail("UNEXPECTED_MINT_FILE", cp.relDir, "package mint must contain only mint.go (found %d file(s))", len(cp.filePaths))
	}
	foundToken := false
	tokenBoolFields := make(map[string]bool)
	var validMethod *ast.FuncDecl
	for _, f := range cp.files {
		for _, imp := range f.Imports {
			ipath, _ := strconv.Unquote(imp.Path.Value)
			v.addFail("FORBIDDEN_IMPORT", v.locOf(imp.Pos()), "package mint must not import %q", ipath)
		}
		for _, decl := range f.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if hasGenericTypeParams(d, cp.info) {
					v.addFail("FORBIDDEN_GENERIC_DECL", v.locOf(d.Pos()), "package mint must not declare generic function %q", d.Name.Name)
					continue
				}
				if d.Recv == nil && d.Name.Name == "init" {
					v.addFail("FORBIDDEN_INIT", v.locOf(d.Pos()), "package mint must not declare init()")
					continue
				}
				if d.Recv != nil && receiverTypeName(d.Recv) == "Token" && d.Name.Name == "Valid" {
					validMethod = d
					continue
				}
				if d.Name.IsExported() && !(d.Recv == nil && d.Name.Name == "New") {
					v.addFail("INVALID_MINT_TOKEN", v.locOf(d.Pos()), "package mint declares unexpected exported function %q", d.Name.Name)
				}
			case *ast.GenDecl:
				if d.Tok == token.VAR {
					for _, spec := range d.Specs {
						vs := spec.(*ast.ValueSpec)
						for _, name := range vs.Names {
							if name.IsExported() {
								v.addFail("EXPORTED_VAR", v.locOf(name.Pos()), "package mint must not export variable %q", name.Name)
							}
						}
						if len(vs.Values) > 0 {
							v.addFail("FORBIDDEN_VAR_INIT", v.locOf(vs.Pos()), "package mint must not initialize package-level variable")
						}
					}
				}
				if d.Tok == token.TYPE {
					for _, spec := range d.Specs {
						ts := spec.(*ast.TypeSpec)
						if ts.Name.Name == "Token" {
							st, ok := ts.Type.(*ast.StructType)
							if !ok {
								v.addFail("INVALID_MINT_TOKEN", v.locOf(ts.Pos()), "mint.Token must be a struct")
								continue
							}
							foundToken = true
							checkNoExportedFields(v, "mint.Token", st, ts.Pos())
							if countUnexportedFields(st) < 1 {
								v.addFail("INVALID_MINT_TOKEN", v.locOf(ts.Pos()), "mint.Token must declare at least one unexported field")
							}
							for _, fld := range st.Fields.List {
								if bid, ok := fld.Type.(*ast.Ident); ok && bid.Name == "bool" {
									for _, nm := range fld.Names {
										if !nm.IsExported() {
											tokenBoolFields[nm.Name] = true
										}
									}
								}
							}
						}
					}
				}
			}
		}
	}
	if !foundToken {
		v.addFail("MISSING_MINT_TOKEN", cp.relDir, "mint.Token struct not found")
		return
	}
	if !isValidMintTokenValidMethod(validMethod, cp.info, tokenBoolFields) {
		v.addFail("INVALID_MINT_TOKEN", cp.relDir, "mint.Token.Valid() bool must return an unexported bool field of receiver t")
	}
}

func isValidMintTokenValidMethod(d *ast.FuncDecl, info *types.Info, boolFields map[string]bool) bool {
	if d == nil || d.Recv == nil || len(d.Recv.List) != 1 || len(d.Recv.List[0].Names) != 1 {
		return false
	}
	recvIdent := d.Recv.List[0].Names[0]
	recvObj := info.Defs[recvIdent]
	if recvObj == nil {
		return false
	}
	if d.Type.Params != nil && d.Type.Params.NumFields() != 0 {
		return false
	}
	if d.Type.Results == nil || d.Type.Results.NumFields() != 1 {
		return false
	}
	fnObj, ok := info.Defs[d.Name].(*types.Func)
	if !ok {
		return false
	}
	sig := fnObj.Type().(*types.Signature)
	b, ok := types.Unalias(sig.Results().At(0).Type()).(*types.Basic)
	if !ok || b.Kind() != types.Bool {
		return false
	}
	if d.Body == nil || len(d.Body.List) != 1 {
		return false
	}
	ret, ok := d.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	sel, ok := unwrapParens(ret.Results[0]).(*ast.SelectorExpr)
	if !ok || !boolFields[sel.Sel.Name] {
		return false
	}
	xid, ok := unwrapParens(sel.X).(*ast.Ident)
	return ok && info.Uses[xid] == recvObj
}
