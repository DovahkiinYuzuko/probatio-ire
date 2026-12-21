package parser

import (
	"fmt"
	"os"
	"path/filepath"
	"probatio-ire/internal/ast"
	"probatio-ire/internal/diag"
	"probatio-ire/stdlib"
	"sort"
	"strings"
)

// ParseTarget loads and parses a single .ire file or all .ire files in a directory.
func ParseTarget(target string) (*ast.Program, []diag.Diagnostic) {
	info, err := os.Stat(target)
	if err != nil {
		return nil, []diag.Diagnostic{{
			File:     target,
			Code:     "E_IO",
			Rule:     "input",
			Category: diag.CatCodeFix,
			Message:  err.Error(),
		}}
	}
	var paths []string
	if info.IsDir() {
		entries, err := os.ReadDir(target)
		if err != nil {
			return nil, []diag.Diagnostic{{
				File:     target,
				Code:     "E_IO",
				Rule:     "input",
				Category: diag.CatCodeFix,
				Message:  err.Error(),
			}}
		}
		for _, e := range entries {
			if !e.IsDir() && strings.HasSuffix(e.Name(), ".ire") {
				paths = append(paths, filepath.Join(target, e.Name()))
			}
		}
		sort.Strings(paths)
	} else {
		paths = []string{target}
	}
	if len(paths) == 0 {
		return nil, []diag.Diagnostic{{
			File:     target,
			Code:     "E_NO_FILES",
			Rule:     "input",
			Category: diag.CatCodeFix,
			Message:  "no .ire files found",
		}}
	}
	prog := &ast.Program{}
	var allDiags []diag.Diagnostic
	for _, path := range paths {
		raw, err := os.ReadFile(path)
		if err != nil {
			allDiags = append(allDiags, diag.Diagnostic{
				File:     path,
				Code:     "E_IO",
				Rule:     "input",
				Category: diag.CatCodeFix,
				Message:  err.Error(),
			})
			continue
		}
		f, ds := ParseSource(path, string(raw))
		allDiags = append(allDiags, ds...)
		if f != nil {
			prog.Files = append(prog.Files, f)
		}
	}
	allDiags = append(allDiags, ResolveImports(prog)...)
	return prog, allDiags
}

// ResolveImports expands `import "std/..."` declarations from the bundled embedded stdlib.
func ResolveImports(prog *ast.Program) []diag.Diagnostic {
	return ResolveImportsWith(prog, stdlib.ReadModule)
}

// ResolveImportsWith expands `import` declarations using loader, deduplicating modules and reporting cycles.
func ResolveImportsWith(prog *ast.Program, loader func(string) (string, bool)) []diag.Diagnostic {
	if prog == nil {
		return nil
	}
	loaded := make(map[string]bool)
	visiting := make(map[string]bool)
	var stack []string
	var importedFiles []*ast.File
	var diags []diag.Diagnostic

	var visit func(imp *ast.ImportDecl)
	visit = func(imp *ast.ImportDecl) {
		path := imp.Path
		if visiting[path] {
			chain := append(append([]string(nil), stack...), path)
			diags = append(diags, diag.Diagnostic{
				File:     imp.Pos.File,
				Line:     imp.Pos.Line,
				Col:      imp.Pos.Col,
				Code:     "E_IMPORT_CYCLE",
				Rule:     "import",
				Category: diag.CatCodeFix,
				Symbol:   path,
				Message:  fmt.Sprintf("cyclic import detected: %s", strings.Join(chain, " -> ")),
			})
			return
		}
		if loaded[path] {
			return
		}
		src, ok := loader(path)
		if !ok {
			diags = append(diags, diag.Diagnostic{
				File:     imp.Pos.File,
				Line:     imp.Pos.Line,
				Col:      imp.Pos.Col,
				Code:     "E_UNKNOWN_IMPORT",
				Rule:     "import",
				Category: diag.CatCodeFix,
				Symbol:   path,
				Hint:     "Available bundled modules: " + strings.Join(stdlib.ListModules(), ", "),
				Message:  fmt.Sprintf("unknown standard library module %q", path),
			})
			return
		}
		visiting[path] = true
		stack = append(stack, path)
		f, ds := ParseSource("<"+path+">", src)
		diags = append(diags, ds...)
		if f != nil {
			f.IsStdlib = strings.HasPrefix(path, "std/")
			for _, d := range f.Decls {
				if sub, ok := d.(*ast.ImportDecl); ok {
					visit(sub)
				}
			}
			importedFiles = append(importedFiles, f)
		}
		stack = stack[:len(stack)-1]
		delete(visiting, path)
		loaded[path] = true
	}

	for _, f := range prog.Files {
		for _, d := range f.Decls {
			if imp, ok := d.(*ast.ImportDecl); ok {
				visit(imp)
			}
		}
	}
	if len(importedFiles) > 0 {
		prog.Files = append(importedFiles, prog.Files...)
	}
	return diags
}
