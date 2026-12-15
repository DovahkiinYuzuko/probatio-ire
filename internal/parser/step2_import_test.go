package parser

import (
	"testing"

	"probatio-ire/internal/ast"
)

func TestResolveImportsCycleAndUnknown(t *testing.T) {
	f, ds := ParseSource("main.ire", `import "std/a"`)
	if len(ds) != 0 {
		t.Fatalf("unexpected parse diags: %+v", ds)
	}
	prog := &ast.Program{Files: []*ast.File{f}}
	diags := ResolveImportsWith(prog, func(path string) (string, bool) {
		switch path {
		case "std/a":
			return `import "std/b"`, true
		case "std/b":
			return `import "std/a"`, true
		}
		return "", false
	})
	foundCycle := false
	for _, d := range diags {
		if d.Code == "E_IMPORT_CYCLE" {
			foundCycle = true
		}
	}
	if !foundCycle {
		t.Fatalf("expected E_IMPORT_CYCLE, got %+v", diags)
	}

	f2, ds2 := ParseSource("main2.ire", `import "std/does_not_exist"`)
	if len(ds2) != 0 {
		t.Fatalf("unexpected parse diags: %+v", ds2)
	}
	diags2 := ResolveImports(&ast.Program{Files: []*ast.File{f2}})
	foundUnknown := false
	for _, d := range diags2 {
		if d.Code == "E_UNKNOWN_IMPORT" {
			foundUnknown = true
		}
	}
	if !foundUnknown {
		t.Fatalf("expected E_UNKNOWN_IMPORT, got %+v", diags2)
	}
}
