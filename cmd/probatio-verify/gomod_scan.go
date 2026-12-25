package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/importer"
	"go/token"
	"go/types"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"probatio-ire/puritycore"
)

func (v *verifier) parseGoMod(path string) (string, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	var modPath string
	rawLines := bytes.Split(raw, []byte("\n"))
	for i, rawLine := range rawLines {
		lineNo := i + 1
		line := strings.TrimSpace(strings.TrimSuffix(string(rawLine), "\r"))
		if idx := strings.Index(line, "//"); idx >= 0 {
			line = strings.TrimSpace(line[:idx])
		}
		if line == "" {
			continue
		}
		fields := strings.Fields(line)
		switch fields[0] {
		case "module":
			if len(fields) != 2 || modPath != "" {
				return "", fmt.Errorf("line %d: malformed module directive", lineNo)
			}
			modPath = strings.Trim(fields[1], `"`)
		case "go":
			if len(fields) != 2 {
				return "", fmt.Errorf("line %d: malformed go directive", lineNo)
			}
		case "toolchain", "require", "replace", "exclude", "retract", "tool":
			v.addFail("GOMOD_EXTERNAL_DIRECTIVE", fmt.Sprintf("go.mod:%d", lineNo), "unexpected go.mod directive %q in zero-dependency emitted module", fields[0])
		default:
			if fields[0] == ")" {
				continue
			}
			v.addFail("GOMOD_EXTERNAL_DIRECTIVE", fmt.Sprintf("go.mod:%d", lineNo), "unexpected go.mod entry %q", fields[0])
		}
	}
	if modPath == "" {
		return "", fmt.Errorf("missing module directive")
	}
	return modPath, nil
}

func (v *verifier) scanDirectory() map[string][]string {
	pkgFiles := make(map[string][]string)
	_ = filepath.WalkDir(v.modDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			v.addFail("WALK_ERROR", v.relPath(path), "%v", err)
			return nil
		}
		if path == v.modDir {
			return nil
		}
		rel := v.relPath(path)
		if d.Type()&os.ModeSymlink != 0 {
			v.addFail("FORBIDDEN_SYMLINK", rel, "symlinks are not permitted inside an emitted module")
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.IsDir() {
			if d.Name() == ".git" {
				return filepath.SkipDir
			}
			return nil
		}
		ext := strings.ToLower(filepath.Ext(d.Name()))
		if forbiddenFileExts[ext] {
			v.addFail("FORBIDDEN_FILE", rel, "native/assembly/binary file extension %q is forbidden", ext)
			return nil
		}
		if d.Name() == "go.mod" && filepath.Dir(path) == v.modDir {
			return nil
		}
		if ext != ".go" {
			v.addFail("UNEXPECTED_FILE", rel, "unexpected non-Go file in emitted module")
			return nil
		}
		if strings.HasSuffix(d.Name(), "_test.go") {
			v.addFail("UNEXPECTED_FILE", rel, "test file %q is not permitted in emitted module", rel)
			return nil
		}
		dirRel := filepath.ToSlash(filepath.Dir(rel))
		if !expectedPkgDirs[dirRel] {
			v.addFail("UNEXPECTED_PACKAGE", dirRel, "Go file %q resides in unexpected package directory", rel)
			return nil
		}
		pkgFiles[dirRel] = append(pkgFiles[dirRel], path)
		return nil
	})
	return pkgFiles
}

func hasLegacyBuildDirective(line string) bool {
	if !strings.HasPrefix(line, "//") {
		return false
	}
	rest := strings.TrimLeft(line[2:], " \t")
	if !strings.HasPrefix(rest, "+build") {
		return false
	}
	after := rest[len("+build"):]
	return after == "" || after[0] == ' ' || after[0] == '\t'
}

func hasCgoExportDirective(line string) bool {
	if !strings.HasPrefix(line, "//export") {
		return false
	}
	after := line[len("//export"):]
	return after == "" || after[0] == ' ' || after[0] == '\t'
}

func (v *verifier) scanRawDirectives(fp string, src []byte) {
	rel := v.relPath(fp)
	rawLines := bytes.Split(src, []byte("\n"))
	for i, rawLine := range rawLines {
		lineNo := i + 1
		line := strings.TrimLeft(strings.TrimSuffix(string(rawLine), "\r"), " \t")
		if strings.HasPrefix(line, "//go:") {
			v.addFail("FORBIDDEN_DIRECTIVE", fmt.Sprintf("%s:%d", rel, lineNo), "compiler directive %q is forbidden", line)
		}
		if hasLegacyBuildDirective(line) {
			v.addFail("FORBIDDEN_DIRECTIVE", fmt.Sprintf("%s:%d", rel, lineNo), "legacy build constraint directive %q is forbidden", line)
		}
		if hasCgoExportDirective(line) {
			v.addFail("FORBIDDEN_DIRECTIVE", fmt.Sprintf("%s:%d", rel, lineNo), "cgo export directive %q is forbidden", line)
		}
	}
}

func (v *verifier) scanASTComments(af *ast.File) {
	for _, cg := range af.Comments {
		for _, c := range cg.List {
			txt := c.Text
			if strings.HasPrefix(txt, "/*") && strings.Contains(txt, "#include") {
				v.addFail("FORBIDDEN_DIRECTIVE", v.locOf(c.Pos()), "cgo preamble comment is forbidden")
			}
		}
	}
}

func (v *verifier) typecheckPkg(cp *checkedPkg) bool {
	var errs []error
	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	cfg := &types.Config{
		Importer: v.imp,
		Error: func(err error) {
			errs = append(errs, err)
		},
	}
	pkg, err := cfg.Check(cp.importPath, v.fset, cp.files, info)
	if err != nil && len(errs) == 0 {
		errs = append(errs, err)
	}
	for _, e := range errs {
		v.addFail("TYPECHECK_ERROR", cp.relDir, "%v", e)
	}
	if len(errs) > 0 {
		return false
	}
	cp.pkg = pkg
	cp.info = info
	return true
}

type verifyImporter struct {
	modDir     string
	wasmTarget bool
	local      map[string]*types.Package
	exports    map[string]string
	loaded     map[string]*types.Package
	gcImp      types.Importer
}

func newVerifyImporter(fset *token.FileSet, modDir string) *verifyImporter {
	return newVerifyImporterForTarget(fset, modDir, false)
}

func newVerifyImporterForTarget(fset *token.FileSet, modDir string, wasmTarget bool) *verifyImporter {
	vi := &verifyImporter{
		modDir:     modDir,
		wasmTarget: wasmTarget,
		local:      make(map[string]*types.Package),
		exports:    make(map[string]string),
		loaded:     make(map[string]*types.Package),
	}
	vi.gcImp = importer.ForCompiler(fset, "gc", vi.lookupExport)
	return vi
}

func (vi *verifyImporter) registerLocal(path string, pkg *types.Package) {
	vi.local[path] = pkg
}

func (vi *verifyImporter) seedLoaded(pkgs map[string]*types.Package) {
	for p, pkg := range pkgs {
		if _, exists := vi.loaded[p]; !exists {
			vi.loaded[p] = pkg
		}
	}
}

func (vi *verifyImporter) preload(paths []string) {
	if len(paths) == 0 {
		return
	}
	envKey := verifyEnvCacheKeyForTarget(vi.wasmTarget)
	missing := make([]string, 0, len(paths))
	for _, p := range paths {
		if _, ok := vi.exports[p]; ok {
			continue
		}
		if exp, ok := lookupCachedExport(envKey, p); ok {
			vi.exports[p] = exp
			continue
		}
		missing = append(missing, p)
	}
	if len(missing) == 0 {
		return
	}
	args := append([]string{"list", "-export", "-e", "-deps", "-f", "{{.ImportPath}}\t{{.Export}}"}, missing...)
	cmd := exec.Command("go", args...)
	cmd.Dir = vi.modDir
	env := puritycore.WithIsolatedGoEnv(os.Environ())
	if vi.wasmTarget {
		env = setVerifyEnv(env, "GOOS", "js")
		env = setVerifyEnv(env, "GOARCH", "wasm")
	}
	cmd.Env = env
	out, err := cmd.Output()
	if err != nil {
		return
	}
	for _, rawLine := range bytes.Split(out, []byte("\n")) {
		line := strings.TrimSuffix(string(rawLine), "\r")
		ip, exp, ok := strings.Cut(line, "\t")
		if ok && ip != "" && exp != "" {
			vi.exports[ip] = exp
			storeCachedExport(envKey, ip, exp, vi.modDir)
		}
	}
}

func setVerifyEnv(env []string, key, val string) []string {
	prefix := key + "="
	out := make([]string, 0, len(env)+1)
	replaced := false
	for _, entry := range env {
		if len(entry) >= len(prefix) && strings.EqualFold(entry[:len(prefix)], prefix) {
			if !replaced {
				out = append(out, prefix+val)
				replaced = true
			}
			continue
		}
		out = append(out, entry)
	}
	if !replaced {
		out = append(out, prefix+val)
	}
	return out
}

func (vi *verifyImporter) lookupExport(path string) (io.ReadCloser, error) {
	envKey := verifyEnvCacheKeyForTarget(vi.wasmTarget)
	exp, ok := vi.exports[path]
	if !ok {
		if cached, hit := lookupCachedExport(envKey, path); hit {
			vi.exports[path] = cached
			exp, ok = cached, true
		}
	}
	if !ok {
		vi.preload([]string{path})
		exp, ok = vi.exports[path]
	}
	if !ok || exp == "" {
		return nil, fmt.Errorf("no export archive for %q", path)
	}
	f, err := os.Open(exp)
	if err != nil {
		delete(vi.exports, path)
		vi.preload([]string{path})
		exp = vi.exports[path]
		if exp == "" {
			return nil, fmt.Errorf("no export archive for %q", path)
		}
		return os.Open(exp)
	}
	return f, nil
}

func (vi *verifyImporter) Import(path string) (*types.Package, error) {
	if pkg, ok := vi.local[path]; ok {
		return pkg, nil
	}
	if pkg, ok := vi.loaded[path]; ok {
		return pkg, nil
	}
	pkg, err := vi.gcImp.Import(path)
	if err != nil {
		return nil, err
	}
	vi.loaded[path] = pkg
	return pkg, nil
}
