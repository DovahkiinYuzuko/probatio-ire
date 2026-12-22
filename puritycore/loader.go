package puritycore

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
)

type exportCacheKey struct {
	goroot string
	goos   string
	goarch string
}

type exportCacheEntry struct {
	exports map[string]string
	failed  bool
}

var (
	exportCacheMu sync.Mutex
	exportCache   = make(map[exportCacheKey]*exportCacheEntry)
)

type exportImporter struct {
	key    exportCacheKey
	loaded map[string]*types.Package
	gcImp  types.Importer
}

func newExportImporter(fset *token.FileSet, goroot, goos, goarch string) *exportImporter {
	if goroot == "" {
		goroot = build.Default.GOROOT
	}
	ei := &exportImporter{
		key: exportCacheKey{
			goroot: filepath.Clean(goroot),
			goos:   goos,
			goarch: goarch,
		},
		loaded: make(map[string]*types.Package),
	}
	ei.gcImp = importer.ForCompiler(fset, "gc", ei.lookupExport)
	return ei
}

func isUsableGoRoot(goroot string) bool {
	if goroot == "" {
		return false
	}
	if st, err := os.Stat(filepath.Join(goroot, "src", "runtime")); err != nil || !st.IsDir() {
		return false
	}
	if st, err := os.Stat(filepath.Join(goroot, "pkg", "tool")); err != nil || !st.IsDir() {
		return false
	}
	return true
}

func (ei *exportImporter) preload(paths []string) {
	if len(paths) == 0 {
		return
	}
	exportCacheMu.Lock()
	entry := exportCache[ei.key]
	if entry == nil {
		entry = &exportCacheEntry{
			exports: make(map[string]string),
			failed:  !isUsableGoRoot(ei.key.goroot),
		}
		exportCache[ei.key] = entry
	}
	if entry.failed {
		exportCacheMu.Unlock()
		return
	}
	var missing []string
	seen := make(map[string]bool, len(paths))
	for _, p := range paths {
		if p == "" || p == "unsafe" || p == "C" || seen[p] {
			continue
		}
		seen[p] = true
		if _, ok := entry.exports[p]; !ok {
			missing = append(missing, p)
		}
	}
	exportCacheMu.Unlock()
	if len(missing) == 0 {
		return
	}
	goBin := filepath.Join(ei.key.goroot, "bin", "go")
	if runtime.GOOS == "windows" {
		goBin += ".exe"
	}
	if st, err := os.Stat(goBin); err != nil || st.IsDir() {
		goBin = "go"
	}
	args := append([]string{"list", "-export", "-e", "-deps", "-f", "{{.ImportPath}}\t{{.Export}}"}, missing...)
	cmd := exec.Command(goBin, args...)
	cmd.Dir = filepath.Join(ei.key.goroot, "src")
	cmd.Env = WithIsolatedGoEnv(
		os.Environ(),
		"GOROOT="+ei.key.goroot,
		"GOOS="+ei.key.goos,
		"GOARCH="+ei.key.goarch,
		"CGO_ENABLED=0",
	)
	out, err := cmd.Output()
	exportCacheMu.Lock()
	defer exportCacheMu.Unlock()
	if err != nil {
		if len(out) == 0 {
			entry.failed = true
		}
		return
	}
	for _, p := range missing {
		if _, exists := entry.exports[p]; !exists {
			entry.exports[p] = ""
		}
	}
	for _, rawLine := range bytes.Split(out, []byte("\n")) {
		line := strings.TrimRight(string(rawLine), "\r")
		ip, exp, ok := strings.Cut(line, "\t")
		if ok && ip != "" && exp != "" {
			entry.exports[ip] = exp
		}
	}
}

func (ei *exportImporter) lookupExport(path string) (io.ReadCloser, error) {
	get := func() (string, bool, bool) {
		exportCacheMu.Lock()
		defer exportCacheMu.Unlock()
		entry := exportCache[ei.key]
		if entry == nil {
			return "", false, false
		}
		exp, ok := entry.exports[path]
		return exp, ok, entry.failed
	}
	exp, ok, failed := get()
	if failed {
		return nil, fmt.Errorf("export cache unavailable for GOROOT %q", ei.key.goroot)
	}
	if !ok {
		ei.preload([]string{path})
		exp, ok, _ = get()
	}
	if !ok || exp == "" {
		return nil, fmt.Errorf("no export archive for %q", path)
	}
	f, err := os.Open(exp)
	if err != nil && os.IsNotExist(err) {
		exportCacheMu.Lock()
		if entry := exportCache[ei.key]; entry != nil {
			delete(entry.exports, path)
		}
		exportCacheMu.Unlock()
		ei.preload([]string{path})
		exp, ok, _ = get()
		if !ok || exp == "" {
			return nil, fmt.Errorf("no export archive for %q", path)
		}
		return os.Open(exp)
	}
	return f, err
}

func (ei *exportImporter) Import(path string) (*types.Package, error) {
	if pkg, ok := ei.loaded[path]; ok {
		return pkg, nil
	}
	pkg, err := ei.gcImp.Import(path)
	if err != nil {
		return nil, err
	}
	ei.loaded[path] = pkg
	return pkg, nil
}

var forbiddenDirectives = []string{
	"//go:linkname",
	"//go:wasmimport",
	"//go:wasmexport",
	"//go:cgo_import_static",
	"//go:cgo_import_dynamic",
	"//go:cgo_export_static",
	"//go:cgo_export_dynamic",
	"//go:cgo_ldflag",
}

func (s *scanner) isSrcDirOverride(lp *loadedPkg) bool {
	if s.opts.SrcDir == "" || lp == nil || lp.dir == "" {
		return false
	}
	absSrc, err1 := filepath.Abs(s.opts.SrcDir)
	absDir, err2 := filepath.Abs(lp.dir)
	if err1 != nil || err2 != nil {
		return strings.HasPrefix(lp.dir, s.opts.SrcDir)
	}
	rel, err := filepath.Rel(absSrc, absDir)
	return err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

func (s *scanner) pkgDir(importPath string) string {
	if s.opts.SrcDir != "" {
		cand := filepath.Join(s.opts.SrcDir, filepath.FromSlash(importPath))
		if info, err := os.Stat(cand); err == nil && info.IsDir() {
			return cand
		}
	}
	if s.bctx.GOROOT != "" {
		cand := filepath.Join(s.bctx.GOROOT, "src", filepath.FromSlash(importPath))
		if info, err := os.Stat(cand); err == nil && info.IsDir() {
			return cand
		}
	}
	return ""
}

func (s *scanner) loadPackage(importPath string) *loadedPkg {
	if lp, ok := s.pkgs[importPath]; ok {
		s.markDep(importPath)
		s.markDeps(lp.loadDeps)
		return lp
	}
	lp := &loadedPkg{
		importPath:         importPath,
		funcDecls:          make(map[*types.Func]*ast.FuncDecl),
		directives:         make(map[string]string),
		mutatedGlobals:     make(map[*types.Var]bool),
		immutableSentinels: make(map[*types.Var]bool),
	}
	if importPath == "unsafe" || importPath == "C" {
		lp.hasCgo = importPath == "C"
		lp.loadErr = fmt.Sprintf("special package %q is not analyzable as pure Go", importPath)
		s.pkgs[importPath] = lp
		return lp
	}
	if s.loading[importPath] {
		lp.loadErr = "cyclic package import"
		return lp
	}
	s.loading[importPath] = true
	defer delete(s.loading, importPath)
	s.pushDepFrame()
	s.markDep(importPath)
	defer func() {
		lp.loadDeps = s.popDepFrame()
	}()

	dir := s.pkgDir(importPath)
	if dir == "" {
		lp.loadErr = fmt.Sprintf("source directory not found for %q", importPath)
		s.pkgs[importPath] = lp
		return lp
	}
	lp.dir = dir
	files, rawGo, hasSyso, cbctx, err := scanAndHashPackageDir(dir, s.bctx, true)
	if err != nil {
		lp.loadErr = fmt.Sprintf("hash package dir: %v", err)
		s.pkgs[importPath] = lp
		return lp
	}
	lp.files = files
	lp.hasSyso = hasSyso

	// Raw scan for import "C" and forbidden directives across matching build files using cached bytes.
	bp, berr := cbctx.ImportDir(dir, 0)
	var goFileNames []string
	if berr == nil {
		goFileNames = append(goFileNames, bp.GoFiles...)
		if len(bp.CgoFiles) > 0 {
			lp.hasCgo = true
			goFileNames = append(goFileNames, bp.CgoFiles...)
		}
		if len(bp.SysoFiles) > 0 {
			lp.hasSyso = true
		}
	} else {
		// Fall back to parsing non-test matching .go files so we can still flag cgo/syso/export names fail-closed.
		for name := range files {
			if strings.HasSuffix(name, ".go") {
				goFileNames = append(goFileNames, name)
			}
		}
	}
	sort.Strings(goFileNames)

	for _, name := range goFileNames {
		fp := filepath.Join(dir, name)
		var src any
		if raw, ok := rawGo[name]; ok {
			src = raw
		}
		af, perr := parser.ParseFile(s.fset, fp, src, parser.ParseComments)
		if perr != nil {
			lp.loadErr = fmt.Sprintf("parse %s: %v", name, perr)
			continue
		}
		for _, imp := range af.Imports {
			if strings.Trim(imp.Path.Value, `"`) == "C" {
				lp.hasCgo = true
			}
		}
		scanDirectives(af, lp)
		lp.astFiles = append(lp.astFiles, af)
	}
	if len(lp.astFiles) == 0 {
		if lp.loadErr == "" {
			lp.loadErr = fmt.Sprintf("no buildable Go source files in %q", importPath)
		}
		s.pkgs[importPath] = lp
		return lp
	}
	if lp.hasCgo {
		s.pkgs[importPath] = lp
		return lp
	}

	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	conf := types.Config{
		Sizes: types.SizesFor("gc", s.opts.GOARCH),
		Importer: importerFunc(func(path string) (*types.Package, error) {
			if path == "unsafe" {
				return types.Unsafe, nil
			}
			// Prefer recursive source load for packages under SrcDir.
			if s.opts.SrcDir != "" {
				cand := filepath.Join(s.opts.SrcDir, filepath.FromSlash(path))
				if st, err := os.Stat(cand); err == nil && st.IsDir() {
					dep := s.loadPackage(path)
					if dep.pkg != nil {
						return dep.pkg, nil
					}
					return nil, fmt.Errorf("%s", dep.loadErr)
				}
			}
			if pkg, err := s.exportImp.Import(path); err == nil {
				return pkg, nil
			}
			dep := s.loadPackage(path)
			if dep.pkg != nil {
				return dep.pkg, nil
			}
			return nil, fmt.Errorf("cannot import %q: %s", path, dep.loadErr)
		}),
		Error: func(err error) {
			if err != nil {
				lp.typeErrors = append(lp.typeErrors, err.Error())
			}
		},
	}
	pkg, terr := conf.Check(importPath, s.fset, lp.astFiles, info)
	if terr != nil && len(lp.typeErrors) == 0 {
		lp.typeErrors = append(lp.typeErrors, terr.Error())
	}
	if pkg == nil {
		lp.loadErr = fmt.Sprintf("typecheck %s: %v", importPath, terr)
		s.pkgs[importPath] = lp
		return lp
	}
	lp.pkg = pkg
	lp.info = info

	for _, af := range lp.astFiles {
		for _, decl := range af.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			if fd.Recv == nil && fd.Name.Name == "init" {
				lp.inits = append(lp.inits, fd)
				continue
			}
			if fnObj, ok := info.Defs[fd.Name].(*types.Func); ok {
				lp.funcDecls[fnObj.Origin()] = fd
			}
		}
	}
	s.pkgs[importPath] = lp
	return lp
}

type importerFunc func(path string) (*types.Package, error)

func (f importerFunc) Import(path string) (*types.Package, error) { return f(path) }

func scanDirectives(af *ast.File, lp *loadedPkg) {
	recordLinkname := func(text string) {
		for _, pfx := range forbiddenDirectives {
			if strings.HasPrefix(text, pfx) {
				fields := strings.Fields(text)
				if pfx == "//go:linkname" && len(fields) >= 2 {
					local := fields[1]
					if dot := strings.LastIndexByte(local, '.'); dot >= 0 {
						local = local[dot+1:]
					}
					lp.directives[local] = pfx
				}
			}
		}
	}
	for _, cg := range af.Comments {
		for _, c := range cg.List {
			recordLinkname(strings.TrimSpace(c.Text))
		}
	}
	for _, decl := range af.Decls {
		fd, ok := decl.(*ast.FuncDecl)
		if !ok || fd.Doc == nil {
			continue
		}
		for _, c := range fd.Doc.List {
			t := strings.TrimSpace(c.Text)
			for _, pfx := range forbiddenDirectives {
				if strings.HasPrefix(t, pfx) {
					lp.directives[fd.Name.Name] = pfx
				}
			}
		}
	}
}
