package codegen

import (
	"bytes"
	"fmt"
	"go/format"
	"go/token"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/manifest"
	"strings"
)

// TargetKind selects the emitted Go module shape.
type TargetKind string

const (
	TargetCLI  TargetKind = "cli"
	TargetLib  TargetKind = "lib"
	TargetWASM TargetKind = "wasm"
)

// EmitOptions configures Go code generation for CLI, embeddable Go library, or js/wasm targets.
type EmitOptions struct {
	ModulePath  string
	PackageName string
	Target      TargetKind
	JSNamespace string
}

// ValidateEmitOptions normalizes and validates opts before code generation.
func ValidateEmitOptions(opts EmitOptions) (EmitOptions, error) {
	if opts.ModulePath == "" {
		opts.ModulePath = "probatio-ire-app"
	}
	if strings.ContainsAny(opts.ModulePath, " \t\r\n\"'`") {
		return opts, fmt.Errorf("invalid module path %q", opts.ModulePath)
	}
	if opts.Target == "" {
		if opts.PackageName != "" && opts.PackageName != "main" {
			opts.Target = TargetLib
		} else {
			opts.Target = TargetCLI
		}
	}
	switch opts.Target {
	case TargetCLI:
		if opts.PackageName != "" && opts.PackageName != "main" {
			return opts, fmt.Errorf("--package %q cannot be combined with --target cli", opts.PackageName)
		}
		opts.PackageName = "main"
	case TargetLib:
		if opts.PackageName == "" {
			return opts, fmt.Errorf("--target lib requires --package <name>")
		}
		if opts.PackageName == "main" {
			return opts, fmt.Errorf("--package must not be \"main\" for library target")
		}
		if !isValidGoIdent(opts.PackageName) {
			return opts, fmt.Errorf("invalid Go package name %q", opts.PackageName)
		}
	case TargetWASM:
		if opts.PackageName != "" && opts.PackageName != "main" {
			return opts, fmt.Errorf("--package %q cannot be combined with --target wasm", opts.PackageName)
		}
		opts.PackageName = "main"
		if opts.JSNamespace == "" {
			opts.JSNamespace = "ProbatioIre"
		}
		if !isValidJSIdent(opts.JSNamespace) {
			return opts, fmt.Errorf("invalid JS namespace %q", opts.JSNamespace)
		}
	default:
		return opts, fmt.Errorf("unknown emit target %q (expected cli, lib, or wasm)", opts.Target)
	}
	return opts, nil
}

func isValidGoIdent(s string) bool {
	if s == "" || s == "_" || token.Lookup(s) != token.IDENT {
		return false
	}
	return token.IsIdentifier(s)
}

func isValidJSIdent(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		isLetter := (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || r == '_' || r == '$'
		isDigit := r >= '0' && r <= '9'
		if i == 0 && !isLetter {
			return false
		}
		if i > 0 && !isLetter && !isDigit {
			return false
		}
	}
	return true
}

type bufWriter struct {
	buf    bytes.Buffer
	indent int
}

func (w *bufWriter) rawLine(s string) {
	w.buf.WriteString(s)
	w.buf.WriteByte('\n')
}

func (w *bufWriter) line(s string) {
	for i := 0; i < w.indent; i++ {
		w.buf.WriteByte('\t')
	}
	w.buf.WriteString(s)
	w.buf.WriteByte('\n')
}

func (w *bufWriter) linef(formatStr string, args ...any) {
	w.line(fmt.Sprintf(formatStr, args...))
}

func (w *bufWriter) formatGo(label string) ([]byte, error) {
	raw := w.buf.Bytes()
	formatted, err := format.Source(raw)
	if err != nil {
		return raw, fmt.Errorf("gofmt %s: %w\n%s", label, err, string(raw))
	}
	return formatted, nil
}

type deferredKey struct {
	symID int
	base  string
}

type callTagTarget int

const (
	tagTargetDiscard callTagTarget = iota
	tagTargetLive
	tagTargetDeferred
)

type emitter struct {
	bufWriter
	cp                 *checker.CheckedProgram
	prebuiltManifest   *manifest.Manifest
	modulePath         string
	emitOpts           EmitOptions
	curFn              *checker.FuncInfo
	curFnTags          map[string]bool // base tag names with local witness slot in curFn
	curFnDepBases      map[string]bool // parameterized bases using selective _wdeps_* pruning in curFn
	curFnDeferredSet   map[deferredKey]bool
	curFnDeferredBySym map[int][]checker.DeferredTagSlot
	tmpSeq             int
	loopSeq            int
	loopLabels         []string
	matchDepth         int
	extAliases         map[string]string // go import path -> alias
	schemaFieldIdx     map[string]int    // "Schema.path" -> field index
	needSealed         bool
	needCaps           bool
}

// Emit compiles cp and returns the formatted main.go source targeting the
// isolated module layout derived from runtimeImport (e.g. "probatio-ire-app/rt").
func Emit(cp *checker.CheckedProgram, runtimeImport string) ([]byte, error) {
	modPath := strings.TrimSuffix(runtimeImport, "/rt")
	if modPath == "" {
		modPath = "probatio-ire-app"
	}
	files, err := EmitModule(cp, modPath)
	if err != nil {
		return nil, err
	}
	return files["main.go"], nil
}

// EmitModule compiles cp into an isolated Go module file map:
//   - internal/sealed/internal/mint/mint.go (unforgeable witness minting token)
//   - internal/sealed/sealed.go             (sealed refined types, structs, proof tags)
//   - internal/sealed/caps/caps.go          (per-flow narrow capability handles & runtime bootstrap)
//   - main.go                               (pure functions and flow bodies without direct rt.Tx access)
func EmitModule(cp *checker.CheckedProgram, modulePath string) (map[string][]byte, error) {
	return EmitModuleWithManifest(cp, modulePath, nil)
}

// EmitModuleWithManifest compiles cp into an isolated Go module file map, reusing
// prebuilt (when non-nil) to avoid recomputing manifest.Build during codegen.
func EmitModuleWithManifest(cp *checker.CheckedProgram, modulePath string, prebuilt *manifest.Manifest) (map[string][]byte, error) {
	return EmitModuleWithOptions(cp, EmitOptions{
		ModulePath: modulePath,
		Target:     TargetCLI,
	}, prebuilt)
}

// EmitModuleWithOptions compiles cp into an isolated Go module file map configured by opts.
func EmitModuleWithOptions(cp *checker.CheckedProgram, opts EmitOptions, prebuilt *manifest.Manifest) (map[string][]byte, error) {
	normOpts, err := ValidateEmitOptions(opts)
	if err != nil {
		return nil, err
	}
	em := &emitter{
		cp:               cp,
		prebuiltManifest: prebuilt,
		modulePath:       normOpts.ModulePath,
		emitOpts:         normOpts,
		extAliases:       make(map[string]string),
		schemaFieldIdx:   make(map[string]int),
	}
	for _, sname := range cp.SchemaOrder {
		sc := cp.Schemas[sname]
		for idx, f := range sc.Fields {
			em.schemaFieldIdx[sname+"."+f.Path] = idx
		}
	}

	mintSrc, err := emitMintPkg()
	if err != nil {
		return nil, err
	}
	sealedSrc, err := em.emitSealedPkg()
	if err != nil {
		return nil, err
	}
	capsSrc, err := em.emitCapsPkg()
	if err != nil {
		return nil, err
	}
	rootSrc, err := em.emitMainPkg()
	if err != nil {
		return nil, err
	}
	out := map[string][]byte{
		"internal/sealed/internal/mint/mint.go": mintSrc,
		"internal/sealed/sealed.go":             sealedSrc,
		"internal/sealed/caps/caps.go":          capsSrc,
	}
	switch normOpts.Target {
	case TargetCLI:
		out["main.go"] = rootSrc
	case TargetLib:
		out[normOpts.PackageName+".go"] = rootSrc
		facadeSrc, ferr := em.emitFacadeFile()
		if ferr != nil {
			return nil, ferr
		}
		out["facade.go"] = facadeSrc
	case TargetWASM:
		out["main.go"] = rootSrc
		facadeSrc, ferr := em.emitFacadeFile()
		if ferr != nil {
			return nil, ferr
		}
		out["facade.go"] = facadeSrc
		wasmSrc, werr := em.emitWasmBridgeFile()
		if werr != nil {
			return nil, werr
		}
		out["wasm_bridge.go"] = wasmSrc
	}
	return out, nil
}

func emitMintPkg() ([]byte, error) {
	var w bufWriter
	w.line("// Code generated by Probatio Ire (probatio-ire) compiler. DO NOT EDIT.")
	w.line("package mint")
	w.line("")
	w.line("// Token gates proof-tag witness minting; Go's internal package rule blocks package main from importing it.")
	w.line("type Token struct {")
	w.indent++
	w.line("ok bool")
	w.indent--
	w.line("}")
	w.line("")
	w.line("// New returns a valid witness minting token.")
	w.line("func New() Token { return Token{ok: true} }")
	w.line("")
	w.line("// Valid reports whether t was created via New.")
	w.line("func (t Token) Valid() bool { return t.ok }")
	return w.formatGo("mint.go")
}
