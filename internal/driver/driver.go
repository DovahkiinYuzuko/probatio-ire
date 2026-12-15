package driver

import (
	"bytes"
	"fmt"
	"io"
	"io/fs"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"

	"probatio-ire/internal/checker"
	"probatio-ire/internal/codegen"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/types"
	runtimeembed "probatio-ire/runtime"
	"probatio-ire/runtime/rt"
)

const (
	generatedModulePath    = "probatio-ire-app"
	generatedRuntimeImport = "probatio-ire-app/rt"
)

// Check parses and type-checks a .ire file or directory of .ire files.
func Check(target string) (*checker.CheckedProgram, []diag.Diagnostic) {
	prog, pdiags := parser.ParseTarget(target)
	if len(pdiags) > 0 {
		diag.Sort(pdiags)
		return nil, pdiags
	}
	cp, cdiags := checker.Check(prog)
	if len(cdiags) > 0 {
		diag.Sort(cdiags)
		return cp, cdiags
	}
	return cp, nil
}

// EmitGo parses, checks, and compiles target to formatted main.go source.
// Use EmitGoDir to materialize the complete isolated Go module (including
// internal/sealed, internal/sealed/caps, rt, and go.mod).
func EmitGo(target string) ([]byte, []diag.Diagnostic) {
	return EmitGoWithProofLock(target, "")
}

// EmitGoWithProofLock behaves like EmitGo while applying a verified proof.lock.json
// when proofLock is non-empty.
func EmitGoWithProofLock(target, proofLock string) ([]byte, []diag.Diagnostic) {
	return EmitGoWithProofLockPolicy(target, proofLock, smt.ProofLockPolicy{})
}

// EmitGoWithProofLockPolicy behaves like EmitGoWithProofLock while enforcing policy
// provenance constraints on proofLock.
func EmitGoWithProofLockPolicy(target, proofLock string, policy smt.ProofLockPolicy) ([]byte, []diag.Diagnostic) {
	files, ds := EmitModuleWithProofLockPolicy(target, proofLock, policy)
	if len(ds) > 0 {
		return nil, ds
	}
	return files["main.go"], nil
}

// EmitModule parses, checks, and compiles target into the isolated Go module file map.
func EmitModule(target string) (map[string][]byte, []diag.Diagnostic) {
	return EmitModuleWithProofLock(target, "")
}

// EmitModuleWithProofLock parses, checks, optionally verifies and applies proofLock,
// and compiles target into the isolated Go module file map.
func EmitModuleWithProofLock(target, proofLock string) (map[string][]byte, []diag.Diagnostic) {
	return EmitModuleWithProofLockPolicy(target, proofLock, smt.ProofLockPolicy{})
}

// EmitModuleWithProofLockPolicy parses, checks, optionally verifies proofLock against
// policy and applies it, and compiles target into the isolated Go module file map.
func EmitModuleWithProofLockPolicy(target, proofLock string, policy smt.ProofLockPolicy) (map[string][]byte, []diag.Diagnostic) {
	cp, ds := Check(target)
	if len(ds) > 0 {
		return nil, ds
	}
	if proofLock != "" {
		if _, err := smt.ApplyProofLockWithPolicy(cp, proofLock, policy); err != nil {
			return nil, []diag.Diagnostic{{
				Code:     "E_PROOF_LOCK",
				Rule:     "proof_lock",
				Category: diag.CatCodeFix,
				Message:  err.Error(),
				Hint:     "Regenerate proof.lock.json using `probatio-ire prove --solver <z3> --proof-lock-out proof.lock.json <path>`.",
			}}
		}
	}
	files, err := codegen.EmitModule(cp, generatedModulePath)
	if err != nil {
		return nil, []diag.Diagnostic{{
			Code:            "PIRE901",
			Rule:            "go_codegen",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to emit Go module: " + err.Error(),
			Hint:            "This is a Probatio Ire compiler bug. Do not rewrite valid .ire code to work around it.",
			DoNotWorkaround: true,
		}}
	}
	return files, nil
}

// EmitGoDir writes the complete isolated Go module (go.mod, main.go, internal/sealed,
// internal/sealed/caps, and embedded rt/) to outDir.
func EmitGoDir(target, outDir string) []diag.Diagnostic {
	return EmitGoDirWithProofLock(target, outDir, "")
}

// EmitGoDirWithProofLock behaves like EmitGoDir while applying a verified proof.lock.json.
func EmitGoDirWithProofLock(target, outDir, proofLock string) []diag.Diagnostic {
	return EmitGoDirWithProofLockPolicy(target, outDir, proofLock, smt.ProofLockPolicy{})
}

// EmitGoDirWithProofLockPolicy behaves like EmitGoDirWithProofLock while enforcing policy
// provenance constraints on proofLock.
func EmitGoDirWithProofLockPolicy(target, outDir, proofLock string, policy smt.ProofLockPolicy) []diag.Diagnostic {
	files, ds := EmitModuleWithProofLockPolicy(target, proofLock, policy)
	if len(ds) > 0 {
		return ds
	}
	if err := os.MkdirAll(outDir, 0755); err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  "failed to create output directory: " + err.Error(),
		}}
	}
	if err := writeBuildModule(outDir, files); err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  "failed to write generated Go module: " + err.Error(),
		}}
	}
	return nil
}

// Build compiles target into a self-contained native executable at outBin.
func Build(target, outBin string) []diag.Diagnostic {
	return BuildWithProofLock(target, outBin, "")
}

// BuildWithProofLock compiles target into outBin after verifying and applying proofLock when non-empty.
func BuildWithProofLock(target, outBin, proofLock string) []diag.Diagnostic {
	return BuildWithProofLockPolicy(target, outBin, proofLock, smt.ProofLockPolicy{})
}

// BuildWithProofLockPolicy compiles target into outBin after verifying proofLock against
// policy and applying it when proofLock is non-empty.
func BuildWithProofLockPolicy(target, outBin, proofLock string, policy smt.ProofLockPolicy) []diag.Diagnostic {
	cp, ds := Check(target)
	if len(ds) > 0 {
		return ds
	}
	if proofLock != "" {
		if _, err := smt.ApplyProofLockWithPolicy(cp, proofLock, policy); err != nil {
			return []diag.Diagnostic{{
				Code:     "E_PROOF_LOCK",
				Rule:     "proof_lock",
				Category: diag.CatCodeFix,
				Message:  err.Error(),
				Hint:     "Regenerate proof.lock.json using `probatio-ire prove --solver <z3> --proof-lock-out proof.lock.json <path>`.",
			}}
		}
	}
	if _, hasMain := cp.Funcs["main"]; !hasMain {
		return []diag.Diagnostic{{
			Code:     "PIRE501",
			Rule:     "missing_entry",
			Category: diag.CatCodeFix,
			Symbol:   "main",
			Message:  "build requires a `flow main()` entrypoint",
			Hint:     "Add `entry flow main() { ... }` or `flow main() -> Result<Unit, Error> { ... }`.",
		}}
	}
	files, err := codegen.EmitModule(cp, generatedModulePath)
	if err != nil {
		return []diag.Diagnostic{{
			Code:            "PIRE901",
			Rule:            "go_codegen",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to emit Go source: " + err.Error(),
			Hint:            "This is a Probatio Ire compiler bug. Do not rewrite valid .ire code to work around it.",
			DoNotWorkaround: true,
		}}
	}

	absOut, err := filepath.Abs(outBin)
	if err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  "invalid output path: " + err.Error(),
		}}
	}
	if err := os.MkdirAll(filepath.Dir(absOut), 0755); err != nil {
		return []diag.Diagnostic{{
			Code:     "PIRE502",
			Rule:     "io_error",
			Category: diag.CatCodeFix,
			Message:  "failed to create output directory: " + err.Error(),
		}}
	}

	tmpDir, err := os.MkdirTemp("", "probatio-ire-build-*")
	if err != nil {
		return []diag.Diagnostic{{
			Code:            "PIRE902",
			Rule:            "build_env",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to create temp build directory: " + err.Error(),
			DoNotWorkaround: true,
		}}
	}
	defer os.RemoveAll(tmpDir)

	if err := writeBuildModule(tmpDir, files); err != nil {
		return []diag.Diagnostic{{
			Code:            "PIRE902",
			Rule:            "build_env",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to stage generated Go module: " + err.Error(),
			DoNotWorkaround: true,
		}}
	}

	cmd := exec.Command("go", "build", "-o", absOut, ".")
	cmd.Dir = tmpDir
	var combined bytes.Buffer
	cmd.Stdout = &combined
	cmd.Stderr = &combined
	if err := cmd.Run(); err != nil {
		outStr := strings.TrimSpace(combined.String())
		msg := "generated Go code failed to compile"
		if outStr != "" {
			msg += ":\n" + outStr
		}
		return []diag.Diagnostic{{
			Code:            "PIRE900",
			Rule:            "go_codegen",
			Category:        diag.CatInternalCompilerError,
			Message:         msg,
			Hint:            "Probatio Ire type-checking succeeded but the Go backend rejected emitted code. This is a compiler or extern signature mismatch bug—do not apply workarounds to valid .ire logic.",
			DoNotWorkaround: true,
		}}
	}
	return nil
}

// Run builds target into a temporary executable and runs it in the caller's
// working directory with optional --dry-run and --trace-lock flags.
// RunOptions configures temporary build-and-execute runs invoked via driver.
type RunOptions struct {
	DryRun    bool
	PlanOut   string
	TraceLock string
	UserArgs  []string
}

// Run builds target into a temporary executable and runs it in the caller's
// working directory with optional --dry-run and --trace-lock flags.
func Run(target string, dryRun bool, traceLock string, userArgs []string, stdout, stderr io.Writer) (int, []diag.Diagnostic) {
	return RunWithOptions(target, RunOptions{
		DryRun:    dryRun,
		TraceLock: traceLock,
		UserArgs:  userArgs,
	}, stdout, stderr)
}

// RunWithOptions builds target and runs it with the full set of runtime flags.
func RunWithOptions(target string, opts RunOptions, stdout, stderr io.Writer) (int, []diag.Diagnostic) {
	tmpDir, err := os.MkdirTemp("", "probatio-ire-run-*")
	if err != nil {
		return 1, []diag.Diagnostic{{
			Code:            "PIRE902",
			Rule:            "build_env",
			Category:        diag.CatInternalCompilerError,
			Message:         "failed to create temp run directory: " + err.Error(),
			DoNotWorkaround: true,
		}}
	}
	defer os.RemoveAll(tmpDir)

	binName := "probatio-ire-app"
	if runtime.GOOS == "windows" {
		binName += ".exe"
	}
	binPath := filepath.Join(tmpDir, binName)
	if ds := Build(target, binPath); len(ds) > 0 {
		return 1, ds
	}

	var args []string
	if opts.DryRun || opts.PlanOut != "" {
		args = append(args, "--dry-run")
	}
	if opts.PlanOut != "" {
		args = append(args, "--plan-out", opts.PlanOut)
	}
	if opts.TraceLock != "" {
		args = append(args, "--trace-lock", opts.TraceLock)
	}
	if len(opts.UserArgs) > 0 {
		args = append(args, "--")
		args = append(args, opts.UserArgs...)
	}

	cmd := exec.Command(binPath, args...)
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	cmd.Stdin = os.Stdin
	if err := cmd.Run(); err != nil {
		if ee, ok := err.(*exec.ExitError); ok {
			return ee.ExitCode(), nil
		}
		return 1, []diag.Diagnostic{{
			Code:     "PIRE503",
			Rule:     "exec_error",
			Category: diag.CatCodeFix,
			Message:  "failed to run compiled binary: " + err.Error(),
		}}
	}
	return 0, nil
}

// ValidateData parses each schema's JSON file using the strict RFC 8259 parser
// and validates every declared required/optional field and refinement without
// needing to build or execute the program.
func ValidateData(target string, overridePath string) []diag.Diagnostic {
	cp, ds := Check(target)
	if len(ds) > 0 {
		return ds
	}
	if len(cp.SchemaOrder) == 0 {
		return []diag.Diagnostic{{
			Code:     "PIRE601",
			Rule:     "no_schema",
			Category: diag.CatCodeFix,
			Message:  "no schema declarations found in target",
		}}
	}
	if overridePath != "" && len(cp.SchemaOrder) > 1 {
		return []diag.Diagnostic{{
			Code:     "PIRE602",
			Rule:     "ambiguous_data_override",
			Category: diag.CatCodeFix,
			Message:  fmt.Sprintf("--data cannot be used when target defines %d schemas", len(cp.SchemaOrder)),
			Hint:     "Run without --data so each schema validates its declared file path.",
		}}
	}

	var out []diag.Diagnostic
	for _, name := range cp.SchemaOrder {
		sc := cp.Schemas[name]
		path := sc.File
		if overridePath != "" {
			path = overridePath
		}
		raw, err := os.ReadFile(path)
		if err != nil {
			out = append(out, diag.Diagnostic{
				File:     path,
				Code:     "PIRE603",
				Rule:     "data_io",
				Category: diag.CatCodeFix,
				Symbol:   sc.Name,
				Message:  err.Error(),
			})
			continue
		}
		var getPath func(string) (*rt.JsonNode, bool)
		fmtKind := rt.DetectFormat(path)
		if fmtKind == "json" {
			root, err := rt.ParseStrictJSON(raw)
			if err != nil {
				out = append(out, diag.Diagnostic{
					File:     path,
					Code:     "PIRE604",
					Rule:     "strict_json",
					Category: diag.CatCodeFix,
					Symbol:   sc.Name,
					Message:  err.Error(),
				})
				continue
			}
			if root.Kind != rt.JSONObject {
				out = append(out, diag.Diagnostic{
					File:     path,
					Code:     "PIRE604",
					Rule:     "strict_json",
					Category: diag.CatCodeFix,
					Symbol:   sc.Name,
					Message:  "root JSON value must be an object",
				})
				continue
			}
			getPath = root.GetPath
		} else {
			doc, err := rt.ParseDocumentWithFormat(fmtKind, raw)
			if err != nil {
				out = append(out, diag.Diagnostic{
					File:     path,
					Code:     "PIRE604",
					Rule:     "strict_" + fmtKind,
					Category: diag.CatCodeFix,
					Symbol:   sc.Name,
					Message:  err.Error(),
				})
				continue
			}
			getPath = doc.GetPath
		}
		for _, f := range sc.Fields {
			node, exists := getPath(f.Path)
			if !exists {
				if !f.Optional {
					out = append(out, diag.Diagnostic{
						File:     path,
						Code:     "PIRE605",
						Rule:     "schema_missing_field",
						Category: diag.CatCodeFix,
						Symbol:   sc.Name + "." + f.Path,
						Message:  f.Path + ": missing required field",
					})
				}
				continue
			}
			if node.Kind == rt.JSONNull {
				if !f.Optional {
					out = append(out, diag.Diagnostic{
						File:     path,
						Code:     "PIRE606",
						Rule:     "schema_null_field",
						Category: diag.CatCodeFix,
						Symbol:   sc.Name + "." + f.Path,
						Message:  f.Path + ": null is not allowed for non-optional field",
					})
				}
				continue
			}
			inner := f.Type
			if inner.Kind == types.KOption {
				inner = inner.Elem
			}
			if msg := validateNode(node, inner, f.Path); msg != "" {
				out = append(out, diag.Diagnostic{
					File:     path,
					Code:     "PIRE607",
					Rule:     "schema_constraint",
					Category: diag.CatCodeFix,
					Symbol:   sc.Name + "." + f.Path,
					Message:  msg,
				})
			}
		}
	}
	diag.Sort(out)
	return out
}

func validateNode(node *rt.JsonNode, t *types.Type, label string) string {
	switch t.Kind {
	case types.KString:
		if node.Kind != rt.JSONString {
			return label + ": expected string"
		}
	case types.KInt:
		if node.Kind != rt.JSONNumber {
			return label + ": expected integer"
		}
		if _, err := strconv.ParseInt(string(node.Raw), 10, 64); err != nil {
			return label + ": invalid int64 " + string(node.Raw)
		}
	case types.KFloat:
		if node.Kind != rt.JSONNumber {
			return label + ": expected number"
		}
		fv, err := strconv.ParseFloat(string(node.Raw), 64)
		if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
			return label + ": invalid float64 " + string(node.Raw)
		}
	case types.KBool:
		if node.Kind != rt.JSONBool {
			return label + ": expected bool"
		}
	case types.KNamed:
		switch t.Base {
		case types.KString:
			if node.Kind != rt.JSONString {
				return label + ": expected string"
			}
			if ok, reason := t.CheckString(node.Str); !ok {
				return label + ": " + reason
			}
		case types.KInt:
			if node.Kind != rt.JSONNumber {
				return label + ": expected integer"
			}
			iv, err := strconv.ParseInt(string(node.Raw), 10, 64)
			if err != nil {
				return label + ": invalid int64 " + string(node.Raw)
			}
			if ok, reason := t.CheckInt(iv); !ok {
				return label + ": " + reason
			}
		case types.KFloat:
			if node.Kind != rt.JSONNumber {
				return label + ": expected number"
			}
			fv, err := strconv.ParseFloat(string(node.Raw), 64)
			if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
				return label + ": invalid float64 " + string(node.Raw)
			}
			if ok, reason := t.CheckFloat(fv); !ok {
				return label + ": " + reason
			}
		default:
			return label + ": unsupported base type"
		}
	default:
		return label + ": unsupported field type " + t.String()
	}
	return ""
}

func writeBuildModule(dir string, files map[string][]byte) error {
	goMod := "module probatio-ire-app\n\ngo 1.27\n"
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(goMod), 0644); err != nil {
		return err
	}
	for rel, content := range files {
		dst := filepath.Join(dir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
			return err
		}
		if err := os.WriteFile(dst, content, 0644); err != nil {
			return err
		}
	}
	rtDir := filepath.Join(dir, "rt")
	if err := os.MkdirAll(rtDir, 0755); err != nil {
		return err
	}
	return fs.WalkDir(runtimeembed.FS, "rt", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		data, err := runtimeembed.FS.ReadFile(p)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dir, p), data, 0644)
	})
}
