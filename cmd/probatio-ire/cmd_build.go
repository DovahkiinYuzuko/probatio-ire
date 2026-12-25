package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"probatio-ire/internal/codegen"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/query"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/witness"
	"runtime"
	"sort"
	"strings"
)

func cmdCheck(args []string) int {
	asJSON := false
	requireProof := false
	solverBin := ""
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--require-proof":
			requireProof = true
		case a == "--solver":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire check: missing value for --solver")
				return 2
			}
			i++
			solverBin = args[i]
		case strings.HasPrefix(a, "--solver="):
			solverBin = strings.TrimPrefix(a, "--solver=")
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire check: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire check [--json] [--require-proof] [--solver <bin>] <path>")
		return 2
	}
	eng := query.DefaultEngine()
	cp, ds := driver.CheckWithEngine(eng, pos[0])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	tagProofs := eng.CheckTagProofs(context.Background(), cp, solverBin)
	var proofDiags []diag.Diagnostic
	var unverified []smt.TagProofResult
	for _, tp := range tagProofs {
		if tp.Status == "COUNTEREXAMPLE" {
			msg := fmt.Sprintf("flow %q violates %s proves (%s)", tp.Flow, tp.Tag, tp.Predicate)
			if tp.Detail != "" {
				msg += ": " + tp.Detail
			}
			if len(tp.Counterexample) > 0 {
				keys := make([]string, 0, len(tp.Counterexample))
				for k := range tp.Counterexample {
					keys = append(keys, k)
				}
				sort.Strings(keys)
				parts := make([]string, 0, len(keys))
				for _, k := range keys {
					parts = append(parts, fmt.Sprintf("%s=%s", k, tp.Counterexample[k]))
				}
				msg += " (counterexample: " + strings.Join(parts, ", ") + ")"
			}
			proofDiags = append(proofDiags, diag.Diagnostic{
				File:     tp.File,
				Line:     tp.Line,
				Col:      1,
				Code:     "E_TAG_PROOF_FAILED",
				Category: diag.CatCodeFix,
				Rule:     "tag_proof",
				Symbol:   tp.Flow,
				Message:  msg,
			})
		} else if tp.Status == "UNVERIFIED" {
			unverified = append(unverified, tp)
			if requireProof {
				proofDiags = append(proofDiags, diag.Diagnostic{
					File:     tp.File,
					Line:     tp.Line,
					Col:      1,
					Code:     "E_TAG_PROOF_UNVERIFIED",
					Category: diag.CatCodeFix,
					Rule:     "tag_proof",
					Symbol:   tp.Flow,
					Message:  fmt.Sprintf("flow %q could not verify %s proves (%s) (%s)", tp.Flow, tp.Tag, tp.Predicate, tp.Detail),
				})
			}
		}
	}
	if len(proofDiags) > 0 {
		emitDiagnostics(proofDiags, asJSON)
		return 1
	}
	if asJSON {
		if len(tagProofs) > 0 {
			enc := json.NewEncoder(os.Stdout)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			_ = enc.Encode(map[string]any{"diagnostics": []any{}, "tag_proofs": tagProofs})
		} else {
			_ = diag.WriteJSON(os.Stdout, nil)
		}
	} else {
		fmt.Println("ok")
		for _, u := range unverified {
			fmt.Fprintf(os.Stderr, "UNVERIFIED tag proof: %s -> %s proves (%s) (%s)\n", u.Flow, u.Tag, u.Predicate, u.Detail)
		}
	}
	return 0
}

func loadProofLockPolicyFromPub(pubPath string) (smt.ProofLockPolicy, error) {
	if strings.TrimSpace(pubPath) == "" {
		return smt.ProofLockPolicy{}, nil
	}
	pub, _, err := witness.LoadPublicKey(pubPath)
	if err != nil {
		return smt.ProofLockPolicy{}, err
	}
	return smt.ProofLockPolicy{
		PublicKey:        pub,
		RequireSignature: true,
	}, nil
}

func cmdEmitGo(args []string) int {
	outFile := ""
	outDir := ""
	proofLock := ""
	proofLockPub := ""
	baselineManifest := ""
	arithCertOut := ""
	pkgName := ""
	modulePath := ""
	targetKind := ""
	jsNamespace := ""
	asJSON := false
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "-o" || a == "--out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for -o")
				return 2
			}
			i++
			outFile = args[i]
		case strings.HasPrefix(a, "-o="):
			outFile = a[len("-o="):]
		case a == "--out-dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --out-dir")
				return 2
			}
			i++
			outDir = args[i]
		case strings.HasPrefix(a, "--out-dir="):
			outDir = a[len("--out-dir="):]
		case a == "--package":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --package")
				return 2
			}
			i++
			pkgName = args[i]
		case strings.HasPrefix(a, "--package="):
			pkgName = strings.TrimPrefix(a, "--package=")
		case a == "--module":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --module")
				return 2
			}
			i++
			modulePath = args[i]
		case strings.HasPrefix(a, "--module="):
			modulePath = strings.TrimPrefix(a, "--module=")
		case a == "--target":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --target")
				return 2
			}
			i++
			targetKind = args[i]
		case strings.HasPrefix(a, "--target="):
			targetKind = strings.TrimPrefix(a, "--target=")
		case a == "--js-namespace":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --js-namespace")
				return 2
			}
			i++
			jsNamespace = args[i]
		case strings.HasPrefix(a, "--js-namespace="):
			jsNamespace = strings.TrimPrefix(a, "--js-namespace=")
		case a == "--proof-lock":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --proof-lock")
				return 2
			}
			i++
			proofLock = args[i]
		case strings.HasPrefix(a, "--proof-lock="):
			proofLock = strings.TrimPrefix(a, "--proof-lock=")
		case a == "--proof-lock-pub":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --proof-lock-pub")
				return 2
			}
			i++
			proofLockPub = args[i]
		case strings.HasPrefix(a, "--proof-lock-pub="):
			proofLockPub = strings.TrimPrefix(a, "--proof-lock-pub=")
		case a == "--baseline-manifest":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --baseline-manifest")
				return 2
			}
			i++
			baselineManifest = args[i]
		case strings.HasPrefix(a, "--baseline-manifest="):
			baselineManifest = strings.TrimPrefix(a, "--baseline-manifest=")
		case a == "--arith-cert-out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-go: missing argument for --arith-cert-out")
				return 2
			}
			i++
			arithCertOut = args[i]
		case strings.HasPrefix(a, "--arith-cert-out="):
			arithCertOut = strings.TrimPrefix(a, "--arith-cert-out=")
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire emit-go: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 || (outFile != "" && outDir != "") {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire emit-go [-o <file> | --out-dir <dir>] [--package <name>] [--module <path>] [--target <cli|lib|wasm>] [--js-namespace <name>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--arith-cert-out <file>] [--json] <path>")
		return 2
	}
	pol, err := loadProofLockPolicyFromPub(proofLockPub)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire emit-go: --proof-lock-pub: %v\n", err)
		return 1
	}
	opts := driver.CompileOptions{
		ProofLock:        proofLock,
		ProofLockPolicy:  pol,
		BaselineManifest: baselineManifest,
		Target:           codegen.TargetKind(targetKind),
		PackageName:      pkgName,
		ModulePath:       modulePath,
		JSNamespace:      jsNamespace,
		ArithCertOut:     arithCertOut,
	}
	if outDir != "" {
		if ds := driver.EmitGoDirWithOptions(pos[0], outDir, opts); len(ds) > 0 {
			emitDiagnostics(ds, asJSON)
			return 1
		}
		if asJSON {
			_ = diag.WriteJSON(os.Stdout, nil)
		}
		return 0
	}
	src, ds := driver.EmitGoWithOptions(pos[0], opts)
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	if outFile != "" {
		if err := os.WriteFile(outFile, src, 0644); err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire emit-go: %v\n", err)
			return 1
		}
		return 0
	}
	_, _ = os.Stdout.Write(src)
	return 0
}

func cmdBuild(args []string) int {
	outBin := ""
	proofLock := ""
	proofLockPub := ""
	baselineManifest := ""
	targetKind := ""
	modulePath := ""
	jsNamespace := ""
	skipWasmExec := false
	asJSON := false
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "-o" || a == "--out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire build: missing argument for -o")
				return 2
			}
			i++
			outBin = args[i]
		case strings.HasPrefix(a, "-o="):
			outBin = a[len("-o="):]
		case a == "--target":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire build: missing argument for --target")
				return 2
			}
			i++
			targetKind = args[i]
		case strings.HasPrefix(a, "--target="):
			targetKind = strings.TrimPrefix(a, "--target=")
		case a == "--module":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire build: missing argument for --module")
				return 2
			}
			i++
			modulePath = args[i]
		case strings.HasPrefix(a, "--module="):
			modulePath = strings.TrimPrefix(a, "--module=")
		case a == "--js-namespace":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire build: missing argument for --js-namespace")
				return 2
			}
			i++
			jsNamespace = args[i]
		case strings.HasPrefix(a, "--js-namespace="):
			jsNamespace = strings.TrimPrefix(a, "--js-namespace=")
		case a == "--no-wasm-exec":
			skipWasmExec = true
		case a == "--proof-lock":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire build: missing argument for --proof-lock")
				return 2
			}
			i++
			proofLock = args[i]
		case strings.HasPrefix(a, "--proof-lock="):
			proofLock = strings.TrimPrefix(a, "--proof-lock=")
		case a == "--proof-lock-pub":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire build: missing argument for --proof-lock-pub")
				return 2
			}
			i++
			proofLockPub = args[i]
		case strings.HasPrefix(a, "--proof-lock-pub="):
			proofLockPub = strings.TrimPrefix(a, "--proof-lock-pub=")
		case a == "--baseline-manifest":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire build: missing argument for --baseline-manifest")
				return 2
			}
			i++
			baselineManifest = args[i]
		case strings.HasPrefix(a, "--baseline-manifest="):
			baselineManifest = strings.TrimPrefix(a, "--baseline-manifest=")
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire build: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire build [-o <bin>] [--target <cli|wasm>] [--module <path>] [--js-namespace <name>] [--no-wasm-exec] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>")
		return 2
	}
	pol, err := loadProofLockPolicyFromPub(proofLockPub)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire build: --proof-lock-pub: %v\n", err)
		return 1
	}
	target := pos[0]
	if outBin == "" {
		base := filepath.Base(filepath.Clean(target))
		ext := filepath.Ext(base)
		if ext == ".ire" {
			base = base[:len(base)-len(ext)]
		}
		if base == "" || base == "." || base == "/" || base == string(filepath.Separator) {
			base = "probatio-ire-app"
		}
		if codegen.TargetKind(targetKind) == codegen.TargetWASM {
			if !strings.EqualFold(filepath.Ext(base), ".wasm") {
				base += ".wasm"
			}
		} else if runtime.GOOS == "windows" && !strings.EqualFold(filepath.Ext(base), ".exe") {
			base += ".exe"
		}
		outBin = base
	}
	if ds := driver.BuildWithOptions(target, outBin, driver.CompileOptions{
		ProofLock:        proofLock,
		ProofLockPolicy:  pol,
		BaselineManifest: baselineManifest,
		Target:           codegen.TargetKind(targetKind),
		ModulePath:       modulePath,
		JSNamespace:      jsNamespace,
		SkipWasmExec:     skipWasmExec,
	}); len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	if asJSON {
		_ = diag.WriteJSON(os.Stdout, nil)
	}
	return 0
}

func cmdRun(args []string, forceDryRun bool) int {
	cmdName := "run"
	if forceDryRun {
		cmdName = "plan"
	}
	dryRun := forceDryRun
	planOut := ""
	traceLock := ""
	proofLock := ""
	proofLockPub := ""
	baselineManifest := ""
	backend := driver.BackendAuto
	asJSON := false
	target := ""
	var userArgs []string

	for i := 0; i < len(args); i++ {
		a := args[i]
		if a == "--" {
			userArgs = append(userArgs, args[i+1:]...)
			break
		}
		if target != "" {
			userArgs = append(userArgs, args[i:]...)
			break
		}
		switch {
		case a == "--dry-run":
			dryRun = true
		case a == "--plan-out" || (forceDryRun && (a == "-o" || a == "--out")):
			if i+1 >= len(args) {
				fmt.Fprintf(os.Stderr, "probatio-ire %s: missing argument for %s\n", cmdName, a)
				return 2
			}
			i++
			planOut = args[i]
			dryRun = true
		case strings.HasPrefix(a, "--plan-out="):
			planOut = a[len("--plan-out="):]
			dryRun = true
		case a == "--trace-lock":
			if i+1 >= len(args) {
				fmt.Fprintf(os.Stderr, "probatio-ire %s: missing argument for --trace-lock\n", cmdName)
				return 2
			}
			i++
			traceLock = args[i]
		case strings.HasPrefix(a, "--trace-lock="):
			traceLock = a[len("--trace-lock="):]
		case a == "--proof-lock":
			if i+1 >= len(args) {
				fmt.Fprintf(os.Stderr, "probatio-ire %s: missing argument for --proof-lock\n", cmdName)
				return 2
			}
			i++
			proofLock = args[i]
		case strings.HasPrefix(a, "--proof-lock="):
			proofLock = strings.TrimPrefix(a, "--proof-lock=")
		case a == "--proof-lock-pub":
			if i+1 >= len(args) {
				fmt.Fprintf(os.Stderr, "probatio-ire %s: missing argument for --proof-lock-pub\n", cmdName)
				return 2
			}
			i++
			proofLockPub = args[i]
		case strings.HasPrefix(a, "--proof-lock-pub="):
			proofLockPub = strings.TrimPrefix(a, "--proof-lock-pub=")
		case a == "--baseline-manifest":
			if i+1 >= len(args) {
				fmt.Fprintf(os.Stderr, "probatio-ire %s: missing argument for --baseline-manifest\n", cmdName)
				return 2
			}
			i++
			baselineManifest = args[i]
		case strings.HasPrefix(a, "--baseline-manifest="):
			baselineManifest = strings.TrimPrefix(a, "--baseline-manifest=")
		case a == "--backend":
			if i+1 >= len(args) {
				fmt.Fprintf(os.Stderr, "probatio-ire %s: missing argument for --backend\n", cmdName)
				return 2
			}
			i++
			backend = driver.BackendMode(args[i])
		case strings.HasPrefix(a, "--backend="):
			backend = driver.BackendMode(strings.TrimPrefix(a, "--backend="))
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire %s: unknown flag %q\n", cmdName, a)
			return 2
		default:
			target = a
		}
	}
	if target == "" {
		if forceDryRun {
			fmt.Fprintln(os.Stderr, "usage: probatio-ire plan [-o|--out|--plan-out <file>] [--backend <auto|eval|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]")
		} else {
			fmt.Fprintln(os.Stderr, "usage: probatio-ire run [--dry-run] [--plan-out <file>] [--backend <auto|eval|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]")
		}
		return 2
	}
	switch backend {
	case driver.BackendAuto, driver.BackendEval, driver.BackendGo:
	default:
		fmt.Fprintf(os.Stderr, "probatio-ire %s: invalid --backend %q (expected auto, eval, or go)\n", cmdName, backend)
		return 2
	}
	pol, err := loadProofLockPolicyFromPub(proofLockPub)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire %s: --proof-lock-pub: %v\n", cmdName, err)
		return 1
	}
	code, ds := driver.RunWithOptions(target, driver.RunOptions{
		DryRun:           dryRun,
		PlanOut:          planOut,
		TraceLock:        traceLock,
		UserArgs:         userArgs,
		ProofLock:        proofLock,
		ProofLockPolicy:  pol,
		BaselineManifest: baselineManifest,
		Backend:          backend,
	}, os.Stdout, os.Stderr)
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	return code
}

func cmdValidate(args []string) int {
	dataPath := ""
	asJSON := false
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--data":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire validate: missing argument for --data")
				return 2
			}
			i++
			dataPath = args[i]
		case strings.HasPrefix(a, "--data="):
			dataPath = a[len("--data="):]
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire validate: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire validate [--data <file>] [--json] <path>")
		return 2
	}
	ds := driver.ValidateData(pos[0], dataPath)
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	if asJSON {
		_ = diag.WriteJSON(os.Stdout, nil)
	} else {
		fmt.Println("ok")
	}
	return 0
}
