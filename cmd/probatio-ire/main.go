package main

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"

	"probatio-ire/internal/diag"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/prove"
	"probatio-ire/internal/purity"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/witness"
)

func main() {
	os.Exit(runCLI(os.Args[1:]))
}

func runCLI(args []string) int {
	if len(args) == 0 {
		printUsage(os.Stderr)
		return 2
	}
	cmd := args[0]
	rest := args[1:]

	switch cmd {
	case "-h", "--help", "help":
		printUsage(os.Stdout)
		return 0
	case "check":
		return cmdCheck(rest)
	case "emit-go":
		return cmdEmitGo(rest)
	case "build":
		return cmdBuild(rest)
	case "run":
		return cmdRun(rest, false)
	case "plan":
		return cmdRun(rest, true)
	case "validate":
		return cmdValidate(rest)
	case "manifest":
		return cmdManifest(rest)
	case "diff":
		return cmdDiff(rest)
	case "trace-check":
		return cmdTraceCheck(rest)
	case "prove":
		return cmdProve(rest)
	case "synthesize":
		return cmdSynthesize(rest)
	case "emit-smt":
		return cmdEmitSMT(rest)
	case "scan-purity":
		return cmdScanPurity(rest)
	case "agent-tools":
		return cmdAgentTools(rest)
	case "audit-gaps":
		return cmdAuditGaps(rest)
	case "diagnose":
		return cmdDiagnose(rest)
	case "witness":
		return cmdWitness(rest)
	default:
		fmt.Fprintf(os.Stderr, "probatio-ire: unknown command %q\n\n", cmd)
		printUsage(os.Stderr)
		return 2
	}
}

func printUsage(w *os.File) {
	fmt.Fprintln(w, `Probatio Ire (probatio-ire) — Go向け 変数・関数・ファイル型定義システム / strictly typed language compiled to Go

Usage:
  probatio-ire check [--json] [--require-proof] [--solver <bin>] <path>
  probatio-ire emit-go [-o <file> | --out-dir <dir>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>
  probatio-ire build [-o <bin>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>
  probatio-ire run [--dry-run] [--plan-out <file>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]
  probatio-ire plan [--plan-out <file>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]
  probatio-ire validate [--data <file>] [--json] <path>
  probatio-ire manifest [--format json|text|mermaid|policy|dag|dag-json|tools-schema] [--baseline-manifest <manifest.json>] [--binary <bin>] [--binary-sha256 <hex>] [--require-tag <TagA,TagB>]... [--json] <path>
  probatio-ire diff [--fail-on-expand] [--fail-on-relax] [--json] <old-manifest.json> <path>
  probatio-ire trace-check [--quiet-unused] [--json] <trace-lock.json> <path>
  probatio-ire prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--proof-lock-sign-key <priv.json>] [--goal <flow|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>
  probatio-ire synthesize --goal <flow|tag> [--from <t1,t2>] [--format text|json|ire|mermaid] [--max-steps <N>] [--max-states <N>] <path>
  probatio-ire emit-smt [-o <file> | --out-dir <dir>] [--fn <name>] [--json] <path>
  probatio-ire scan-purity [-o|--out <file>] [--pkg <import>]... [--src-dir <dir>] [--waivers <file>] [--impact] [--json]
  probatio-ire agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] <path>
  probatio-ire audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] <path>
  probatio-ire diagnose [--baseline <manifest.json>] [--solver <bin>] [--timeout <dur>] [--max-steps <N>] [--max-states <N>] [--max-boundary <N>] [--no-fail-on-high] [--json] <path>
  probatio-ire witness <keygen|mint|verify> ...`)
}

func emitDiagnostics(ds []diag.Diagnostic, asJSON bool) {
	if asJSON {
		_ = diag.WriteJSON(os.Stdout, ds)
		return
	}
	for _, d := range ds {
		fmt.Fprintln(os.Stderr, d.String())
	}
}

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
	cp, ds := driver.Check(pos[0])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	tagProofs := smt.CheckTagProofs(context.Background(), cp, solverBin)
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
		fmt.Fprintln(os.Stderr, "usage: probatio-ire emit-go [-o <file> | --out-dir <dir>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>")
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
		fmt.Fprintln(os.Stderr, "usage: probatio-ire build [-o <bin>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>")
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
		if runtime.GOOS == "windows" && !strings.EqualFold(filepath.Ext(base), ".exe") {
			base += ".exe"
		}
		outBin = base
	}
	if ds := driver.BuildWithOptions(target, outBin, driver.CompileOptions{
		ProofLock:        proofLock,
		ProofLockPolicy:  pol,
		BaselineManifest: baselineManifest,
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
	dryRun := forceDryRun
	planOut := ""
	traceLock := ""
	proofLock := ""
	proofLockPub := ""
	baselineManifest := ""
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
				fmt.Fprintln(os.Stderr, "probatio-ire: missing argument for --plan-out")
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
				fmt.Fprintln(os.Stderr, "probatio-ire run: missing argument for --trace-lock")
				return 2
			}
			i++
			traceLock = args[i]
		case strings.HasPrefix(a, "--trace-lock="):
			traceLock = a[len("--trace-lock="):]
		case a == "--proof-lock":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire run: missing argument for --proof-lock")
				return 2
			}
			i++
			proofLock = args[i]
		case strings.HasPrefix(a, "--proof-lock="):
			proofLock = strings.TrimPrefix(a, "--proof-lock=")
		case a == "--proof-lock-pub":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire run: missing argument for --proof-lock-pub")
				return 2
			}
			i++
			proofLockPub = args[i]
		case strings.HasPrefix(a, "--proof-lock-pub="):
			proofLockPub = strings.TrimPrefix(a, "--proof-lock-pub=")
		case a == "--baseline-manifest":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire run: missing argument for --baseline-manifest")
				return 2
			}
			i++
			baselineManifest = args[i]
		case strings.HasPrefix(a, "--baseline-manifest="):
			baselineManifest = strings.TrimPrefix(a, "--baseline-manifest=")
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire run: unknown flag %q\n", a)
			return 2
		default:
			target = a
		}
	}
	if target == "" {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire run [--dry-run] [--plan-out <file>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]")
		return 2
	}
	pol, err := loadProofLockPolicyFromPub(proofLockPub)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire run: --proof-lock-pub: %v\n", err)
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

func cmdManifest(args []string) int {
	format := "text"
	binaryPath := ""
	binarySHA := ""
	baselineManifest := ""
	var requiredTags []string
	asJSON := false
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--format" || a == "-f":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire manifest: missing argument for --format")
				return 2
			}
			i++
			format = args[i]
		case strings.HasPrefix(a, "--format="):
			format = a[len("--format="):]
		case a == "--baseline-manifest":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire manifest: missing argument for --baseline-manifest")
				return 2
			}
			i++
			baselineManifest = args[i]
		case strings.HasPrefix(a, "--baseline-manifest="):
			baselineManifest = strings.TrimPrefix(a, "--baseline-manifest=")
		case a == "--binary":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire manifest: missing argument for --binary")
				return 2
			}
			i++
			binaryPath = args[i]
		case strings.HasPrefix(a, "--binary="):
			binaryPath = a[len("--binary="):]
		case a == "--binary-sha256":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire manifest: missing argument for --binary-sha256")
				return 2
			}
			i++
			binarySHA = strings.TrimSpace(args[i])
		case strings.HasPrefix(a, "--binary-sha256="):
			binarySHA = strings.TrimSpace(a[len("--binary-sha256="):])
		case a == "--require-tag":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire manifest: missing argument for --require-tag")
				return 2
			}
			i++
			for _, part := range strings.Split(args[i], ",") {
				if t := strings.TrimSpace(part); t != "" {
					requiredTags = append(requiredTags, t)
				}
			}
		case strings.HasPrefix(a, "--require-tag="):
			for _, part := range strings.Split(a[len("--require-tag="):], ",") {
				if t := strings.TrimSpace(part); t != "" {
					requiredTags = append(requiredTags, t)
				}
			}
		case a == "--json":
			asJSON = true
			format = "json"
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire manifest: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire manifest [--format json|text|mermaid|policy|dag|dag-json|tools-schema] [--binary <bin>] [--binary-sha256 <hex>] [--require-tag <TagA,TagB>]... [--json] <path>")
		return 2
	}
	if (binaryPath != "" || binarySHA != "" || len(requiredTags) > 0) && format != "policy" {
		fmt.Fprintln(os.Stderr, "probatio-ire manifest: --binary, --binary-sha256, and --require-tag require --format policy")
		return 2
	}
	if binarySHA != "" && !isLowerHexSHA256(binarySHA) {
		fmt.Fprintln(os.Stderr, "probatio-ire manifest: --binary-sha256 must be 64 lowercase hex chars")
		return 2
	}
	if binaryPath != "" {
		computed, err := computeRegularFileSHA256(binaryPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire manifest: --binary %s: %v\n", binaryPath, err)
			return 1
		}
		if binarySHA != "" && binarySHA != computed {
			fmt.Fprintf(os.Stderr, "probatio-ire manifest: --binary-sha256 (%s) does not match --binary (%s)\n", binarySHA, computed)
			return 1
		}
		binarySHA = computed
	}
	cp, ds := driver.Check(pos[0])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	if bds := driver.CheckBaselineManifest(cp, baselineManifest); len(bds) > 0 {
		emitDiagnostics(bds, asJSON)
		return 1
	}
	m := manifest.Build(cp)
	switch format {
	case "json":
		b, err := manifest.FormatJSON(m)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire manifest: %v\n", err)
			return 1
		}
		_, _ = os.Stdout.Write(b)
	case "text":
		fmt.Print(manifest.FormatText(m))
	case "mermaid":
		fmt.Print(manifest.FormatMermaid(m))
	case "policy":
		pol := manifest.BuildPolicyWithProgram(m, cp)
		if binarySHA != "" {
			pol.BinarySHA256 = binarySHA
		}
		if len(requiredTags) > 0 {
			seen := make(map[string]bool, len(requiredTags))
			var dedup []string
			for _, rtName := range requiredTags {
				if !cp.Tags[rtName] {
					fmt.Fprintf(os.Stderr, "probatio-ire manifest: --require-tag references undeclared tag %q\n", rtName)
					return 1
				}
				if !seen[rtName] {
					seen[rtName] = true
					dedup = append(dedup, rtName)
				}
			}
			sort.Strings(dedup)
			pol.RequiredTags = dedup
		}
		b, err := manifest.FormatPolicyJSON(pol)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire manifest: %v\n", err)
			return 1
		}
		_, _ = os.Stdout.Write(b)
	case "dag":
		fmt.Print(manifest.FormatDAGMermaid(manifest.BuildDAG(m)))
	case "dag-json":
		b, err := manifest.FormatDAGJSON(manifest.BuildDAG(m))
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire manifest: %v\n", err)
			return 1
		}
		_, _ = os.Stdout.Write(b)
	case "tools-schema":
		b, err := manifest.FormatToolsSchemaJSON(m, cp)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire manifest: %v\n", err)
			return 1
		}
		_, _ = os.Stdout.Write(b)
	default:
		fmt.Fprintf(os.Stderr, "probatio-ire manifest: unsupported format %q (use json, text, mermaid, policy, dag, dag-json, or tools-schema)\n", format)
		return 2
	}
	return 0
}

func isLowerHexSHA256(s string) bool {
	if len(s) != 64 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

func computeRegularFileSHA256(p string) (string, error) {
	f, err := os.Open(p)
	if err != nil {
		return "", err
	}
	defer f.Close()
	fi, err := f.Stat()
	if err != nil {
		return "", err
	}
	if !fi.Mode().IsRegular() {
		return "", fmt.Errorf("not a regular file")
	}
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func cmdDiff(args []string) int {
	failOnExpand := false
	failOnRelax := false
	asJSON := false
	var pos []string
	for _, a := range args {
		switch {
		case a == "--fail-on-expand":
			failOnExpand = true
		case a == "--fail-on-relax":
			failOnRelax = true
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire diff: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 2 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire diff [--fail-on-expand] [--fail-on-relax] [--json] <old-manifest.json> <path>")
		return 2
	}
	oldM, err := manifest.LoadJSON(pos[0])
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire diff: %v\n", err)
		return 1
	}
	cp, ds := driver.Check(pos[1])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	curM := manifest.Build(cp)
	mono := manifest.CheckMonotonicLock(oldM, curM)
	entries := mono.Changes
	if asJSON {
		payload := struct {
			HasExpansion    bool                 `json:"has_expansion"`
			HighCount       int                  `json:"high_count"`
			HasRelaxation   bool                 `json:"has_relaxation"`
			RelaxationCount int                  `json:"relaxation_count"`
			Changes         []manifest.DiffEntry `json:"changes"`
		}{
			HasExpansion:    manifest.HasExpansion(entries),
			HighCount:       manifest.HighCount(entries),
			HasRelaxation:   !mono.Allowed,
			RelaxationCount: len(mono.Violations),
			Changes:         entries,
		}
		enc := json.NewEncoder(os.Stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(payload)
	} else if len(entries) == 0 {
		fmt.Println("no contract changes")
	} else {
		for _, e := range entries {
			fmt.Printf("[%s] %s (%s): %s\n", e.Risk, e.Symbol, e.Kind, e.Detail)
		}
	}
	if failOnExpand && manifest.HasExpansion(entries) {
		return 1
	}
	if failOnRelax && !mono.Allowed {
		return 1
	}
	return 0
}

func cmdTraceCheck(args []string) int {
	asJSON := false
	quietUnused := false
	var pos []string
	for _, a := range args {
		switch {
		case a == "--json":
			asJSON = true
		case a == "--quiet-unused":
			quietUnused = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire trace-check: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 2 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire trace-check [--quiet-unused] [--json] <trace-lock.json> <path>")
		return 2
	}
	cp, ds := driver.Check(pos[1])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	rep, err := manifest.CheckTrace(cp, pos[0])
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire trace-check: %v\n", err)
		return 1
	}
	if asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(rep)
	} else {
		if rep.OK {
			fmt.Println("trace matches declared capabilities")
		}
		for _, f := range rep.UnknownFiles {
			fmt.Printf("[FAIL] unknown schema/file: %s\n", f)
		}
		for _, fl := range rep.UnknownFlows {
			fmt.Printf("[FAIL] unknown or pure flow: %s\n", fl)
		}
		for _, r := range rep.UndeclaredReads {
			fmt.Printf("[FAIL] undeclared read: %s\n", r)
		}
		for _, w := range rep.UndeclaredWrites {
			fmt.Printf("[FAIL] undeclared write: %s\n", w)
		}
		if !quietUnused {
			for _, r := range rep.UnusedReads {
				fmt.Printf("[INFO] unused read capability: %s\n", r)
			}
			for _, w := range rep.UnusedWrites {
				fmt.Printf("[INFO] unused write capability: %s\n", w)
			}
		}
	}
	if !rep.OK {
		return 1
	}
	return 0
}

func splitCSVFlag(raw string) []string {
	var out []string
	for _, part := range strings.Split(raw, ",") {
		if s := strings.TrimSpace(part); s != "" {
			out = append(out, s)
		}
	}
	return out
}

func cmdProve(args []string) int {
	asJSON := false
	proofLockOut := ""
	proofLockSignKey := ""
	opts := prove.Options{MaxSteps: prove.DefaultMaxSteps, MaxStates: prove.DefaultMaxStates}
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--solver":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire prove: --solver requires a binary name or path")
				return 2
			}
			i++
			opts.Solver = args[i]
		case strings.HasPrefix(a, "--solver="):
			opts.Solver = strings.TrimPrefix(a, "--solver=")
		case a == "--proof-lock-out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire prove: --proof-lock-out requires a file path")
				return 2
			}
			i++
			proofLockOut = args[i]
		case strings.HasPrefix(a, "--proof-lock-out="):
			proofLockOut = strings.TrimPrefix(a, "--proof-lock-out=")
		case a == "--proof-lock-sign-key":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire prove: --proof-lock-sign-key requires a private key file path")
				return 2
			}
			i++
			proofLockSignKey = args[i]
		case strings.HasPrefix(a, "--proof-lock-sign-key="):
			proofLockSignKey = strings.TrimPrefix(a, "--proof-lock-sign-key=")
		case a == "--goal":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire prove: --goal requires a flow or tag name")
				return 2
			}
			i++
			opts.Goal = args[i]
		case strings.HasPrefix(a, "--goal="):
			opts.Goal = strings.TrimPrefix(a, "--goal=")
		case a == "--forbid":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire prove: --forbid requires a comma-separated tag list")
				return 2
			}
			i++
			tuple := splitCSVFlag(args[i])
			if len(tuple) == 0 {
				fmt.Fprintln(os.Stderr, "probatio-ire prove: --forbid requires at least one tag name")
				return 2
			}
			opts.Forbid = append(opts.Forbid, tuple)
		case strings.HasPrefix(a, "--forbid="):
			tuple := splitCSVFlag(strings.TrimPrefix(a, "--forbid="))
			if len(tuple) == 0 {
				fmt.Fprintln(os.Stderr, "probatio-ire prove: --forbid requires at least one tag name")
				return 2
			}
			opts.Forbid = append(opts.Forbid, tuple)
		case a == "--max-steps" || strings.HasPrefix(a, "--max-steps="):
			val := strings.TrimPrefix(a, "--max-steps=")
			if a == "--max-steps" {
				if i+1 >= len(args) {
					fmt.Fprintln(os.Stderr, "probatio-ire prove: --max-steps requires an integer")
					return 2
				}
				i++
				val = args[i]
			}
			n, err := strconv.Atoi(val)
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire prove: invalid --max-steps %q\n", val)
				return 2
			}
			opts.MaxSteps = n
		case a == "--max-states" || strings.HasPrefix(a, "--max-states="):
			val := strings.TrimPrefix(a, "--max-states=")
			if a == "--max-states" {
				if i+1 >= len(args) {
					fmt.Fprintln(os.Stderr, "probatio-ire prove: --max-states requires an integer")
					return 2
				}
				i++
				val = args[i]
			}
			n, err := strconv.Atoi(val)
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire prove: invalid --max-states %q\n", val)
				return 2
			}
			opts.MaxStates = n
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire prove: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--goal <flow|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>")
		return 2
	}
	if proofLockOut != "" && strings.TrimSpace(opts.Solver) == "" {
		fmt.Fprintln(os.Stderr, "probatio-ire prove: --proof-lock-out requires --solver <bin>")
		return 2
	}
	if proofLockSignKey != "" && proofLockOut == "" {
		fmt.Fprintln(os.Stderr, "probatio-ire prove: --proof-lock-sign-key requires --proof-lock-out <file>")
		return 2
	}
	cp, ds := driver.Check(pos[0])
	if cp == nil {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	var fatal []diag.Diagnostic
	var suppressed []diag.Diagnostic
	for _, d := range ds {
		switch d.Code {
		case "E_FLOW_ORDER", "E_TAG_CONSUMED", "E_TAG_CONSUMED_IN_LOOP", "E_OVERFLOW", "E_DIV_ZERO":
			// Surface through prove report with shortest counterexample traces.
			suppressed = append(suppressed, d)
		default:
			fatal = append(fatal, d)
		}
	}
	if len(fatal) > 0 {
		emitDiagnostics(fatal, asJSON)
		return 1
	}
	rep := prove.Run(context.Background(), pos[0], cp, opts)
	if len(suppressed) > 0 && rep.Verdict != "FAIL" {
		// Fail closed so prove never masks a static checker violation.
		for _, d := range suppressed {
			rep.Findings = append(rep.Findings, prove.Finding{
				Severity: "FAIL",
				Code:     d.Code,
				Subject:  d.Symbol,
				Message:  d.Message,
			})
		}
		rep.Verdict = "FAIL"
	}
	if proofLockOut != "" && rep.Verdict != "FAIL" {
		pl, err := smt.BuildProofLockFromResultsStrict(opts.Solver, rep.SMTUnits, rep.SMT)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire prove: build proof lock: %v\n", err)
			return 1
		}
		if proofLockSignKey != "" {
			priv, _, err := witness.LoadPrivateKey(proofLockSignKey)
			if err != nil {
				fmt.Fprintf(os.Stderr, "probatio-ire prove: load signing key: %v\n", err)
				return 1
			}
			if err := smt.SignProofLock(&pl, priv); err != nil {
				fmt.Fprintf(os.Stderr, "probatio-ire prove: sign proof lock: %v\n", err)
				return 1
			}
		}
		b, err := smt.FormatProofLockJSON(pl)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire prove: encode proof lock: %v\n", err)
			return 1
		}
		if err := os.WriteFile(proofLockOut, b, 0644); err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire prove: write proof lock: %v\n", err)
			return 1
		}
	}
	if asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(rep)
	} else {
		fmt.Print(prove.FormatText(rep))
	}
	switch rep.Verdict {
	case "PASS":
		return 0
	case "UNVERIFIED":
		return 2
	default:
		return 1
	}
}

func cmdSynthesize(args []string) int {
	goal := ""
	format := "text"
	var fromTags []string
	opts := prove.Options{MaxSteps: prove.DefaultMaxSteps, MaxStates: prove.DefaultMaxStates}
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--goal" || a == "-g":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire synthesize: --goal requires a flow or tag name")
				return 2
			}
			i++
			goal = args[i]
		case strings.HasPrefix(a, "--goal="):
			goal = strings.TrimPrefix(a, "--goal=")
		case a == "--from":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire synthesize: --from requires comma-separated tag names")
				return 2
			}
			i++
			fromTags = append(fromTags, splitCSVFlag(args[i])...)
		case strings.HasPrefix(a, "--from="):
			fromTags = append(fromTags, splitCSVFlag(strings.TrimPrefix(a, "--from="))...)
		case a == "--format" || a == "-f":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire synthesize: --format requires text, json, ire, or mermaid")
				return 2
			}
			i++
			format = args[i]
		case strings.HasPrefix(a, "--format="):
			format = strings.TrimPrefix(a, "--format=")
		case a == "--json":
			format = "json"
		case a == "--max-steps" || strings.HasPrefix(a, "--max-steps="):
			val := strings.TrimPrefix(a, "--max-steps=")
			if a == "--max-steps" {
				if i+1 >= len(args) {
					fmt.Fprintln(os.Stderr, "probatio-ire synthesize: --max-steps requires an integer")
					return 2
				}
				i++
				val = args[i]
			}
			n, err := strconv.Atoi(val)
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire synthesize: invalid --max-steps %q\n", val)
				return 2
			}
			opts.MaxSteps = n
		case a == "--max-states" || strings.HasPrefix(a, "--max-states="):
			val := strings.TrimPrefix(a, "--max-states=")
			if a == "--max-states" {
				if i+1 >= len(args) {
					fmt.Fprintln(os.Stderr, "probatio-ire synthesize: --max-states requires an integer")
					return 2
				}
				i++
				val = args[i]
			}
			n, err := strconv.Atoi(val)
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire synthesize: invalid --max-states %q\n", val)
				return 2
			}
			opts.MaxStates = n
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire synthesize: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 || strings.TrimSpace(goal) == "" {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire synthesize --goal <flow|tag> [--from <t1,t2>] [--format text|json|ire|mermaid] [--max-steps <N>] [--max-states <N>] <path>")
		return 2
	}
	switch format {
	case "text", "json", "ire", "mermaid":
	default:
		fmt.Fprintf(os.Stderr, "probatio-ire synthesize: unsupported format %q (use text, json, ire, or mermaid)\n", format)
		return 2
	}
	cp, ds := driver.Check(pos[0])
	if len(ds) > 0 {
		emitDiagnostics(ds, format == "json")
		return 1
	}
	res := prove.Synthesize(cp, goal, fromTags, opts)
	out, err := prove.FormatSynth(cp, res, format)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire synthesize: %v\n", err)
		if res.Bounded && !res.Reachable && res.Error == "" {
			return 2
		}
		return 1
	}
	fmt.Print(out)
	if res.Reachable {
		return 0
	}
	if res.Bounded && res.Error == "" {
		return 2
	}
	return 1
}

func cmdEmitSMT(args []string) int {
	outFile := ""
	outDir := ""
	fnFilter := ""
	asJSON := false
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "-o" || a == "--out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-smt: -o requires a path")
				return 2
			}
			i++
			outFile = args[i]
		case a == "--out-dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-smt: --out-dir requires a directory")
				return 2
			}
			i++
			outDir = args[i]
		case a == "--fn":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire emit-smt: --fn requires a function name")
				return 2
			}
			i++
			fnFilter = args[i]
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire emit-smt: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire emit-smt [-o <file> | --out-dir <dir>] [--fn <name>] [--json] <path>")
		return 2
	}
	if outFile != "" && outDir != "" {
		fmt.Fprintln(os.Stderr, "probatio-ire emit-smt: -o and --out-dir are mutually exclusive")
		return 2
	}
	cp, ds := driver.Check(pos[0])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	var units []*smt.FuncUnit
	if fnFilter != "" {
		u, err := smt.EmitFunction(cp, fnFilter)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire emit-smt: %v\n", err)
			return 1
		}
		units = []*smt.FuncUnit{u}
	} else {
		units = smt.EmitProgram(cp)
	}
	if outDir != "" {
		if err := os.MkdirAll(outDir, 0755); err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire emit-smt: %v\n", err)
			return 1
		}
		for _, u := range units {
			dst := filepath.Join(outDir, u.Name+".smt2")
			if err := os.WriteFile(dst, []byte(smt.StandaloneScript(u)), 0644); err != nil {
				fmt.Fprintf(os.Stderr, "probatio-ire emit-smt: %v\n", err)
				return 1
			}
		}
	} else if outFile != "" {
		body := smt.CombineScripts(units)
		if len(units) == 1 {
			body = smt.StandaloneScript(units[0])
		}
		if err := os.WriteFile(outFile, []byte(body), 0644); err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire emit-smt: %v\n", err)
			return 1
		}
	} else if !asJSON {
		if len(units) == 1 {
			fmt.Print(smt.StandaloneScript(units[0]))
		} else {
			fmt.Print(smt.CombineScripts(units))
		}
	}
	if asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(map[string]any{"target": pos[0], "functions": units})
	}
	return 0
}

func cmdScanPurity(args []string) int {
	var outPath, srcDir, waiversPath, goRoot, goVer, goos, goarch string
	var pkgs []string
	asJSON := false
	showImpact := false
	defaultPkgs := []string{"bytes", "math", "math/big", "math/bits", "path", "strconv", "strings", "unicode/utf8"}
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--impact":
			showImpact = true
		case a == "-o" || a == "--out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire scan-purity: missing value for "+a)
				return 2
			}
			i++
			outPath = args[i]
		case strings.HasPrefix(a, "--out="):
			outPath = strings.TrimPrefix(a, "--out=")
		case a == "--pkg":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire scan-purity: missing value for --pkg")
				return 2
			}
			i++
			pkgs = append(pkgs, args[i])
		case strings.HasPrefix(a, "--pkg="):
			pkgs = append(pkgs, strings.TrimPrefix(a, "--pkg="))
		case a == "--src-dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire scan-purity: missing value for --src-dir")
				return 2
			}
			i++
			srcDir = args[i]
		case a == "--goroot":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire scan-purity: missing value for --goroot")
				return 2
			}
			i++
			goRoot = args[i]
		case a == "--waivers":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-ire scan-purity: missing value for --waivers")
				return 2
			}
			i++
			waiversPath = args[i]
		case a == "--go-version":
			if i+1 >= len(args) {
				return 2
			}
			i++
			goVer = args[i]
		case a == "--goos":
			if i+1 >= len(args) {
				return 2
			}
			i++
			goos = args[i]
		case a == "--goarch":
			if i+1 >= len(args) {
				return 2
			}
			i++
			goarch = args[i]
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire scan-purity: unknown flag %q\n", a)
			return 2
		default:
			pkgs = append(pkgs, a)
		}
	}
	if len(pkgs) == 0 {
		pkgs = defaultPkgs
	}
	lf, err := purity.Scan(pkgs, purity.Options{
		GoRoot:      goRoot,
		SrcDir:      srcDir,
		GoVersion:   goVer,
		GOOS:        goos,
		GOARCH:      goarch,
		WaiversPath: waiversPath,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire scan-purity: %v\n", err)
		return 1
	}
	raw, err := json.MarshalIndent(lf, "", "  ")
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire scan-purity: %v\n", err)
		return 1
	}
	raw = append(raw, '\n')
	if outPath != "" {
		if err := os.WriteFile(outPath, raw, 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire scan-purity: write %s: %v\n", outPath, err)
			return 1
		}
		if asJSON {
			_, _ = os.Stdout.Write(raw)
		} else {
			fmt.Fprintf(os.Stdout, "wrote purity lockfile: %s (%s %s/%s, %d packages)\n", outPath, lf.GoVersion, lf.GOOS, lf.GOARCH, len(lf.Packages))
		}
		return 0
	}
	if showImpact {
		if asJSON {
			bi, _ := json.MarshalIndent(lf.BlockerImpact, "", "  ")
			_, _ = os.Stdout.Write(append(bi, '\n'))
			return 0
		}
		if len(lf.BlockerImpact) == 0 {
			fmt.Fprintln(os.Stdout, "no purity blockers found")
			return 0
		}
		fmt.Fprintf(os.Stdout, "%-6s %-8s %s\n", "SOLE", "BLOCKED", "BLOCKER")
		for _, e := range lf.BlockerImpact {
			fmt.Fprintf(os.Stdout, "%-6d %-8d %s\n", e.SoleBlockerCount, e.BlockedCount, e.Blocker)
		}
		return 0
	}
	_, _ = os.Stdout.Write(raw)
	return 0
}
