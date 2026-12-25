package main

import (
	"fmt"
	"os"
	"probatio-ire/internal/diag"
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
  probatio-ire emit-go [-o <file> | --out-dir <dir>] [--package <name>] [--module <path>] [--target <cli|lib|wasm>] [--js-namespace <name>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>
  probatio-ire build [-o <bin>] [--target <cli|wasm>] [--module <path>] [--js-namespace <name>] [--no-wasm-exec] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>
  probatio-ire run [--dry-run] [--plan-out <file>] [--backend <auto|eval|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]
  probatio-ire plan [-o|--out|--plan-out <file>] [--backend <auto|eval|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]
  probatio-ire validate [--data <file>] [--json] <path>
  probatio-ire manifest [--format json|text|mermaid|policy|dag|dag-json|tools-schema] [--baseline-manifest <manifest.json>] [--binary <bin>] [--binary-sha256 <hex>] [--require-tag <TagA,TagB>]... [--json] <path>
  probatio-ire diff [--fail-on-expand] [--fail-on-relax] [--json] <old-manifest.json> <path>
  probatio-ire trace-check [--quiet-unused] [--json] <trace-lock.json> <path>
  probatio-ire prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--proof-lock-sign-key <priv.json>] [--goal <flow|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>
  probatio-ire synthesize --goal <flow|tag> [--from <t1,t2>] [--format text|json|ire|mermaid] [--max-steps <N>] [--max-states <N>] <path>
  probatio-ire emit-smt [-o <file> | --out-dir <dir>] [--fn <name>] [--json] <path>
  probatio-ire scan-purity [-o|--out <file>] [--pkg <import>]... [--src-dir <dir>] [--goroot <dir>] [--waivers <file>] [--go-version <ver>] [--goos <os>] [--goarch <arch>] [--impact] [--json] [pkg...]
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
