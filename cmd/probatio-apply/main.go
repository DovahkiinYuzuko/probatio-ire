// Command probatio-apply independently validates and applies a Probatio Ire
// dry-run plan JSON file. It imports zero probatio-ire/internal/*
// packages and relies only on Go's standard library plus the strict raw-JSON
// representation from probatio-ire/runtime/rt.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"probatio-ire/runtime/rt"
	"strings"
)

type planDocument struct {
	DryRun         bool
	Count          int
	ManifestSHA256 string
	HasArgs        bool
	Args           []string
	Files          []planFile
	BaseFiles      []planFile
	HasBaseFiles   bool
	Schemas        map[string]schemaRule
	Reads          []rt.PlanRead
	HasReads       bool
	Plan           []planOp
	Witnesses      []rt.PlanWitness
	ProofMeta      *rt.PlanProofMeta
}

type planFile struct {
	Schema string
	File   string
	SHA256 string
}

type schemaRule struct {
	File   string
	Fields []fieldRule
}

type fieldRule struct {
	Path           string
	Base           string
	Optional       bool
	IsUnion        bool
	StringLiterals []string
	IntLiterals    []int64
	FloatLiterals  []float64
	BoolLiterals   []bool
	Constraints    []constraintRule
}

type constraintRule struct {
	Kind    string
	MinInt  *int64
	MaxInt  *int64
	MinFlt  *float64
	MaxFlt  *float64
	IsFloat bool
	Arg     string
}

type planOp struct {
	Flow        string
	Schema      string
	File        string
	Op          string
	Key         string
	Dynamic     bool
	Allow       []string
	OldJSON     string
	HasOld      bool
	NewJSON     string
	HasNew      bool
	Origin      string
	WitnessRefs []string
}

type policyDoc struct {
	PolicyVersion         int
	ManifestSHA256        string
	BinarySHA256          string
	HasDeterministic      bool
	Deterministic         bool
	AllowedFiles          map[string]bool
	AllowedExternPackages []string
	HasWrites             bool
	AllowedWrites         map[string][]string
	HasFlowWrites         bool
	FlowWrites            map[string][]string
	RequiredTags          []string
	FlowRequiredTags      map[string][]string
	FlowConsumedTags      map[string][]string
	Invariants             []rt.InvariantRule
	HasSchemas             bool
	Schemas                map[string]schemaRule
	RequireProofVerifier   string
	RequireProofLockSHA256 string
	HasRequireProofSigned  bool
	RequireProofLockSigned bool
	RequireProofLockKeyID  string
}

type applyOptions struct {
	BaseDir            string
	PolicyPath         string
	BaselinePolicyPath string
	ProofLockPath      string
	ProofLockPubPath   string
	AllowNoPolicy      bool
	Rollback           bool
	CheckOnly          bool
	RollbackOut        string
	ReplayBin          string
	ReplaySHA256       string
	WitnessMermaidOut  string
	Rebase             bool
	RebaseAfter        string
	ExtraPlans         []string
}

type applyResult struct {
	OK                   bool     `json:"ok"`
	CheckOnly            bool     `json:"check_only"`
	Applied              int      `json:"applied_ops"`
	Files                []string `json:"updated_files"`
	RollbackFile         string   `json:"rollback_file,omitempty"`
	Replayed             bool     `json:"replayed,omitempty"`
	Rebased              bool     `json:"rebased,omitempty"`
	PlansApplied         int      `json:"plans_applied,omitempty"`
	WitnessesChecked     int      `json:"witnesses_checked,omitempty"`
	WitnessesUnsupported int      `json:"witnesses_unsupported,omitempty"`
	InvariantsChecked    int      `json:"invariants_checked,omitempty"`
	WitnessMermaidFile   string   `json:"witness_mermaid_file,omitempty"`
	ProofVerifier        string   `json:"proof_verifier,omitempty"`
	ProofLockSHA256      string   `json:"proof_lock_sha256,omitempty"`
	ProofVCs             int      `json:"proof_vcs,omitempty"`
	ProofKernelChecked   bool     `json:"proof_kernel_checked,omitempty"`
	ProofSignedVerified  bool     `json:"proof_signed_verified,omitempty"`
	ProofKeyID           string   `json:"proof_key_id,omitempty"`
	Error                string   `json:"error,omitempty"`
}

func main() {
	os.Exit(runCLI(os.Args[1:]))
}

func runCLI(args []string) int {
	baseDir := "."
	policyPath := ""
	baselinePolicyPath := ""
	proofLockPath := ""
	proofLockPubPath := ""
	rollbackOut := ""
	replayBin := ""
	replaySHA256 := ""
	witnessMermaidOut := ""
	allowNoPolicy := false
	rollbackMode := false
	rebaseMode := false
	rebaseAfter := ""
	checkOnly := false
	asJSON := false
	var pos []string

	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "-h" || a == "--help" || a == "help":
			printUsage(os.Stdout)
			return 0
		case a == "--dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --dir")
				return 2
			}
			i++
			baseDir = args[i]
		case strings.HasPrefix(a, "--dir="):
			baseDir = strings.TrimPrefix(a, "--dir=")
		case a == "--policy":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --policy")
				return 2
			}
			i++
			policyPath = args[i]
		case strings.HasPrefix(a, "--policy="):
			policyPath = strings.TrimPrefix(a, "--policy=")
		case a == "--baseline-policy":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --baseline-policy")
				return 2
			}
			i++
			baselinePolicyPath = args[i]
		case strings.HasPrefix(a, "--baseline-policy="):
			baselinePolicyPath = strings.TrimPrefix(a, "--baseline-policy=")
		case a == "--proof-lock":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --proof-lock")
				return 2
			}
			i++
			proofLockPath = args[i]
		case strings.HasPrefix(a, "--proof-lock="):
			proofLockPath = strings.TrimPrefix(a, "--proof-lock=")
		case a == "--proof-lock-pub":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --proof-lock-pub")
				return 2
			}
			i++
			proofLockPubPath = args[i]
		case strings.HasPrefix(a, "--proof-lock-pub="):
			proofLockPubPath = strings.TrimPrefix(a, "--proof-lock-pub=")
		case a == "--rollback-out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --rollback-out")
				return 2
			}
			i++
			rollbackOut = args[i]
		case strings.HasPrefix(a, "--rollback-out="):
			rollbackOut = strings.TrimPrefix(a, "--rollback-out=")
		case a == "--replay-bin":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --replay-bin")
				return 2
			}
			i++
			replayBin = args[i]
		case strings.HasPrefix(a, "--replay-bin="):
			replayBin = strings.TrimPrefix(a, "--replay-bin=")
		case a == "--replay-sha256":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --replay-sha256")
				return 2
			}
			i++
			replaySHA256 = args[i]
		case strings.HasPrefix(a, "--replay-sha256="):
			replaySHA256 = strings.TrimPrefix(a, "--replay-sha256=")
		case a == "--witness-mermaid-out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --witness-mermaid-out")
				return 2
			}
			i++
			witnessMermaidOut = args[i]
		case strings.HasPrefix(a, "--witness-mermaid-out="):
			witnessMermaidOut = strings.TrimPrefix(a, "--witness-mermaid-out=")
		case a == "--allow-no-policy":
			allowNoPolicy = true
		case a == "--rollback":
			rollbackMode = true
		case a == "--rebase":
			rebaseMode = true
		case a == "--rebase-after":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "probatio-apply: missing argument for --rebase-after")
				return 2
			}
			i++
			rebaseAfter = args[i]
		case strings.HasPrefix(a, "--rebase-after="):
			rebaseAfter = strings.TrimPrefix(a, "--rebase-after=")
		case a == "--check-only":
			checkOnly = true
		case a == "--json":
			asJSON = true
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-apply: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if rebaseMode && rebaseAfter != "" {
		fmt.Fprintln(os.Stderr, "probatio-apply: --rebase and --rebase-after cannot be combined")
		return 2
	}
	if (rebaseMode || rebaseAfter != "") && rollbackMode {
		fmt.Fprintln(os.Stderr, "probatio-apply: --rollback cannot be combined with --rebase or --rebase-after")
		return 2
	}
	if proofLockPubPath != "" && proofLockPath == "" {
		fmt.Fprintln(os.Stderr, "probatio-apply: --proof-lock-pub requires --proof-lock")
		return 2
	}
	var res applyResult
	var err error
	opts := applyOptions{
		BaseDir:            baseDir,
		PolicyPath:         policyPath,
		BaselinePolicyPath: baselinePolicyPath,
		ProofLockPath:      proofLockPath,
		ProofLockPubPath:   proofLockPubPath,
		AllowNoPolicy:      allowNoPolicy,
		Rollback:           rollbackMode,
		CheckOnly:          checkOnly,
		RollbackOut:        rollbackOut,
		ReplayBin:          replayBin,
		ReplaySHA256:       replaySHA256,
		WitnessMermaidOut:  witnessMermaidOut,
		Rebase:             rebaseMode,
		RebaseAfter:        rebaseAfter,
	}
	switch {
	case rebaseMode:
		if len(pos) < 2 {
			fmt.Fprintln(os.Stderr, "probatio-apply: --rebase requires at least 2 plan files")
			return 2
		}
		res, err = applyRebasePlansWithOptions(pos, opts)
	case rebaseAfter != "":
		if len(pos) != 1 {
			fmt.Fprintln(os.Stderr, "probatio-apply: --rebase-after requires exactly 1 subsequent plan file")
			return 2
		}
		res, err = applyRebasePlansWithOptions(pos, opts)
	default:
		if len(pos) != 1 {
			printUsage(os.Stderr)
			return 2
		}
		res, err = applyPlanWithOptions(pos[0], opts)
	}
	if err != nil {
		res.OK = false
		res.Error = err.Error()
		if asJSON {
			writeJSON(os.Stdout, res)
		} else {
			fmt.Fprintln(os.Stderr, "probatio-apply error:", err)
		}
		return 1
	}
	if asJSON {
		writeJSON(os.Stdout, res)
	} else if checkOnly {
		fmt.Printf("plan valid (%d op(s), %d file(s) would be updated)\n", res.Applied, len(res.Files))
	} else {
		fmt.Printf("applied %d op(s) across %d file(s)\n", res.Applied, len(res.Files))
	}
	return 0
}

func printUsage(w *os.File) {
	fmt.Fprintln(w, "Usage: probatio-apply --policy <policy.json> [--baseline-policy <old-policy.json>] [--proof-lock <proof.lock.json>] [--proof-lock-pub <pub.json>] [--dir <base-dir>] [--rollback] [--rebase | --rebase-after <prior-or-rollback.json>] [--rollback-out <inverse.json>] [--replay-bin <compiled-bin>] [--replay-sha256 <hex>] [--witness-mermaid-out <file.mmd>] [--check-only] [--allow-no-policy] [--json] <plan.json> [plan2.json ...]")
}

func writeJSON(w *os.File, v any) {
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
}
