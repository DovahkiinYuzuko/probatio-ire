// Command probatio-apply independently validates and applies a Probatio Ire
// dry-run plan JSON file. It imports zero probatio-ire/internal/*
// packages and relies only on Go's standard library plus the strict raw-JSON
// representation from probatio-ire/runtime/rt.
package main

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/big"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"time"

	"probatio-ire/runtime/rt"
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
	PolicyVersion    int
	ManifestSHA256   string
	BinarySHA256     string
	HasDeterministic      bool
	Deterministic         bool
	AllowedFiles          map[string]bool
	AllowedExternPackages []string
	HasWrites             bool
	AllowedWrites    map[string][]string
	HasFlowWrites    bool
	FlowWrites       map[string][]string
	RequiredTags     []string
	FlowRequiredTags map[string][]string
	FlowConsumedTags map[string][]string
	Invariants       []rt.InvariantRule
	HasSchemas       bool
	Schemas          map[string]schemaRule
}

type applyOptions struct {
	BaseDir            string
	PolicyPath         string
	BaselinePolicyPath string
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
	Error                string   `json:"error,omitempty"`
}

func main() {
	os.Exit(runCLI(os.Args[1:]))
}

func runCLI(args []string) int {
	baseDir := "."
	policyPath := ""
	baselinePolicyPath := ""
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
	var res applyResult
	var err error
	opts := applyOptions{
		BaseDir:            baseDir,
		PolicyPath:         policyPath,
		BaselinePolicyPath: baselinePolicyPath,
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
	fmt.Fprintln(w, "Usage: probatio-apply --policy <policy.json> [--baseline-policy <old-policy.json>] [--dir <base-dir>] [--rollback] [--rebase | --rebase-after <prior-or-rollback.json>] [--rollback-out <inverse.json>] [--replay-bin <compiled-bin>] [--replay-sha256 <hex>] [--witness-mermaid-out <file.mmd>] [--check-only] [--allow-no-policy] [--json] <plan.json> [plan2.json ...]")
}

func writeJSON(w *os.File, v any) {
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
}

// applyPlanFile is a legacy test helper for unit tests that opt out of --policy when policyPath is empty.
func applyPlanFile(planPath, baseDir, policyPath string, checkOnly bool) (applyResult, error) {
	return applyPlanWithOptions(planPath, applyOptions{
		BaseDir:       baseDir,
		PolicyPath:    policyPath,
		AllowNoPolicy: policyPath == "",
		CheckOnly:     checkOnly,
	})
}

func applyPlanWithOptions(planPath string, opts applyOptions) (applyResult, error) {
	if opts.Rebase || opts.RebaseAfter != "" || len(opts.ExtraPlans) > 0 {
		planPaths := append([]string{planPath}, opts.ExtraPlans...)
		return applyRebasePlansWithOptions(planPaths, opts)
	}
	baseDir := opts.BaseDir
	if baseDir == "" {
		baseDir = "."
	}
	policyPath := opts.PolicyPath
	checkOnly := opts.CheckOnly
	res := applyResult{CheckOnly: checkOnly, Files: []string{}}
	if checkOnly && opts.RollbackOut != "" {
		return res, fmt.Errorf("--rollback-out cannot be combined with --check-only")
	}
	if opts.ReplaySHA256 != "" && !isSHA256Hex(opts.ReplaySHA256) {
		return res, fmt.Errorf("--replay-sha256 must be 64 lowercase hex chars")
	}
	if opts.ReplaySHA256 != "" && opts.ReplayBin == "" {
		return res, fmt.Errorf("--replay-sha256 requires --replay-bin")
	}
	if policyPath == "" && !opts.AllowNoPolicy {
		return res, fmt.Errorf("missing required --policy <policy.json> (pass --allow-no-policy to explicitly opt out in local development)")
	}
	if opts.BaselinePolicyPath != "" && policyPath == "" {
		return res, fmt.Errorf("--baseline-policy requires --policy")
	}

	var pol *policyDoc
	var canonPolicyPath string
	var policyInfo os.FileInfo
	if policyPath != "" {
		p, err := loadPolicy(policyPath)
		if err != nil {
			return res, err
		}
		if opts.BaselinePolicyPath != "" {
			basePol, err := loadPolicy(opts.BaselinePolicyPath)
			if err != nil {
				return res, fmt.Errorf("load baseline policy: %w", err)
			}
			if violations := checkPolicyMonotonicLock(basePol, p); len(violations) > 0 {
				return res, fmt.Errorf("baseline policy monotonic lock violated: %s", strings.Join(violations, "; "))
			}
		}
		canonPolicyPath, err = canonicalPath(policyPath)
		if err != nil {
			return res, fmt.Errorf("resolve policy path %s: %w", policyPath, err)
		}
		policyInfo, err = os.Stat(canonPolicyPath)
		if err != nil {
			return res, fmt.Errorf("stat policy %s: %w", policyPath, err)
		}
		pol = p
	}

	raw, err := os.ReadFile(planPath)
	if err != nil {
		return res, fmt.Errorf("read plan %s: %w", planPath, err)
	}
	canonPlanPath, err := canonicalPath(planPath)
	if err != nil {
		return res, fmt.Errorf("resolve plan path %s: %w", planPath, err)
	}
	planInfo, err := os.Stat(canonPlanPath)
	if err != nil {
		return res, fmt.Errorf("stat plan %s: %w", planPath, err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return res, fmt.Errorf("parse strict plan JSON %s: %w", planPath, err)
	}
	doc, err := decodePlan(root)
	if err != nil {
		return res, fmt.Errorf("invalid plan %s: %w", planPath, err)
	}
	if pol != nil && pol.ManifestSHA256 != "" {
		if doc.ManifestSHA256 == "" {
			return res, fmt.Errorf("policy requires manifest_sha256 (%s), but plan omits it", pol.ManifestSHA256)
		}
		if doc.ManifestSHA256 != pol.ManifestSHA256 {
			return res, fmt.Errorf("policy manifest_sha256 mismatch: plan=%s policy=%s", doc.ManifestSHA256, pol.ManifestSHA256)
		}
	}
	wantReplaySHA := opts.ReplaySHA256
	if pol != nil && pol.BinarySHA256 != "" {
		if opts.ReplayBin == "" {
			return res, fmt.Errorf("policy pins binary_sha256 (%s); --replay-bin is required", pol.BinarySHA256)
		}
		if wantReplaySHA != "" && wantReplaySHA != pol.BinarySHA256 {
			return res, fmt.Errorf("--replay-sha256 (%s) does not match policy.binary_sha256 (%s)", wantReplaySHA, pol.BinarySHA256)
		}
		wantReplaySHA = pol.BinarySHA256
	}
	if opts.ReplayBin != "" && pol != nil && pol.HasDeterministic && !pol.Deterministic {
		return res, fmt.Errorf("policy marks program as non-deterministic (impure extern); refusing --replay-bin")
	}

	absBase, err := filepath.Abs(baseDir)
	if err != nil {
		return res, fmt.Errorf("resolve base dir %s: %w", baseDir, err)
	}
	canonBase, err := canonicalPath(absBase)
	if err != nil {
		return res, fmt.Errorf("canonicalize base dir %s: %w", baseDir, err)
	}
	baseRoot, err := openNoSymlinkDirRoot(canonBase, baseDir)
	if err != nil {
		return res, fmt.Errorf("open base dir %s: %w", baseDir, err)
	}
	defer baseRoot.Close()
	var openRoots []*os.Root
	defer func() {
		for _, r := range openRoots {
			_ = r.Close()
		}
	}()

	bySchema := make(map[string]*targetFile, len(doc.Files))
	seenCanon := make(map[string]string, len(doc.Files))
	seenInfos := make([]*targetFile, 0, len(doc.Files))

	for _, pf := range doc.Files {
		if _, dup := bySchema[pf.Schema]; dup {
			return res, fmt.Errorf("duplicate file entry for schema %q", pf.Schema)
		}
		if !isSHA256Hex(pf.SHA256) {
			return res, fmt.Errorf("schema %q has invalid sha256 digest %q", pf.Schema, pf.SHA256)
		}
		rule, hasRule := doc.Schemas[pf.Schema]
		if !hasRule {
			return res, fmt.Errorf("schema %q listed in files is missing from schemas section", pf.Schema)
		}
		if err := validateCanonicalPlanPath(pf.File); err != nil {
			return res, fmt.Errorf("schema %q: %w", pf.Schema, err)
		}
		if err := validateCanonicalPlanPath(rule.File); err != nil {
			return res, fmt.Errorf("schema %q rule: %w", pf.Schema, err)
		}
		if rule.File != pf.File {
			return res, fmt.Errorf("schema %q file path mismatch: files=%q schemas=%q", pf.Schema, pf.File, rule.File)
		}
		cleanFile := filepath.FromSlash(pf.File)
		if pol != nil {
			if !pol.AllowedFiles[pf.File] {
				return res, fmt.Errorf("policy denied file %q for schema %q", pf.File, pf.Schema)
			}
			if !pol.HasSchemas {
				return res, fmt.Errorf("policy missing required pinned \"schemas\" section")
			}
			pinned, ok := pol.Schemas[pf.Schema]
			if !ok {
				return res, fmt.Errorf("policy denied unpinned schema %q", pf.Schema)
			}
			if reason := diffSchemaRule(rule, pinned); reason != "" {
				return res, fmt.Errorf("policy schema mismatch for %q: %s", pf.Schema, reason)
			}
		}
		if pf.File == "" {
			return res, fmt.Errorf("schema %q has empty file path", pf.Schema)
		}
		full := cleanFile
		if !filepath.IsAbs(full) {
			relCheck := filepath.ToSlash(cleanFile)
			if relCheck == ".." || strings.HasPrefix(relCheck, "../") {
				return res, fmt.Errorf("schema %q path %q escapes base directory", pf.Schema, pf.File)
			}
			full = filepath.Join(canonBase, cleanFile)
		}
		parentRoot, baseName, err := openNoSymlinkTargetInRoot(baseRoot, canonBase, full, pf.File)
		if err != nil {
			return res, fmt.Errorf("schema %q: %w", pf.Schema, err)
		}
		openRoots = append(openRoots, parentRoot)
		canon, err := canonicalPath(full)
		if err != nil {
			return res, fmt.Errorf("resolve %s: %w", full, err)
		}
		relCanon, relErr := filepath.Rel(canonBase, canon)
		if relErr != nil || relCanon == ".." || strings.HasPrefix(relCanon, ".."+string(filepath.Separator)) || filepath.IsAbs(relCanon) {
			return res, fmt.Errorf("schema %q path %q escapes base directory %s", pf.Schema, pf.File, baseDir)
		}
		linfo, lerr := parentRoot.Lstat(baseName)
		if lerr != nil {
			return res, fmt.Errorf("schema %q: stat %s: %w", pf.Schema, pf.File, lerr)
		}
		canonKey := canonMapKey(canon)
		if prev, dup := seenCanon[canonKey]; dup {
			return res, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev, pf.Schema, canon)
		}
		for _, prev := range seenInfos {
			if prev.info != nil && os.SameFile(prev.info, linfo) {
				return res, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev.spec.Schema, pf.Schema, canon)
			}
		}
		seenCanon[canonKey] = pf.Schema
		tf := &targetFile{
			spec:       pf,
			rule:       rule,
			format:     rt.DetectFormat(pf.File),
			fullPath:   full,
			canonPath:  canon,
			parentRoot: parentRoot,
			baseName:   baseName,
			info:       linfo,
		}
		seenInfos = append(seenInfos, tf)
		bySchema[pf.Schema] = tf
	}

	// Validate every op's metadata and allowlist before opening any target file.
	for i, op := range doc.Plan {
		tf, ok := bySchema[op.Schema]
		if !ok {
			return res, fmt.Errorf("plan[%d]: schema %q missing from files/schemas snapshots", i, op.Schema)
		}
		if err := validateCanonicalPlanPath(op.File); err != nil {
			return res, fmt.Errorf("plan[%d]: %w", i, err)
		}
		if op.File != tf.spec.File {
			return res, fmt.Errorf("plan[%d]: file path mismatch for schema %q (%q vs %q)", i, op.Schema, op.File, tf.spec.File)
		}
		if _, err := rt.ValidateDotPath(op.Key); err != nil {
			return res, fmt.Errorf("plan[%d]: invalid key %q: %w", i, op.Key, err)
		}
		if len(op.Allow) == 0 {
			return res, fmt.Errorf("plan[%d]: missing non-empty allowlist for key %q", i, op.Key)
		}
		for _, a := range op.Allow {
			if a != "" {
				if _, err := rt.ValidateDotPath(a); err != nil {
					return res, fmt.Errorf("plan[%d]: invalid allowlist entry %q: %w", i, a, err)
				}
			}
		}
		if !rt.KeyAllowed(op.Allow, op.Key) {
			return res, fmt.Errorf("plan[%d]: key %q is outside allowlist [%s]", i, op.Key, strings.Join(op.Allow, ", "))
		}
		if !schemaRuleHasKey(tf.rule, op.Key) {
			return res, fmt.Errorf("plan[%d]: key %q is not declared in schema %q", i, op.Key, op.Schema)
		}
		if pol != nil && pol.HasWrites {
			allowed := pol.AllowedWrites[op.Schema]
			if !rt.KeyAllowed(allowed, op.Key) {
				return res, fmt.Errorf("plan[%d]: policy denied write to %s.%s", i, op.Schema, op.Key)
			}
			for _, a := range op.Allow {
				if !rt.KeyAllowed(allowed, a) {
					return res, fmt.Errorf("plan[%d]: policy denied allowlist entry %q for schema %q", i, a, op.Schema)
				}
			}
		}
		if pol != nil && pol.HasFlowWrites {
			if op.Flow == "" {
				return res, fmt.Errorf("plan[%d]: policy requires non-empty flow name for write to %s.%s", i, op.Schema, op.Key)
			}
			if !flowWriteAllowed(pol.FlowWrites[op.Flow], op.Schema, op.Key) {
				return res, fmt.Errorf("plan[%d]: policy denied flow %q write to %s.%s", i, op.Flow, op.Schema, op.Key)
			}
			for _, a := range op.Allow {
				if !flowWriteAllowed(pol.FlowWrites[op.Flow], op.Schema, a) {
					return res, fmt.Errorf("plan[%d]: policy denied flow %q allowlist entry %q for schema %q", i, op.Flow, a, op.Schema)
				}
			}
		}
		tf.touched = true
	}

	// Pre-resolve optional output destinations before mutating any target file.
	var rollbackTarget *preparedOutput
	if opts.RollbackOut != "" {
		po, err := prepareOutputTarget(opts.RollbackOut)
		if err != nil {
			return res, fmt.Errorf("prepare rollback output %s: %w", opts.RollbackOut, err)
		}
		defer po.root.Close()
		rollbackTarget = po
	}
	var mermaidTarget *preparedOutput
	if opts.WitnessMermaidOut != "" {
		po, err := prepareOutputTarget(opts.WitnessMermaidOut)
		if err != nil {
			return res, fmt.Errorf("prepare witness mermaid output %s: %w", opts.WitnessMermaidOut, err)
		}
		defer po.root.Close()
		mermaidTarget = po
	}

	schemaNames := make([]string, 0, len(bySchema))
	allCanons := make([]string, 0, len(bySchema))
	for name, tf := range bySchema {
		schemaNames = append(schemaNames, name)
		allCanons = append(allCanons, tf.canonPath)
	}
	sort.Strings(schemaNames)

	buildCollisionEntries := func(refreshOutputs bool) ([]pathCollisionEntry, error) {
		entries := make([]pathCollisionEntry, 0, len(schemaNames)+4)
		entries = append(entries, pathCollisionEntry{label: "plan", canonPath: canonPlanPath, info: planInfo})
		if canonPolicyPath != "" {
			entries = append(entries, pathCollisionEntry{label: "policy", canonPath: canonPolicyPath, info: policyInfo})
		}
		for _, name := range schemaNames {
			tf := bySchema[name]
			info := tf.info
			if info == nil && tf.parentRoot != nil {
				if fi, serr := tf.parentRoot.Lstat(tf.baseName); serr == nil {
					info = fi
				}
			}
			entries = append(entries, pathCollisionEntry{label: "schema " + name, schemaName: name, isSchema: true, canonPath: tf.canonPath, info: info})
		}
		if rollbackTarget != nil {
			if refreshOutputs {
				fi, serr := rejectLeafSymlink(rollbackTarget.root, rollbackTarget.baseName, rollbackTarget.display, false)
				if serr != nil {
					return nil, fmt.Errorf("prepare rollback output %s: %w", opts.RollbackOut, serr)
				}
				rollbackTarget.info = fi
			}
			entries = append(entries, pathCollisionEntry{label: "rollback output", canonPath: rollbackTarget.canonPath, info: rollbackTarget.info})
		}
		if mermaidTarget != nil {
			if refreshOutputs {
				fi, serr := rejectLeafSymlink(mermaidTarget.root, mermaidTarget.baseName, mermaidTarget.display, false)
				if serr != nil {
					return nil, fmt.Errorf("prepare witness mermaid output %s: %w", opts.WitnessMermaidOut, serr)
				}
				mermaidTarget.info = fi
			}
			entries = append(entries, pathCollisionEntry{label: "witness mermaid output", canonPath: mermaidTarget.canonPath, info: mermaidTarget.info})
		}
		return entries, nil
	}
	preEntries, err := buildCollisionEntries(false)
	if err != nil {
		return res, err
	}
	if err := checkOutputAndInputCollisionsForOS(preEntries, runtime.GOOS); err != nil {
		return res, err
	}

	// Hold cross-process advisory locks across SHA-256 verification, witness checks,
	// replay verification, atomic apply, and best-effort rollback.
	if len(allCanons) > 0 {
		var flocks *rt.FileLockSet
		var lerr error
		if checkOnly {
			flocks, lerr = rt.AcquireFileLocksReadOnly(allCanons, rt.DefaultLockTimeout)
		} else {
			var fbDir string
			fbDir, lerr = prepareUserFallbackLockDir(os.TempDir())
			if lerr == nil {
				flocks, lerr = rt.AcquireFileLocksWithFallbackDir(allCanons, fbDir, rt.DefaultLockTimeout)
			}
		}
		if lerr != nil {
			return res, fmt.Errorf("acquire advisory file locks: %w", lerr)
		}
		defer flocks.Release()
	}

	invSchemas := make(map[string]bool)
	invOldRefs := make(map[string]bool)
	invNewRefs := make(map[string]bool)
	if pol != nil && len(pol.Invariants) > 0 {
		for _, inv := range pol.Invariants {
			oldKs, newKs, ierr := rt.ExtractTwoStateRefs(inv.Expr)
			if ierr != nil {
				return res, fmt.Errorf("policy invariant %q invalid: %w", inv.Name, ierr)
			}
			for _, sname := range inv.Schemas {
				invSchemas[sname] = true
			}
			for _, rk := range oldKs {
				invOldRefs[rk] = true
				if sname, _, ok := strings.Cut(rk, "."); ok && sname != "" {
					invSchemas[sname] = true
				}
			}
			for _, rk := range newKs {
				invNewRefs[rk] = true
				if sname, _, ok := strings.Cut(rk, "."); ok && sname != "" {
					invSchemas[sname] = true
				}
			}
		}
		for sname := range invSchemas {
			if _, ok := bySchema[sname]; !ok {
				return res, fmt.Errorf("policy invariants reference schema %q missing from plan files snapshot", sname)
			}
		}
	}

	// Read, SHA-256 verify, and strictly parse every snapshotted file (including read-only preconditions).
	stagedFiles := make(map[string][]byte, len(schemaNames))
	loadedFiles := make([]*targetFile, 0, len(schemaNames))
	for _, name := range schemaNames {
		tf := bySchema[name]
		diskRaw, info, err := readFileNoSymlink(tf.parentRoot, tf.baseName, tf.fullPath)
		if err != nil {
			return res, err
		}
		for _, prev := range loadedFiles {
			if prev.info != nil && os.SameFile(prev.info, info) {
				return res, fmt.Errorf("schemas %s and %s alias the same physical file %s", prev.spec.Schema, tf.spec.Schema, tf.canonPath)
			}
		}
		tf.info = info
		tf.origRaw = diskRaw
		tf.perm = info.Mode().Perm()
		loadedFiles = append(loadedFiles, tf)
		sum := sha256.Sum256(diskRaw)
		actual := hex.EncodeToString(sum[:])
		if actual != tf.spec.SHA256 {
			return res, fmt.Errorf("conflict on %s: expected sha256 %s, got %s", tf.spec.File, tf.spec.SHA256, actual)
		}
		stagedFiles[tf.spec.File] = diskRaw
		if tf.touched || len(doc.Witnesses) > 0 || invSchemas[name] {
			if tf.format == "json" {
				tree, err := rt.ParseStrictJSON(diskRaw)
				if err != nil {
					return res, fmt.Errorf("parse strict target JSON %s: %w", tf.spec.File, err)
				}
				if tree.Kind != rt.JSONObject {
					return res, fmt.Errorf("target JSON %s: root must be an object", tf.spec.File)
				}
				tf.tree = tree
			} else {
				vdoc, err := rt.ParseDocumentWithFormat(tf.format, diskRaw)
				if err != nil {
					return res, fmt.Errorf("parse target %s file %s: %w", tf.format, tf.spec.File, err)
				}
				tf.doc = vdoc
			}
		}
	}

	// Capture immutable pre-apply values for 2-state invariants before applying any op in memory.
	preInvEnv := make(map[string][]byte, len(invOldRefs))
	if len(invOldRefs) > 0 {
		if err := captureInvariantEnv(invOldRefs, bySchema, preInvEnv); err != nil {
			return res, fmt.Errorf("capture pre-apply invariant snapshot: %w", err)
		}
	}

	// Re-check canonical and os.SameFile collisions under advisory locks before
	// --check-only mermaid output or any file mutation.
	lockedEntries, err := buildCollisionEntries(true)
	if err != nil {
		return res, err
	}
	if err := checkOutputAndInputCollisionsForOS(lockedEntries, runtime.GOOS); err != nil {
		return res, err
	}

	// Static & unreferenced witness verification against live pre-apply snapshots.
	witnessByID, wCheckedUnref, wUnsupStatic, err := verifyPlanWitnessesStatic(doc, bySchema)
	if err != nil {
		res.WitnessesChecked = wCheckedUnref
		res.WitnessesUnsupported = wUnsupStatic
		return res, fmt.Errorf("witness verification failed: %w", err)
	}
	res.WitnessesChecked = wCheckedUnref
	res.WitnessesUnsupported = wUnsupStatic

	// Optional deterministic replay verification in an isolated staged working directory.
	if opts.ReplayBin != "" {
		if err := verifyReplayPlanWithOptions(opts.ReplayBin, canonBase, wantReplaySHA, doc, stagedFiles); err != nil {
			return res, fmt.Errorf("replay verification failed: %w", err)
		}
		res.Replayed = true
	}

	// Apply operations strictly in memory while checking step-by-step witness freshness
	// (including w.Scope and read staleness), required proof tags, and optional "old"
	// pre-images while capturing exact pre-images for rollback.
	var inverseForward []rt.PlanOp
	mutSeqs := make(map[string]uint64)
	var writeSeq uint64
	checkedWitnessIDs := make(map[string]bool)
	referencedVerifiedTags := make(map[string]bool)
	seenPlanFlows := make(map[string]bool)
	flowConsumedSatisfied := make(map[string]map[string]bool)
	var curFlow string
	activeFlowWitness := make(map[string]bool)
	for i, op := range doc.Plan {
		if op.Flow == "" || op.Flow != curFlow {
			curFlow = op.Flow
			clear(activeFlowWitness)
		}
		seenPlanFlows[op.Flow] = true
		opVerifiedTags, stepUnsup, werr := verifyOpWitnessesAtStep(i, op, witnessByID, bySchema, mutSeqs, checkedWitnessIDs, curFlow != "", activeFlowWitness)
		if stepUnsup > 0 {
			res.WitnessesUnsupported += stepUnsup
		}
		if werr != nil {
			res.WitnessesChecked = wCheckedUnref + len(checkedWitnessIDs)
			return res, fmt.Errorf("witness verification failed: %w", werr)
		}
		for tag := range opVerifiedTags {
			referencedVerifiedTags[tag] = true
		}
		if pol != nil && !opts.Rollback {
			for _, reqTag := range pol.FlowRequiredTags[op.Flow] {
				if !opVerifiedTags[reqTag] {
					return res, fmt.Errorf("plan[%d]: policy requires verified witness for tag %q on flow %q", i, reqTag, op.Flow)
				}
			}
			for _, wid := range op.WitnessRefs {
				w := witnessByID[wid]
				if w.Consumed {
					if flowConsumedSatisfied[op.Flow] == nil {
						flowConsumedSatisfied[op.Flow] = make(map[string]bool)
					}
					flowConsumedSatisfied[op.Flow][w.Tag] = true
				}
			}
		}

		tf := bySchema[op.Schema]
		prevNode, existed := tf.GetPath(op.Key)
		var prevRaw string
		if existed {
			prevRaw = string(prevNode.Bytes())
		}
		if op.HasOld {
			if !existed {
				return res, fmt.Errorf("plan[%d]: specifies \"old\" (%s) for key %q, which does not exist", i, op.OldJSON, op.Key)
			}
			if rt.CanonicalJSONKey([]byte(op.OldJSON)) != rt.CanonicalJSONKey([]byte(prevRaw)) {
				return res, fmt.Errorf("plan[%d]: \"old\" value mismatch for key %q (plan=%s, actual=%s)", i, op.Key, op.OldJSON, prevRaw)
			}
		}
		switch op.Op {
		case "set":
			valNode, err := rt.ParseStrictJSON([]byte(op.NewJSON))
			if err != nil {
				return res, fmt.Errorf("plan[%d]: invalid strict JSON in \"new\": %w", i, err)
			}
			if tf.format == "json" {
				if err := tf.tree.SetPath(op.Key, valNode); err != nil {
					return res, fmt.Errorf("plan[%d]: set %s: %w", i, op.Key, err)
				}
			} else {
				if err := tf.doc.SetPath(op.Key, valNode.Bytes()); err != nil {
					return res, fmt.Errorf("plan[%d]: set %s: %w", i, op.Key, err)
				}
			}
			if existed {
				inverseForward = append(inverseForward, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "set",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					OldJSON: string(valNode.Bytes()),
					NewJSON: prevRaw,
					Origin:  "rollback:" + op.Origin,
				})
			} else {
				inverseForward = append(inverseForward, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "delete",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					OldJSON: string(valNode.Bytes()),
					Origin:  "rollback:" + op.Origin,
				})
			}
		case "delete":
			if tf.format == "json" {
				if _, err := tf.tree.DeletePath(op.Key); err != nil {
					return res, fmt.Errorf("plan[%d]: delete %s: %w", i, op.Key, err)
				}
			} else {
				if existed && !tf.doc.DeletePath(op.Key) {
					return res, fmt.Errorf("plan[%d]: delete %s failed", i, op.Key)
				}
			}
			if existed {
				inverseForward = append(inverseForward, rt.PlanOp{
					Flow:    op.Flow,
					Schema:  op.Schema,
					File:    op.File,
					Op:      "set",
					Key:     op.Key,
					Dynamic: op.Dynamic,
					Allow:   append([]string(nil), op.Allow...),
					NewJSON: prevRaw,
					Origin:  "rollback:" + op.Origin,
				})
			}
		}
		writeSeq++
		mutSeqs[op.Schema+"\x00"+op.Key] = writeSeq
		if len(activeFlowWitness) > 0 {
			opRefSet := make(map[string]bool, len(op.WitnessRefs))
			for _, wid := range op.WitnessRefs {
				opRefSet[wid] = true
			}
			for wid := range activeFlowWitness {
				if !opRefSet[wid] && witnessOverlapsOp(witnessByID[wid], op.Schema, op.Key) {
					delete(activeFlowWitness, wid)
				}
			}
		}
	}
	res.WitnessesChecked = wCheckedUnref + len(checkedWitnessIDs)

	if pol != nil && !opts.Rollback && len(doc.Plan) > 0 {
		for flowName := range seenPlanFlows {
			for _, consTag := range pol.FlowConsumedTags[flowName] {
				if !flowConsumedSatisfied[flowName][consTag] {
					return res, fmt.Errorf("policy requires verified consumed witness for tag %q on flow %q", consTag, flowName)
				}
			}
		}
		for _, reqTag := range pol.RequiredTags {
			if !referencedVerifiedTags[reqTag] {
				return res, fmt.Errorf("policy requires verified witness for global tag %q", reqTag)
			}
		}
	}

	// Validate ALL touched schemas completely before writing a single byte.
	encoded := make(map[string][]byte)
	var touchedNames []string
	for _, name := range schemaNames {
		tf := bySchema[name]
		if !tf.touched {
			continue
		}
		if err := validateSchema(tf, tf.rule); err != nil {
			return res, fmt.Errorf("schema validation failed on %s: %w", tf.spec.File, err)
		}
		if tf.format == "json" {
			encoded[name] = tf.tree.FormatPretty()
		} else {
			encoded[name] = tf.doc.Bytes()
		}
		touchedNames = append(touchedNames, name)
		res.Files = append(res.Files, filepath.Clean(tf.spec.File))
	}

	// Enforce 2-state business invariants across pre-apply and post-apply snapshots.
	if pol != nil && len(pol.Invariants) > 0 {
		newInvEnv := make(map[string][]byte, len(invNewRefs))
		if len(invNewRefs) > 0 {
			if err := captureInvariantEnv(invNewRefs, bySchema, newInvEnv); err != nil {
				return res, fmt.Errorf("capture post-apply invariant snapshot: %w", err)
			}
		}
		for _, inv := range pol.Invariants {
			pass, sup, ierr := rt.EvalTwoStateInvariant(inv.Expr, preInvEnv, newInvEnv)
			if ierr != nil {
				return res, fmt.Errorf("invariant %q (%s) evaluation error: %w", inv.Name, inv.Expr, ierr)
			}
			if !sup {
				return res, fmt.Errorf("invariant %q (%s) uses unsupported syntax", inv.Name, inv.Expr)
			}
			if !pass {
				return res, fmt.Errorf("invariant %q (%s) violated", inv.Name, inv.Expr)
			}
			res.InvariantsChecked++
		}
	}

	res.Applied = len(doc.Plan)
	if checkOnly {
		if mermaidTarget != nil {
			if err := writeAtomicInRoot(mermaidTarget.root, mermaidTarget.canonDir, mermaidTarget.baseName, mermaidTarget.display, renderWitnessMermaid(doc), 0600); err != nil {
				res.OK = false
				return res, fmt.Errorf("write witness mermaid graph %s: %w", opts.WitnessMermaidOut, err)
			}
			res.WitnessMermaidFile = opts.WitnessMermaidOut
		}
		res.OK = true
		return res, nil
	}

	// Re-verify target SHA-256 digests after replay before writing in case an external
	// writer bypassed advisory file locks while the replay child executed.
	if opts.ReplayBin != "" {
		for _, name := range schemaNames {
			tf := bySchema[name]
			curRaw, _, err := readFileNoSymlink(tf.parentRoot, tf.baseName, tf.fullPath)
			if err != nil {
				res.OK = false
				res.Applied = 0
				return res, err
			}
			sum := sha256.Sum256(curRaw)
			actual := hex.EncodeToString(sum[:])
			if actual != tf.spec.SHA256 {
				res.OK = false
				res.Applied = 0
				return res, fmt.Errorf("conflict on %s after replay: expected sha256 %s, got %s", tf.spec.File, tf.spec.SHA256, actual)
			}
		}
	}

	// Per-file atomic replace with best-effort rollback of already committed files on failure.
	var committed []*targetFile
	for _, name := range touchedNames {
		tf := bySchema[name]
		if err := writeAtomicInRoot(tf.parentRoot, filepath.Dir(tf.canonPath), tf.baseName, tf.fullPath, encoded[name], tf.perm); err != nil {
			res.OK = false
			res.Applied = 0
			var rbErrs []string
			for i := len(committed) - 1; i >= 0; i-- {
				prev := committed[i]
				if rerr := writeAtomicInRoot(prev.parentRoot, filepath.Dir(prev.canonPath), prev.baseName, prev.fullPath, prev.origRaw, prev.perm); rerr != nil {
					rbErrs = append(rbErrs, fmt.Sprintf("%s: %v", prev.spec.File, rerr))
				}
			}
			if len(rbErrs) > 0 {
				return res, fmt.Errorf("atomic write %s: %w (rollback failures: %s)", tf.spec.File, err, strings.Join(rbErrs, "; "))
			}
			return res, fmt.Errorf("atomic write %s: %w (rolled back %d file(s))", tf.spec.File, err, len(committed))
		}
		committed = append(committed, tf)
	}
	if rollbackTarget != nil {
		postFiles := make([]rt.PlanFileSpec, 0, len(schemaNames))
		preFiles := make([]rt.PlanFileSpec, 0, len(schemaNames))
		postSchemas := make(map[string]rt.SchemaRule, len(schemaNames))
		for _, name := range schemaNames {
			tf := bySchema[name]
			sha := tf.spec.SHA256
			if rawBytes, ok := encoded[name]; ok {
				sum := sha256.Sum256(rawBytes)
				sha = hex.EncodeToString(sum[:])
			}
			postFiles = append(postFiles, rt.PlanFileSpec{
				Schema: tf.spec.Schema,
				File:   tf.spec.File,
				SHA256: sha,
			})
			preFiles = append(preFiles, rt.PlanFileSpec{
				Schema: tf.spec.Schema,
				File:   tf.spec.File,
				SHA256: tf.spec.SHA256,
			})
			postSchemas[name] = toRuntimeSchemaRule(tf.rule)
		}
		revOps := make([]rt.PlanOp, len(inverseForward))
		for i := range inverseForward {
			revOps[i] = inverseForward[len(inverseForward)-1-i]
		}
		if err := writeRollbackPlanWithBaseInRoot(rollbackTarget, doc.ManifestSHA256, postFiles, preFiles, postSchemas, revOps); err != nil {
			res.OK = false
			return res, fmt.Errorf("applied target files, but failed writing rollback plan %s: %w", opts.RollbackOut, err)
		}
		res.RollbackFile = opts.RollbackOut
	}
	if mermaidTarget != nil {
		if err := writeAtomicInRoot(mermaidTarget.root, mermaidTarget.canonDir, mermaidTarget.baseName, mermaidTarget.display, renderWitnessMermaid(doc), 0600); err != nil {
			res.OK = false
			return res, fmt.Errorf("applied target files, but failed writing witness mermaid graph %s: %w", opts.WitnessMermaidOut, err)
		}
		res.WitnessMermaidFile = opts.WitnessMermaidOut
	}
	res.OK = true
	return res, nil
}

type pathGetter interface {
	GetPath(dotPath string) (*rt.JsonNode, bool)
}

type targetFile struct {
	spec       planFile
	rule       schemaRule
	format     string
	fullPath   string
	canonPath  string
	parentRoot *os.Root
	baseName   string
	info       os.FileInfo
	origRaw    []byte
	perm       os.FileMode
	tree       *rt.JsonNode
	doc        rt.VerbatimDoc
	touched    bool
}

func (tf *targetFile) GetPath(dotPath string) (*rt.JsonNode, bool) {
	if tf.format == "json" {
		if tf.tree == nil {
			return nil, false
		}
		return tf.tree.GetPath(dotPath)
	}
	if tf.doc == nil {
		return nil, false
	}
	return tf.doc.GetPath(dotPath)
}

type preparedOutput struct {
	root      *os.Root
	canonDir  string
	baseName  string
	canonPath string
	info      os.FileInfo
	display   string
}

type pathCollisionEntry struct {
	label      string
	schemaName string
	isSchema   bool
	canonPath  string
	info       os.FileInfo
}

func canonMapKeyForOS(p, goos string) string {
	if goos == "windows" {
		return strings.ToLower(p)
	}
	return p
}

func checkOutputAndInputCollisionsForOS(entries []pathCollisionEntry, goos string) error {
	for i := 0; i < len(entries); i++ {
		ki := canonMapKeyForOS(filepath.Clean(entries[i].canonPath), goos)
		for j := i + 1; j < len(entries); j++ {
			kj := canonMapKeyForOS(filepath.Clean(entries[j].canonPath), goos)
			if ki == kj || (entries[i].info != nil && entries[j].info != nil && os.SameFile(entries[i].info, entries[j].info)) {
				if entries[i].isSchema && entries[j].isSchema {
					return fmt.Errorf("path collision: schemas %s and %s alias the same physical file %s", entries[i].schemaName, entries[j].schemaName, entries[j].canonPath)
				}
				return fmt.Errorf("path collision between %s (%s) and %s (%s)", entries[i].label, entries[i].canonPath, entries[j].label, entries[j].canonPath)
			}
		}
	}
	return nil
}

func sanitizeLockDirToken(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '-' || c == '_' {
			b.WriteByte(c)
		} else {
			b.WriteByte('_')
		}
	}
	tok := strings.Trim(b.String(), "_")
	if tok == "" {
		return "user"
	}
	return tok
}

func fallbackLockDirName(euid int, goos, username string) string {
	if euid >= 0 {
		return "probatio-ire-locks-" + strconv.Itoa(euid)
	}
	if goos == "windows" {
		return "probatio-ire-locks-" + sanitizeLockDirToken(username)
	}
	return "probatio-ire-locks-user"
}

func prepareUserFallbackLockDir(tempDir string) (string, error) {
	dir := filepath.Clean(filepath.Join(tempDir, fallbackLockDirName(os.Geteuid(), runtime.GOOS, os.Getenv("USERNAME"))))
	if fi, err := os.Lstat(dir); err == nil {
		if fi.Mode()&os.ModeSymlink != 0 {
			return "", fmt.Errorf("fallback lock dir %s must not be a symlink", dir)
		}
		if !fi.IsDir() {
			return "", fmt.Errorf("fallback lock dir %s is not a directory", dir)
		}
		return dir, nil
	} else if !errors.Is(err, os.ErrNotExist) {
		return "", fmt.Errorf("stat fallback lock dir %s: %w", dir, err)
	}
	if err := os.MkdirAll(dir, 0700); err != nil {
		return "", fmt.Errorf("create fallback lock dir %s: %w", dir, err)
	}
	fi, err := os.Lstat(dir)
	if err != nil {
		return "", fmt.Errorf("stat fallback lock dir %s: %w", dir, err)
	}
	if fi.Mode()&os.ModeSymlink != 0 {
		return "", fmt.Errorf("fallback lock dir %s must not be a symlink", dir)
	}
	if !fi.IsDir() {
		return "", fmt.Errorf("fallback lock dir %s is not a directory", dir)
	}
	return dir, nil
}

func prepareOutputTarget(outPath string) (*preparedOutput, error) {
	abs, err := filepath.Abs(outPath)
	if err != nil {
		return nil, err
	}
	clean := filepath.Clean(abs)
	parent := filepath.Dir(clean)
	base := filepath.Base(clean)
	if parent == clean || base == "" || base == "." || base == ".." || base == string(filepath.Separator) {
		return nil, fmt.Errorf("path %q has invalid file name", outPath)
	}
	canonParent, err := filepath.EvalSymlinks(parent)
	if err != nil {
		return nil, fmt.Errorf("resolve output directory %s: %w", parent, err)
	}
	root, err := os.OpenRoot(canonParent)
	if err != nil {
		return nil, fmt.Errorf("open output directory %s: %w", canonParent, err)
	}
	info, err := rejectLeafSymlink(root, base, clean, false)
	if err != nil {
		_ = root.Close()
		return nil, err
	}
	canonDir := filepath.Clean(canonParent)
	return &preparedOutput{
		root:      root,
		canonDir:  canonDir,
		baseName:  base,
		canonPath: filepath.Join(canonDir, base),
		info:      info,
		display:   clean,
	}, nil
}

func validateSchema(root pathGetter, rule schemaRule) error {
	var errs []string
	for _, f := range rule.Fields {
		node, exists := root.GetPath(f.Path)
		if !exists {
			if !f.Optional {
				errs = append(errs, f.Path+": missing required field")
			}
			continue
		}
		if node.Kind == rt.JSONNull {
			if !f.Optional {
				errs = append(errs, f.Path+": null is not allowed for non-optional field")
			}
			continue
		}
		if msg := validateFieldNode(node, f); msg != "" {
			errs = append(errs, msg)
		}
	}
	if len(errs) > 0 {
		return fmt.Errorf("%s", strings.Join(errs, "; "))
	}
	return nil
}

func validateFieldNode(node *rt.JsonNode, f fieldRule) string {
	switch f.Base {
	case "string":
		if node.Kind != rt.JSONString {
			return f.Path + ": expected string"
		}
		v := node.Str
		if f.IsUnion {
			found := false
			for _, lit := range f.StringLiterals {
				if v == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %q is not an allowed union member", f.Path, v)
			}
		}
		for _, c := range f.Constraints {
			if msg := checkStringConstraint(f.Path, v, c); msg != "" {
				return msg
			}
		}
	case "int":
		if node.Kind != rt.JSONNumber {
			return f.Path + ": expected integer"
		}
		iv, err := strconv.ParseInt(string(node.Raw), 10, 64)
		if err != nil {
			return f.Path + ": invalid int64 " + string(node.Raw)
		}
		if f.IsUnion {
			found := false
			for _, lit := range f.IntLiterals {
				if iv == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %d is not an allowed union member", f.Path, iv)
			}
		}
		for _, c := range f.Constraints {
			if c.Kind == "range" {
				if c.MinInt == nil || c.MaxInt == nil {
					return f.Path + ": incomplete int range rule"
				}
				if iv < *c.MinInt || iv > *c.MaxInt {
					return fmt.Sprintf("%s: value %d outside %d..%d", f.Path, iv, *c.MinInt, *c.MaxInt)
				}
			} else {
				return fmt.Sprintf("%s: unsupported int constraint %q", f.Path, c.Kind)
			}
		}
	case "float64":
		if node.Kind != rt.JSONNumber {
			return f.Path + ": expected number"
		}
		fv, err := strconv.ParseFloat(string(node.Raw), 64)
		if err != nil || math.IsNaN(fv) || math.IsInf(fv, 0) {
			return f.Path + ": invalid float64 " + string(node.Raw)
		}
		if f.IsUnion {
			found := false
			for _, lit := range f.FloatLiterals {
				if fv == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %g is not an allowed union member", f.Path, fv)
			}
		}
		for _, c := range f.Constraints {
			if c.Kind == "range" {
				if c.MinFlt == nil || c.MaxFlt == nil {
					return f.Path + ": incomplete float range rule"
				}
				if math.IsNaN(fv) || fv < *c.MinFlt || fv > *c.MaxFlt {
					return fmt.Sprintf("%s: value %g outside %g..%g", f.Path, fv, *c.MinFlt, *c.MaxFlt)
				}
			} else {
				return fmt.Sprintf("%s: unsupported float64 constraint %q", f.Path, c.Kind)
			}
		}
	case "bool":
		if node.Kind != rt.JSONBool {
			return f.Path + ": expected bool"
		}
		if f.IsUnion {
			found := false
			for _, lit := range f.BoolLiterals {
				if node.Bool == lit {
					found = true
					break
				}
			}
			if !found {
				return fmt.Sprintf("%s: %v is not an allowed union member", f.Path, node.Bool)
			}
		}
	default:
		return fmt.Sprintf("%s: unsupported base type %q", f.Path, f.Base)
	}
	return ""
}

func checkStringConstraint(path, v string, c constraintRule) string {
	switch c.Kind {
	case "nonempty":
		if v == "" {
			return path + ": must not be empty"
		}
	case "len":
		if c.MinInt == nil || c.MaxInt == nil {
			return path + ": incomplete len rule"
		}
		n := rt.RuneLen(v)
		if n < *c.MinInt || n > *c.MaxInt {
			return fmt.Sprintf("%s: length %d outside %d..%d", path, n, *c.MinInt, *c.MaxInt)
		}
	case "min_len":
		if c.MinInt == nil {
			return path + ": incomplete min_len rule"
		}
		n := rt.RuneLen(v)
		if n < *c.MinInt {
			return fmt.Sprintf("%s: length %d below min_len %d", path, n, *c.MinInt)
		}
	case "max_len":
		if c.MaxInt == nil {
			return path + ": incomplete max_len rule"
		}
		n := rt.RuneLen(v)
		if n > *c.MaxInt {
			return fmt.Sprintf("%s: length %d above max_len %d", path, n, *c.MaxInt)
		}
	case "pattern":
		re, err := regexp.Compile(c.Arg)
		if err != nil {
			return fmt.Sprintf("%s: invalid regex pattern %q: %v", path, c.Arg, err)
		}
		if !re.MatchString(v) {
			return fmt.Sprintf("%s: value %q does not match pattern %q", path, v, c.Arg)
		}
	case "contains":
		if !strings.Contains(v, c.Arg) {
			return fmt.Sprintf("%s: value %q missing substring %q", path, v, c.Arg)
		}
	case "prefix":
		if !strings.HasPrefix(v, c.Arg) {
			return fmt.Sprintf("%s: value %q missing prefix %q", path, v, c.Arg)
		}
	case "suffix":
		if !strings.HasSuffix(v, c.Arg) {
			return fmt.Sprintf("%s: value %q missing suffix %q", path, v, c.Arg)
		}
	default:
		return fmt.Sprintf("%s: unsupported string constraint %q", path, c.Kind)
	}
	return ""
}

func loadPolicy(path string) (*policyDoc, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read policy %s: %w", path, err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return nil, fmt.Errorf("parse strict policy JSON %s: %w", path, err)
	}
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("policy %s: root must be an object", path)
	}
	pol := &policyDoc{
		AllowedFiles:     map[string]bool{},
		AllowedWrites:    map[string][]string{},
		FlowWrites:       map[string][]string{},
		FlowRequiredTags: map[string][]string{},
		FlowConsumedTags: map[string][]string{},
		Schemas:          map[string]schemaRule{},
	}
	hasPolicyVersion := false
	hasFiles := false
	for _, f := range root.Fields {
		switch f.Key {
		case "policy_version":
			v, err := expectInt(f.Node, "policy.policy_version")
			if err != nil || v != 2 {
				return nil, fmt.Errorf("policy.policy_version must be 2")
			}
			pol.PolicyVersion = int(v)
			hasPolicyVersion = true
		case "allowed_files":
			ss, err := decodeStrings(f.Node, "policy.allowed_files")
			if err != nil {
				return nil, err
			}
			for _, s := range ss {
				pol.AllowedFiles[normRelPath(s)] = true
			}
			hasFiles = true
		case "manifest_sha256":
			s, err := expectString(f.Node, "policy.manifest_sha256")
			if err != nil {
				return nil, err
			}
			if s != "" && !isSHA256Hex(s) {
				return nil, fmt.Errorf("policy.manifest_sha256 must be 64 lowercase hex chars")
			}
			pol.ManifestSHA256 = s
		case "binary_sha256":
			s, err := expectString(f.Node, "policy.binary_sha256")
			if err != nil {
				return nil, err
			}
			if s != "" && !isSHA256Hex(s) {
				return nil, fmt.Errorf("policy.binary_sha256 must be 64 lowercase hex chars")
			}
			pol.BinarySHA256 = s
		case "deterministic":
			b, err := expectBool(f.Node, "policy.deterministic")
			if err != nil {
				return nil, err
			}
			pol.Deterministic = b
			pol.HasDeterministic = true
		case "allowed_extern_packages":
			pkgs, err := decodeStrings(f.Node, "policy.allowed_extern_packages")
			if err != nil {
				return nil, err
			}
			pol.AllowedExternPackages = pkgs
		case "flow_writes":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.flow_writes must be an object")
			}
			pol.HasFlowWrites = true
			for _, wf := range f.Node.Fields {
				keys, err := decodeStrings(wf.Node, "policy.flow_writes."+wf.Key)
				if err != nil {
					return nil, err
				}
				for _, entry := range keys {
					if entry == "" {
						return nil, fmt.Errorf("policy.flow_writes.%s contains empty entry", wf.Key)
					}
					if idx := strings.IndexByte(entry, '.'); idx >= 0 {
						if idx == 0 {
							return nil, fmt.Errorf("policy.flow_writes.%s entry %q missing schema name", wf.Key, entry)
						}
						if _, derr := rt.ValidateDotPath(entry[idx+1:]); derr != nil {
							return nil, fmt.Errorf("policy.flow_writes.%s entry %q invalid: %w", wf.Key, entry, derr)
						}
					}
				}
				pol.FlowWrites[wf.Key] = keys
			}
		case "schemas":
			srs, err := decodeSchemaRules(f.Node)
			if err != nil {
				return nil, fmt.Errorf("policy.%w", err)
			}
			pol.HasSchemas = true
			pol.Schemas = srs
		case "allowed_writes":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.allowed_writes must be an object")
			}
			pol.HasWrites = true
			for _, wf := range f.Node.Fields {
				keys, err := decodeStrings(wf.Node, "policy.allowed_writes."+wf.Key)
				if err != nil {
					return nil, err
				}
				pol.AllowedWrites[wf.Key] = keys
			}
		case "required_tags":
			tags, err := decodeStrings(f.Node, "policy.required_tags")
			if err != nil {
				return nil, err
			}
			for _, tg := range tags {
				if strings.TrimSpace(tg) == "" {
					return nil, fmt.Errorf("policy.required_tags contains empty tag name")
				}
			}
			pol.RequiredTags = tags
		case "flow_required_tags":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.flow_required_tags must be an object")
			}
			for _, wf := range f.Node.Fields {
				tags, err := decodeStrings(wf.Node, "policy.flow_required_tags."+wf.Key)
				if err != nil {
					return nil, err
				}
				for _, tg := range tags {
					if strings.TrimSpace(tg) == "" {
						return nil, fmt.Errorf("policy.flow_required_tags.%s contains empty tag name", wf.Key)
					}
				}
				pol.FlowRequiredTags[wf.Key] = tags
			}
		case "flow_consumed_tags":
			if f.Node.Kind != rt.JSONObject {
				return nil, fmt.Errorf("policy.flow_consumed_tags must be an object")
			}
			for _, wf := range f.Node.Fields {
				tags, err := decodeStrings(wf.Node, "policy.flow_consumed_tags."+wf.Key)
				if err != nil {
					return nil, err
				}
				for _, tg := range tags {
					if strings.TrimSpace(tg) == "" {
						return nil, fmt.Errorf("policy.flow_consumed_tags.%s contains empty tag name", wf.Key)
					}
				}
				pol.FlowConsumedTags[wf.Key] = tags
			}
		case "invariants":
			invs, err := decodePolicyInvariants(f.Node)
			if err != nil {
				return nil, err
			}
			pol.Invariants = invs
		default:
			return nil, fmt.Errorf("policy: unknown field %q", f.Key)
		}
	}
	if !hasPolicyVersion {
		return nil, fmt.Errorf("policy %s: missing required field \"policy_version\" (expected 2)", path)
	}
	if !hasFiles {
		return nil, fmt.Errorf("policy %s: missing required field \"allowed_files\"", path)
	}
	return pol, nil
}

func checkPolicyMonotonicLock(base, cur *policyDoc) []string {
	var out []string
	if base.Deterministic && !cur.Deterministic {
		out = append(out, "deterministic relaxed from true to false")
	}
	for f := range cur.AllowedFiles {
		if !base.AllowedFiles[f] {
			out = append(out, fmt.Sprintf("allowed_files expanded with %q", f))
		}
	}
	basePkgs := make(map[string]bool, len(base.AllowedExternPackages))
	for _, p := range base.AllowedExternPackages {
		basePkgs[p] = true
	}
	for _, p := range cur.AllowedExternPackages {
		if !basePkgs[p] {
			out = append(out, fmt.Sprintf("allowed_extern_packages expanded with %q", p))
		}
	}
	capCovered := func(baseCaps []string, target string) bool {
		for _, bc := range baseCaps {
			if bc == "" || bc == target || strings.HasPrefix(target, bc+".") {
				return true
			}
		}
		return false
	}
	for sc, keys := range cur.AllowedWrites {
		baseKeys, had := base.AllowedWrites[sc]
		if !had && len(keys) > 0 {
			out = append(out, fmt.Sprintf("allowed_writes expanded with new schema %q", sc))
			continue
		}
		for _, k := range keys {
			if !capCovered(baseKeys, k) {
				out = append(out, fmt.Sprintf("allowed_writes expanded on %s with %q", sc, k))
			}
		}
	}
	for fn, writes := range cur.FlowWrites {
		baseWrites, had := base.FlowWrites[fn]
		if !had && len(writes) > 0 {
			out = append(out, fmt.Sprintf("flow_writes expanded with new writing flow %q", fn))
			continue
		}
		for _, w := range writes {
			if !capCovered(baseWrites, w) {
				out = append(out, fmt.Sprintf("flow_writes expanded on %s with %q", fn, w))
			}
		}
	}
	curReq := make(map[string]bool, len(cur.RequiredTags))
	for _, t := range cur.RequiredTags {
		curReq[t] = true
	}
	for _, t := range base.RequiredTags {
		if !curReq[t] {
			out = append(out, fmt.Sprintf("required_tags removed %q", t))
		}
	}
	for fn, bTags := range base.FlowRequiredTags {
		cSet := make(map[string]bool, len(cur.FlowRequiredTags[fn]))
		for _, t := range cur.FlowRequiredTags[fn] {
			cSet[t] = true
		}
		for _, t := range bTags {
			if !cSet[t] {
				out = append(out, fmt.Sprintf("flow_required_tags removed %q from %s", t, fn))
			}
		}
	}
	for fn, bTags := range base.FlowConsumedTags {
		cSet := make(map[string]bool, len(cur.FlowConsumedTags[fn]))
		for _, t := range cur.FlowConsumedTags[fn] {
			cSet[t] = true
		}
		for _, t := range bTags {
			if !cSet[t] {
				out = append(out, fmt.Sprintf("flow_consumed_tags removed %q from %s", t, fn))
			}
		}
	}
	curInvs := make(map[string]rt.InvariantRule, len(cur.Invariants))
	for _, inv := range cur.Invariants {
		curInvs[inv.Name] = inv
	}
	for _, bi := range base.Invariants {
		ci, ok := curInvs[bi.Name]
		if !ok {
			out = append(out, fmt.Sprintf("invariants removed %q", bi.Name))
			continue
		}
		if ci.Expr != bi.Expr || !sortedStringsEqual(ci.Schemas, bi.Schemas) {
			out = append(out, fmt.Sprintf("invariants changed %q", bi.Name))
		}
	}
	for scName, bs := range base.Schemas {
		cs, ok := cur.Schemas[scName]
		if !ok {
			out = append(out, fmt.Sprintf("schemas removed %q", scName))
			continue
		}
		if cs.File != bs.File {
			out = append(out, fmt.Sprintf("schemas.%s file changed from %q to %q", scName, bs.File, cs.File))
		}
		curFields := make(map[string]fieldRule, len(cs.Fields))
		for _, f := range cs.Fields {
			curFields[f.Path] = f
		}
		for _, bf := range bs.Fields {
			cf, exists := curFields[bf.Path]
			if !exists {
				out = append(out, fmt.Sprintf("schemas.%s.%s removed", scName, bf.Path))
				continue
			}
			if !bf.Optional && cf.Optional {
				out = append(out, fmt.Sprintf("schemas.%s.%s relaxed from required to optional", scName, bf.Path))
			}
			if bf.Base != cf.Base || bf.IsUnion != cf.IsUnion {
				out = append(out, fmt.Sprintf("schemas.%s.%s type changed from %s to %s", scName, bf.Path, bf.Base, cf.Base))
				continue
			}
			if bf.IsUnion {
				baseSet := make(map[string]bool)
				for _, v := range bf.StringLiterals {
					baseSet["s:"+v] = true
				}
				for _, v := range bf.IntLiterals {
					baseSet[fmt.Sprintf("i:%d", v)] = true
				}
				for _, v := range bf.FloatLiterals {
					baseSet[fmt.Sprintf("f:%g", v)] = true
				}
				for _, v := range bf.BoolLiterals {
					baseSet[fmt.Sprintf("b:%t", v)] = true
				}
				for _, v := range cf.StringLiterals {
					if !baseSet["s:"+v] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %q", scName, bf.Path, v))
					}
				}
				for _, v := range cf.IntLiterals {
					if !baseSet[fmt.Sprintf("i:%d", v)] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %d", scName, bf.Path, v))
					}
				}
				for _, v := range cf.FloatLiterals {
					if !baseSet[fmt.Sprintf("f:%g", v)] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %g", scName, bf.Path, v))
					}
				}
				for _, v := range cf.BoolLiterals {
					if !baseSet[fmt.Sprintf("b:%t", v)] {
						out = append(out, fmt.Sprintf("schemas.%s.%s union widened with %t", scName, bf.Path, v))
					}
				}
				continue
			}
			out = append(out, diffPolicyConstraints(scName+"."+bf.Path, bf.Constraints, cf.Constraints)...)
		}
	}
	sort.Strings(out)
	return out
}

func diffPolicyConstraints(label string, baseC, curC []constraintRule) []string {
	var out []string
	baseByKind := map[string][]constraintRule{}
	curByKind := map[string][]constraintRule{}
	baseSet := map[string]bool{}
	curSet := map[string]bool{}
	for _, c := range baseC {
		baseByKind[c.Kind] = append(baseByKind[c.Kind], c)
		baseSet[canonConstraint(c)] = true
	}
	for _, c := range curC {
		curByKind[c.Kind] = append(curByKind[c.Kind], c)
		curSet[canonConstraint(c)] = true
	}
	handled := map[string]bool{}
	boundBig := func(pInt *int64, pFlt *float64, isFlt bool) (*big.Float, bool) {
		if isFlt || pFlt != nil {
			if pFlt != nil {
				if math.IsNaN(*pFlt) || math.IsInf(*pFlt, 0) {
					return nil, false
				}
				return new(big.Float).SetPrec(128).SetFloat64(*pFlt), true
			}
			return nil, false
		}
		if pInt != nil {
			return new(big.Float).SetPrec(128).SetInt64(*pInt), true
		}
		return nil, false
	}
	for _, kind := range []string{"range", "len", "min_len", "max_len"} {
		bs := baseByKind[kind]
		cs := curByKind[kind]
		if len(bs) == 1 && len(cs) == 1 && canonConstraint(bs[0]) != canonConstraint(cs[0]) {
			handled[kind] = true
			b, c := bs[0], cs[0]
			widened := false
			switch kind {
			case "range", "len":
				bLo, okBLo := boundBig(b.MinInt, b.MinFlt, b.IsFloat)
				bHi, okBHi := boundBig(b.MaxInt, b.MaxFlt, b.IsFloat)
				cLo, okCLo := boundBig(c.MinInt, c.MinFlt, c.IsFloat)
				cHi, okCHi := boundBig(c.MaxInt, c.MaxFlt, c.IsFloat)
				if !okBLo || !okBHi || !okCLo || !okCHi {
					widened = true
				} else {
					widened = cLo.Cmp(bLo) < 0 || cHi.Cmp(bHi) > 0
				}
			case "min_len":
				bLo, okBLo := boundBig(b.MinInt, b.MinFlt, b.IsFloat)
				cLo, okCLo := boundBig(c.MinInt, c.MinFlt, c.IsFloat)
				widened = !okBLo || !okCLo || cLo.Cmp(bLo) < 0
			case "max_len":
				bHi, okBHi := boundBig(b.MaxInt, b.MaxFlt, b.IsFloat)
				cHi, okCHi := boundBig(c.MaxInt, c.MaxFlt, c.IsFloat)
				widened = !okBHi || !okCHi || cHi.Cmp(bHi) > 0
			}
			if widened {
				out = append(out, fmt.Sprintf("schemas.%s constraint %s widened", label, kind))
			}
		}
	}
	for _, c := range baseC {
		if handled[c.Kind] {
			continue
		}
		cc := canonConstraint(c)
		if !curSet[cc] {
			out = append(out, fmt.Sprintf("schemas.%s constraint removed (%s)", label, c.Kind))
		}
	}
	return out
}

func decodePolicyInvariants(n *rt.JsonNode) ([]rt.InvariantRule, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("policy.invariants must be an array")
	}
	seen := make(map[string]bool, len(n.Elems))
	out := make([]rt.InvariantRule, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("policy.invariants[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var inv rt.InvariantRule
		var hasName, hasExpr bool
		for _, f := range el.Fields {
			k := ctx + "." + f.Key
			var err error
			switch f.Key {
			case "name":
				inv.Name, err = expectString(f.Node, k)
				hasName = true
			case "expr":
				inv.Expr, err = expectString(f.Node, k)
				hasExpr = true
			case "schemas":
				inv.Schemas, err = decodeStrings(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasName || !hasExpr || strings.TrimSpace(inv.Name) == "" || strings.TrimSpace(inv.Expr) == "" {
			return nil, fmt.Errorf("%s requires non-empty name and expr", ctx)
		}
		if seen[inv.Name] {
			return nil, fmt.Errorf("%s duplicate invariant name %q", ctx, inv.Name)
		}
		if _, _, err := rt.ExtractTwoStateRefs(inv.Expr); err != nil {
			return nil, fmt.Errorf("%s (%s): invalid invariant expression: %w", ctx, inv.Name, err)
		}
		seen[inv.Name] = true
		out = append(out, inv)
	}
	return out, nil
}

func decodePlan(root *rt.JsonNode) (*planDocument, error) {
	if root.Kind != rt.JSONObject {
		return nil, fmt.Errorf("root must be an object")
	}
	doc := &planDocument{Schemas: map[string]schemaRule{}}
	var hasDry, hasCount, hasFiles, hasSchemas, hasPlan bool
	for _, f := range root.Fields {
		var err error
		switch f.Key {
		case "dry_run":
			doc.DryRun, err = expectBool(f.Node, "dry_run")
			hasDry = true
		case "count":
			v, e := expectInt(f.Node, "count")
			err = e
			doc.Count = int(v)
			hasCount = true
		case "manifest_sha256":
			s, e := expectString(f.Node, "manifest_sha256")
			if e == nil && !isSHA256Hex(s) {
				e = fmt.Errorf("manifest_sha256 must be 64 lowercase hex chars")
			}
			err = e
			doc.ManifestSHA256 = s
		case "args":
			doc.Args, err = decodeStrings(f.Node, "args")
			doc.HasArgs = true
		case "files":
			doc.Files, err = decodePlanFilesWithContext(f.Node, "files")
			hasFiles = true
		case "base_files":
			doc.BaseFiles, err = decodePlanFilesWithContext(f.Node, "base_files")
			doc.HasBaseFiles = true
		case "schemas":
			doc.Schemas, err = decodeSchemaRules(f.Node)
			hasSchemas = true
		case "reads":
			doc.Reads, err = decodePlanReads(f.Node)
			doc.HasReads = true
		case "plan":
			doc.Plan, err = decodePlanOps(f.Node)
			hasPlan = true
		case "witnesses":
			doc.Witnesses, err = decodePlanWitnesses(f.Node)
		default:
			return nil, fmt.Errorf("unknown top-level plan field %q", f.Key)
		}
		if err != nil {
			return nil, err
		}
	}
	if !hasDry || !doc.DryRun {
		return nil, fmt.Errorf("plan field \"dry_run\" must be true")
	}
	if !hasCount || !hasFiles || !hasSchemas || !hasPlan {
		return nil, fmt.Errorf("plan missing required field (need dry_run, count, files, schemas, plan)")
	}
	if doc.Count != len(doc.Plan) {
		return nil, fmt.Errorf("plan count mismatch: count=%d len(plan)=%d", doc.Count, len(doc.Plan))
	}
	return doc, nil
}

func decodePlanFiles(n *rt.JsonNode) ([]planFile, error) {
	return decodePlanFilesWithContext(n, "files")
}

func decodePlanFilesWithContext(n *rt.JsonNode, fieldName string) ([]planFile, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", fieldName)
	}
	out := make([]planFile, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("%s[%d]", fieldName, i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var pf planFile
		var hs, hf, hsha bool
		for _, f := range el.Fields {
			var err error
			switch f.Key {
			case "schema":
				pf.Schema, err = expectString(f.Node, ctx+".schema")
				hs = true
			case "file":
				pf.File, err = expectString(f.Node, ctx+".file")
				hf = true
			case "sha256":
				pf.SHA256, err = expectString(f.Node, ctx+".sha256")
				hsha = true
			default:
				return nil, fmt.Errorf("unknown field %s.%s", ctx, f.Key)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hs || !hf || !hsha || pf.Schema == "" || pf.File == "" {
			return nil, fmt.Errorf("%s requires non-empty schema, file, and sha256", ctx)
		}
		out = append(out, pf)
	}
	return out, nil
}

func decodePlanReads(n *rt.JsonNode) ([]rt.PlanRead, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("reads must be an array")
	}
	seen := make(map[string]bool, len(n.Elems))
	out := make([]rt.PlanRead, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("reads[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var pr rt.PlanRead
		var hs, hf, hk, hv bool
		for _, f := range el.Fields {
			var err error
			k := ctx + "." + f.Key
			switch f.Key {
			case "schema":
				pr.Schema, err = expectString(f.Node, k)
				hs = true
			case "file":
				pr.File, err = expectString(f.Node, k)
				hf = true
			case "key":
				pr.Key, err = expectString(f.Node, k)
				hk = true
			case "value":
				pr.Value, err = expectString(f.Node, k)
				hv = true
			case "missing":
				pr.Missing, err = expectBool(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hs || !hf || !hk || pr.Schema == "" || pr.File == "" || pr.Key == "" {
			return nil, fmt.Errorf("%s requires non-empty schema, file, and key", ctx)
		}
		if err := validateCanonicalPlanPath(pr.File); err != nil {
			return nil, fmt.Errorf("%s: %w", ctx, err)
		}
		if _, err := rt.ValidateDotPath(pr.Key); err != nil {
			return nil, fmt.Errorf("%s: invalid key %q: %w", ctx, pr.Key, err)
		}
		if pr.Missing {
			if hv && pr.Value != "" {
				return nil, fmt.Errorf("%s: missing read must not specify value", ctx)
			}
		} else {
			if !hv || pr.Value == "" {
				return nil, fmt.Errorf("%s: non-missing read requires non-empty JSON value", ctx)
			}
			if _, err := rt.ParseStrictJSON([]byte(pr.Value)); err != nil {
				return nil, fmt.Errorf("%s: invalid strict JSON value %q: %w", ctx, pr.Value, err)
			}
		}
		sig := pr.Schema + "\x00" + pr.Key
		if seen[sig] {
			return nil, fmt.Errorf("%s: duplicate read entry for %s.%s", ctx, pr.Schema, pr.Key)
		}
		seen[sig] = true
		out = append(out, pr)
	}
	return out, nil
}

func decodeSchemaRules(n *rt.JsonNode) (map[string]schemaRule, error) {
	if n.Kind != rt.JSONObject {
		return nil, fmt.Errorf("schemas must be an object")
	}
	out := make(map[string]schemaRule, len(n.Fields))
	for _, sf := range n.Fields {
		ctx := "schemas." + sf.Key
		if sf.Node.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var sr schemaRule
		var hasFile, hasFields bool
		for _, f := range sf.Node.Fields {
			var err error
			switch f.Key {
			case "file":
				sr.File, err = expectString(f.Node, ctx+".file")
				hasFile = true
			case "fields":
				sr.Fields, err = decodeFieldRules(f.Node, ctx+".fields")
				hasFields = true
			default:
				return nil, fmt.Errorf("unknown field %s.%s", ctx, f.Key)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasFile || !hasFields {
			return nil, fmt.Errorf("%s requires file and fields", ctx)
		}
		out[sf.Key] = sr
	}
	return out, nil
}

func decodeFieldRules(n *rt.JsonNode, ctx string) ([]fieldRule, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]fieldRule, 0, len(n.Elems))
	for i, el := range n.Elems {
		fc := fmt.Sprintf("%s[%d]", ctx, i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", fc)
		}
		var fr fieldRule
		var hasPath, hasBase bool
		for _, f := range el.Fields {
			var err error
			k := fc + "." + f.Key
			switch f.Key {
			case "path":
				fr.Path, err = expectString(f.Node, k)
				hasPath = true
			case "base":
				fr.Base, err = expectString(f.Node, k)
				hasBase = true
			case "optional":
				fr.Optional, err = expectBool(f.Node, k)
			case "is_union":
				fr.IsUnion, err = expectBool(f.Node, k)
			case "string_literals":
				fr.StringLiterals, err = decodeStrings(f.Node, k)
			case "int_literals":
				fr.IntLiterals, err = decodeInts(f.Node, k)
			case "float_literals":
				fr.FloatLiterals, err = decodeFloats(f.Node, k)
			case "bool_literals":
				fr.BoolLiterals, err = decodeBools(f.Node, k)
			case "constraints":
				fr.Constraints, err = decodeConstraints(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasPath || !hasBase {
			return nil, fmt.Errorf("%s requires path and base", fc)
		}
		out = append(out, fr)
	}
	return out, nil
}

func decodeConstraints(n *rt.JsonNode, ctx string) ([]constraintRule, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]constraintRule, 0, len(n.Elems))
	for i, el := range n.Elems {
		cc := fmt.Sprintf("%s[%d]", ctx, i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", cc)
		}
		var cr constraintRule
		var hasKind bool
		for _, f := range el.Fields {
			k := cc + "." + f.Key
			var err error
			switch f.Key {
			case "kind":
				cr.Kind, err = expectString(f.Node, k)
				hasKind = true
			case "min_int":
				v, e := expectInt(f.Node, k)
				err = e
				cr.MinInt = &v
			case "max_int":
				v, e := expectInt(f.Node, k)
				err = e
				cr.MaxInt = &v
			case "min_flt":
				v, e := expectFloat(f.Node, k)
				err = e
				cr.MinFlt = &v
			case "max_flt":
				v, e := expectFloat(f.Node, k)
				err = e
				cr.MaxFlt = &v
			case "is_float":
				cr.IsFloat, err = expectBool(f.Node, k)
			case "arg":
				cr.Arg, err = expectString(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasKind {
			return nil, fmt.Errorf("%s requires kind", cc)
		}
		out = append(out, cr)
	}
	return out, nil
}

func decodePlanOps(n *rt.JsonNode) ([]planOp, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("plan must be an array")
	}
	out := make([]planOp, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("plan[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var op planOp
		var hs, hf, hop, hk bool
		for _, f := range el.Fields {
			k := ctx + "." + f.Key
			var err error
			switch f.Key {
			case "flow":
				op.Flow, err = expectString(f.Node, k)
			case "schema":
				op.Schema, err = expectString(f.Node, k)
				hs = true
			case "file":
				op.File, err = expectString(f.Node, k)
				hf = true
			case "op":
				op.Op, err = expectString(f.Node, k)
				hop = true
			case "key":
				op.Key, err = expectString(f.Node, k)
				hk = true
			case "dynamic":
				op.Dynamic, err = expectBool(f.Node, k)
			case "allow":
				op.Allow, err = decodeStrings(f.Node, k)
			case "old":
				op.OldJSON, err = expectString(f.Node, k)
				op.HasOld = true
			case "new":
				op.NewJSON, err = expectString(f.Node, k)
				op.HasNew = true
			case "origin":
				op.Origin, err = expectString(f.Node, k)
			case "witness_refs":
				op.WitnessRefs, err = decodeStrings(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hs || !hf || !hop || !hk {
			return nil, fmt.Errorf("%s requires schema, file, op, and key", ctx)
		}
		switch op.Op {
		case "set":
			if !op.HasNew || op.NewJSON == "" {
				return nil, fmt.Errorf("%s: set operation requires non-empty \"new\" JSON payload", ctx)
			}
		case "delete":
			if op.HasNew {
				return nil, fmt.Errorf("%s: delete operation must not carry \"new\"", ctx)
			}
		default:
			return nil, fmt.Errorf("%s: unsupported op %q (expected set or delete)", ctx, op.Op)
		}
		out = append(out, op)
	}
	return out, nil
}

func decodePlanWitnesses(n *rt.JsonNode) ([]rt.PlanWitness, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("witnesses must be an array")
	}
	seenIDs := make(map[string]bool, len(n.Elems))
	out := make([]rt.PlanWitness, 0, len(n.Elems))
	for i, el := range n.Elems {
		ctx := fmt.Sprintf("witnesses[%d]", i)
		if el.Kind != rt.JSONObject {
			return nil, fmt.Errorf("%s must be an object", ctx)
		}
		var w rt.PlanWitness
		var hasID, hasTag, hasFlow bool
		for _, f := range el.Fields {
			k := ctx + "." + f.Key
			var err error
			switch f.Key {
			case "id":
				w.ID, err = expectString(f.Node, k)
				hasID = true
			case "tag":
				w.Tag, err = expectString(f.Node, k)
				hasTag = true
			case "bound_key":
				w.BoundKey, err = expectString(f.Node, k)
			case "flow":
				w.Flow, err = expectString(f.Node, k)
				hasFlow = true
			case "file_sha256":
				w.FileSHA256, err = decodeStringMap(f.Node, k)
				if err == nil {
					for fk, sha := range w.FileSHA256 {
						if !isSHA256Hex(sha) {
							err = fmt.Errorf("%s.%s must be 64 lowercase hex chars", k, fk)
							break
						}
					}
				}
			case "reads":
				w.Reads, err = decodeStringMap(f.Node, k)
			case "proves":
				w.Proves, err = expectString(f.Node, k)
			case "consumed":
				w.Consumed, err = expectBool(f.Node, k)
			case "scope":
				w.Scope, err = expectString(f.Node, k)
			default:
				return nil, fmt.Errorf("unknown field %s", k)
			}
			if err != nil {
				return nil, err
			}
		}
		if !hasID || !hasTag || !hasFlow || w.ID == "" || w.Tag == "" || w.Flow == "" {
			return nil, fmt.Errorf("%s requires non-empty id, tag, and flow", ctx)
		}
		if seenIDs[w.ID] {
			return nil, fmt.Errorf("duplicate witness id %q", w.ID)
		}
		seenIDs[w.ID] = true
		out = append(out, w)
	}
	return out, nil
}

func decodeStringMap(n *rt.JsonNode, ctx string) (map[string]string, error) {
	if n.Kind != rt.JSONObject {
		return nil, fmt.Errorf("%s must be an object", ctx)
	}
	out := make(map[string]string, len(n.Fields))
	for _, f := range n.Fields {
		v, err := expectString(f.Node, ctx+"."+f.Key)
		if err != nil {
			return nil, err
		}
		out[f.Key] = v
	}
	return out, nil
}

func maxSeqForCapMap(mutSeqs map[string]uint64, capSpec string) uint64 {
	schema, pattern, _ := strings.Cut(capSpec, ".")
	prefix := schema + "\x00"
	var maxSeq uint64
	for mk, seq := range mutSeqs {
		if !strings.HasPrefix(mk, prefix) {
			continue
		}
		writtenKey := mk[len(prefix):]
		if rt.KeyPatternsOverlap(pattern, writtenKey) && seq > maxSeq {
			maxSeq = seq
		}
	}
	return maxSeq
}

func captureInvariantEnv(refs map[string]bool, bySchema map[string]*targetFile, out map[string][]byte) error {
	keys := make([]string, 0, len(refs))
	for rk := range refs {
		keys = append(keys, rk)
	}
	sort.Strings(keys)
	for _, rk := range keys {
		schemaName, keyPath, ok := strings.Cut(rk, ".")
		if !ok || schemaName == "" || keyPath == "" {
			return fmt.Errorf("invalid invariant field reference %q", rk)
		}
		tf, exists := bySchema[schemaName]
		if !exists {
			return fmt.Errorf("invariant references unknown schema %q", schemaName)
		}
		node, found := tf.GetPath(keyPath)
		if !found {
			isOpt := false
			for _, f := range tf.rule.Fields {
				if f.Path == keyPath && f.Optional {
					isOpt = true
					break
				}
			}
			if isOpt {
				out[rk] = []byte("null")
				continue
			}
			return fmt.Errorf("invariant field %s.%s missing from %s", schemaName, keyPath, tf.spec.File)
		}
		out[rk] = append([]byte(nil), node.Bytes()...)
	}
	return nil
}

func verifyWitnessReadsAndProves(w rt.PlanWitness, bySchema map[string]*targetFile) (unsupported int, err error) {
	wEnv := make(map[string][]byte, len(w.Reads))
	readKeys := make([]string, 0, len(w.Reads))
	for rk := range w.Reads {
		readKeys = append(readKeys, rk)
	}
	sort.Strings(readKeys)
	for _, ref := range readKeys {
		wantRaw := w.Reads[ref]
		schemaName, key, ok := strings.Cut(ref, ".")
		if !ok || schemaName == "" || key == "" {
			return 0, fmt.Errorf("witness %q has invalid read reference %q (expected Schema.key)", w.ID, ref)
		}
		tf, exists := bySchema[schemaName]
		if !exists {
			return 0, fmt.Errorf("witness %q read %q references unknown schema %q", w.ID, ref, schemaName)
		}
		wantNode, perr := rt.ParseStrictJSON([]byte(wantRaw))
		if perr != nil {
			return 0, fmt.Errorf("witness %q read %q has invalid JSON %q: %w", w.ID, ref, wantRaw, perr)
		}
		liveNode, found := tf.GetPath(key)
		if !found {
			return 0, fmt.Errorf("witness %q read %q is missing from live file %s", w.ID, ref, tf.spec.File)
		}
		liveBytes := liveNode.Bytes()
		if rt.CanonicalJSONKey(liveBytes) != rt.CanonicalJSONKey(wantNode.Bytes()) {
			return 0, fmt.Errorf("witness %q read mismatch for %s (witness=%s, live=%s)", w.ID, ref, wantRaw, string(liveBytes))
		}
		wEnv[ref] = liveBytes
	}
	if strings.TrimSpace(w.Proves) != "" {
		pass, sup, eerr := rt.EvalSimpleProves(w.Proves, wEnv)
		if eerr != nil {
			return 0, fmt.Errorf("witness %q proves %q error: %w", w.ID, w.Proves, eerr)
		}
		if !sup {
			return 1, fmt.Errorf("witness %q proves %q uses unsupported syntax", w.ID, w.Proves)
		}
		if !pass {
			return 0, fmt.Errorf("witness %q proves condition %q evaluated to false", w.ID, w.Proves)
		}
	}
	return 0, nil
}

func verifyPlanWitnessesStatic(doc *planDocument, bySchema map[string]*targetFile) (byID map[string]rt.PlanWitness, checkedUnref int, unsupported int, err error) {
	byID = make(map[string]rt.PlanWitness, len(doc.Witnesses))
	shaByFile := make(map[string]string, len(bySchema))
	for _, tf := range bySchema {
		shaByFile[tf.spec.File] = tf.spec.SHA256
	}
	for _, w := range doc.Witnesses {
		byID[w.ID] = w
		if w.Scope != "" {
			dgen, _, serr := rt.ParseTagScope(w.Scope)
			if serr != nil {
				return nil, 0, 0, fmt.Errorf("witness %q has malformed scope: %w", w.ID, serr)
			}
			if dgen != 0 {
				return nil, 0, 0, fmt.Errorf("witness %q has non-zero discard generation %d in scope", w.ID, dgen)
			}
		}
		for ref, wantSHA := range w.FileSHA256 {
			liveSHA, ok := shaByFile[ref]
			if !ok {
				if tf, sok := bySchema[ref]; sok {
					liveSHA = tf.spec.SHA256
					ok = true
				}
			}
			if !ok {
				return nil, 0, 0, fmt.Errorf("witness %q references unknown file/schema %q in file_sha256", w.ID, ref)
			}
			if liveSHA != wantSHA {
				return nil, 0, 0, fmt.Errorf("witness %q file_sha256 mismatch for %q (witness=%s, live=%s)", w.ID, ref, wantSHA, liveSHA)
			}
		}
	}
	referenced := make(map[string]bool)
	consumedBy := make(map[string]int)
	for i, op := range doc.Plan {
		for _, wid := range op.WitnessRefs {
			w, ok := byID[wid]
			if !ok {
				return nil, 0, 0, fmt.Errorf("plan[%d]: references unknown witness %q", i, wid)
			}
			referenced[wid] = true
			if w.Consumed {
				if prevIdx, used := consumedBy[wid]; used {
					return nil, 0, 0, fmt.Errorf("plan[%d]: consumed witness %q already referenced by plan[%d]", i, wid, prevIdx)
				}
				consumedBy[wid] = i
			}
		}
	}
	for _, w := range doc.Witnesses {
		if referenced[w.ID] {
			continue
		}
		if w.Scope != "" {
			_, caps, _ := rt.ParseTagScope(w.Scope)
			for capSpec, wantSeq := range caps {
				if wantSeq != 0 {
					return nil, checkedUnref, unsupported, fmt.Errorf("unreferenced witness %q scope expects non-zero seq %d for %s", w.ID, wantSeq, capSpec)
				}
			}
		}
		unsup, verr := verifyWitnessReadsAndProves(w, bySchema)
		if verr != nil {
			return nil, checkedUnref, unsupported + unsup, verr
		}
		checkedUnref++
	}
	return byID, checkedUnref, unsupported, nil
}

func witnessOverlapsOp(w rt.PlanWitness, schema, key string) bool {
	target := schema + "." + key
	if w.Scope != "" {
		_, caps, serr := rt.ParseTagScope(w.Scope)
		if serr == nil {
			for capSpec := range caps {
				if rt.KeyPatternsOverlap(capSpec, target) {
					return true
				}
			}
		}
	}
	for rk := range w.Reads {
		if rt.KeyPatternsOverlap(rk, target) {
			return true
		}
	}
	return false
}

func verifyOpWitnessesAtStep(opIdx int, op planOp, byID map[string]rt.PlanWitness, bySchema map[string]*targetFile, mutSeqs map[string]uint64, checkedIDs map[string]bool, hasFlowScope bool, activeFlowWitness map[string]bool) (verifiedTags map[string]bool, unsupported int, err error) {
	verifiedTags = make(map[string]bool, len(op.WitnessRefs))
	for _, wid := range op.WitnessRefs {
		w := byID[wid]
		// A witness already verified at the entry of the current contiguous non-empty flow block
		// remains valid for subsequent emits in that same flow block that do not re-mutate any
		// key covered by the witness itself (matching flow-prologue AssertFresh semantics).
		if hasFlowScope && activeFlowWitness[wid] && !witnessOverlapsOp(w, op.Schema, op.Key) {
			checkedIDs[w.ID] = true
			verifiedTags[w.Tag] = true
			continue
		}
		if w.Scope != "" {
			dgen, caps, serr := rt.ParseTagScope(w.Scope)
			if serr != nil || dgen != 0 {
				return nil, 0, fmt.Errorf("plan[%d]: witness %q has invalid scope %q", opIdx, w.ID, w.Scope)
			}
			capKeys := make([]string, 0, len(caps))
			for ck := range caps {
				capKeys = append(capKeys, ck)
			}
			sort.Strings(capKeys)
			for _, capSpec := range capKeys {
				wantSeq := caps[capSpec]
				curSeq := maxSeqForCapMap(mutSeqs, capSpec)
				if curSeq != wantSeq {
					return nil, 0, fmt.Errorf("plan[%d]: witness %q is stale for %s (scope seq=%d, current seq=%d)", opIdx, w.ID, capSpec, wantSeq, curSeq)
				}
			}
		} else {
			readKeys := make([]string, 0, len(w.Reads))
			for rk := range w.Reads {
				readKeys = append(readKeys, rk)
			}
			sort.Strings(readKeys)
			for _, rk := range readKeys {
				if maxSeqForCapMap(mutSeqs, rk) > 0 {
					return nil, 0, fmt.Errorf("plan[%d]: witness %q is stale: preceding plan op modified %s", opIdx, w.ID, rk)
				}
			}
		}
		unsup, verr := verifyWitnessReadsAndProves(w, bySchema)
		if verr != nil {
			return nil, unsup, fmt.Errorf("plan[%d]: %w", opIdx, verr)
		}
		if hasFlowScope {
			activeFlowWitness[w.ID] = true
		}
		checkedIDs[w.ID] = true
		verifiedTags[w.Tag] = true
	}
	return verifiedTags, 0, nil
}

func mermaidLabel(s string) string {
	s = strings.ReplaceAll(s, "\r\n", " ")
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, "\r", " ")
	s = strings.ReplaceAll(s, "\"", "&quot;")
	return s
}

func renderWitnessMermaid(doc *planDocument) []byte {
	var b strings.Builder
	b.WriteString("flowchart LR\n")
	fileNodeBySchema := make(map[string]string, len(doc.Files))
	fileNodeByPath := make(map[string]string, len(doc.Files))
	for i, f := range doc.Files {
		id := fmt.Sprintf("f%d", i)
		fileNodeBySchema[f.Schema] = id
		fileNodeByPath[f.File] = id
		shortSHA := f.SHA256
		if len(shortSHA) > 8 {
			shortSHA = shortSHA[:8]
		}
		fmt.Fprintf(&b, "  %s[\"%s (%s @%s)\"]\n", id, mermaidLabel(f.Schema), mermaidLabel(f.File), shortSHA)
	}
	witnessNode := make(map[string]string, len(doc.Witnesses))
	readNodeIdx := 0
	for i, w := range doc.Witnesses {
		wid := fmt.Sprintf("w%d", i)
		witnessNode[w.ID] = wid
		label := w.ID + ": " + w.Tag
		if w.Proves != "" {
			label += " [" + w.Proves + "]"
		}
		if w.Consumed {
			label += " (consumed)"
		}
		fmt.Fprintf(&b, "  %s[\"%s\"]\n", wid, mermaidLabel(label))
		linkedFromFile := make(map[string]bool)
		readKeys := make([]string, 0, len(w.Reads))
		for rk := range w.Reads {
			readKeys = append(readKeys, rk)
		}
		sort.Strings(readKeys)
		for _, rk := range readKeys {
			rid := fmt.Sprintf("r%d", readNodeIdx)
			readNodeIdx++
			fmt.Fprintf(&b, "  %s[\"%s = %s\"]\n", rid, mermaidLabel(rk), mermaidLabel(w.Reads[rk]))
			if schemaName, _, ok := strings.Cut(rk, "."); ok {
				if fid, fok := fileNodeBySchema[schemaName]; fok {
					fmt.Fprintf(&b, "  %s --> %s\n", fid, rid)
					linkedFromFile[fid] = true
				}
			}
			fmt.Fprintf(&b, "  %s --> %s\n", rid, wid)
		}
		shaKeys := make([]string, 0, len(w.FileSHA256))
		for sk := range w.FileSHA256 {
			shaKeys = append(shaKeys, sk)
		}
		sort.Strings(shaKeys)
		for _, sk := range shaKeys {
			fid := fileNodeByPath[sk]
			if fid == "" {
				fid = fileNodeBySchema[sk]
			}
			if fid != "" && !linkedFromFile[fid] {
				fmt.Fprintf(&b, "  %s --> %s\n", fid, wid)
				linkedFromFile[fid] = true
			}
		}
	}
	for i, op := range doc.Plan {
		oid := fmt.Sprintf("o%d", i)
		label := fmt.Sprintf("op[%d]: %s %s.%s", i, op.Op, op.Schema, op.Key)
		fmt.Fprintf(&b, "  %s[\"%s\"]\n", oid, mermaidLabel(label))
		if len(op.WitnessRefs) > 0 {
			for _, ref := range op.WitnessRefs {
				if wid, ok := witnessNode[ref]; ok {
					fmt.Fprintf(&b, "  %s --> %s\n", wid, oid)
				}
			}
		} else if fid, ok := fileNodeBySchema[op.Schema]; ok {
			fmt.Fprintf(&b, "  %s --> %s\n", fid, oid)
		}
	}
	return []byte(b.String())
}

func decodeStrings(n *rt.JsonNode, ctx string) ([]string, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]string, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := expectString(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

func decodeInts(n *rt.JsonNode, ctx string) ([]int64, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]int64, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := expectInt(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

func decodeFloats(n *rt.JsonNode, ctx string) ([]float64, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]float64, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := expectFloat(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

func decodeBools(n *rt.JsonNode, ctx string) ([]bool, error) {
	if n.Kind != rt.JSONArray {
		return nil, fmt.Errorf("%s must be an array", ctx)
	}
	out := make([]bool, 0, len(n.Elems))
	for i, el := range n.Elems {
		v, err := expectBool(el, fmt.Sprintf("%s[%d]", ctx, i))
		if err != nil {
			return nil, err
		}
		out = append(out, v)
	}
	return out, nil
}

func expectString(n *rt.JsonNode, ctx string) (string, error) {
	if n.Kind != rt.JSONString {
		return "", fmt.Errorf("%s must be a string", ctx)
	}
	return n.Str, nil
}

func expectBool(n *rt.JsonNode, ctx string) (bool, error) {
	if n.Kind != rt.JSONBool {
		return false, fmt.Errorf("%s must be a bool", ctx)
	}
	return n.Bool, nil
}

func expectInt(n *rt.JsonNode, ctx string) (int64, error) {
	if n.Kind != rt.JSONNumber {
		return 0, fmt.Errorf("%s must be an integer", ctx)
	}
	v, err := strconv.ParseInt(string(n.Raw), 10, 64)
	if err != nil {
		return 0, fmt.Errorf("%s must be a valid int64: %w", ctx, err)
	}
	return v, nil
}

func expectFloat(n *rt.JsonNode, ctx string) (float64, error) {
	if n.Kind != rt.JSONNumber {
		return 0, fmt.Errorf("%s must be a finite number", ctx)
	}
	v, err := strconv.ParseFloat(string(n.Raw), 64)
	if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, fmt.Errorf("%s must be a finite float64", ctx)
	}
	return v, nil
}

func isSHA256Hex(s string) bool {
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

func canonicalPath(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	resolved, err := filepath.EvalSymlinks(abs)
	if err != nil {
		return "", err
	}
	return filepath.Clean(resolved), nil
}

var (
	errUseRootCreateTemp = errors.New("use os.Root temp file creation")
	errUseRootRename     = errors.New("use os.Root rename")

	// Test seam hooks; by default they delegate directly to os.Root operations.
	createTempFn = func(dir, pattern string) (*os.File, error) {
		return nil, errUseRootCreateTemp
	}
	renameFileFn = func(oldpath, newpath string) error {
		return errUseRootRename
	}
)

func canonMapKey(p string) string {
	if runtime.GOOS == "windows" {
		return strings.ToLower(p)
	}
	return p
}

func splitAnchorAndSegments(absPath string) (string, []string, error) {
	clean := filepath.Clean(absPath)
	if !filepath.IsAbs(clean) {
		return "", nil, fmt.Errorf("path %q is not absolute", absPath)
	}
	sep := string(filepath.Separator)
	var anchor, rest string
	if runtime.GOOS == "windows" {
		vol := filepath.VolumeName(clean)
		if vol == "" {
			return "", nil, fmt.Errorf("path %q missing volume name", absPath)
		}
		if strings.HasPrefix(vol, `\\`) {
			parts := strings.Split(strings.TrimPrefix(vol, `\\`), `\`)
			if len(parts) != 2 || parts[0] == "" || parts[1] == "" {
				return "", nil, fmt.Errorf("path %q has malformed UNC volume", absPath)
			}
		}
		anchor = vol + sep
		switch {
		case clean == vol:
			rest = ""
		case strings.HasPrefix(clean, anchor):
			rest = strings.TrimPrefix(clean, anchor)
		default:
			return "", nil, fmt.Errorf("path %q is not anchored at %q", absPath, anchor)
		}
	} else {
		if !strings.HasPrefix(clean, sep) {
			return "", nil, fmt.Errorf("path %q is not rooted at %q", absPath, sep)
		}
		anchor = sep
		rest = strings.TrimPrefix(clean, sep)
	}
	if rest == "" {
		return anchor, nil, nil
	}
	rawSegs := strings.Split(rest, sep)
	segs := make([]string, 0, len(rawSegs))
	for _, seg := range rawSegs {
		if seg == "" || seg == "." {
			continue
		}
		if seg == ".." {
			return "", nil, fmt.Errorf("path %q contains parent traversal segment", absPath)
		}
		segs = append(segs, seg)
	}
	return anchor, segs, nil
}

func stepNoSymlinkRoot(start *os.Root, segs []string, display string) (*os.Root, error) {
	cur, err := start.OpenRoot(".")
	if err != nil {
		return nil, fmt.Errorf("stat %s: %w", display, err)
	}
	for _, seg := range segs {
		if seg == "" || seg == "." {
			continue
		}
		fi, err := cur.Lstat(seg)
		if err != nil {
			_ = cur.Close()
			return nil, fmt.Errorf("stat %s: %w", display, err)
		}
		if fi.Mode()&os.ModeSymlink != 0 {
			_ = cur.Close()
			return nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		next, err := cur.OpenRoot(seg)
		if err != nil {
			if fi2, lerr := cur.Lstat(seg); lerr == nil && fi2.Mode()&os.ModeSymlink != 0 {
				_ = cur.Close()
				return nil, fmt.Errorf("symlink not permitted along path %q", display)
			}
			_ = cur.Close()
			return nil, fmt.Errorf("open dir %s: %w", display, err)
		}
		di, err := next.Stat(".")
		if err != nil {
			_ = next.Close()
			_ = cur.Close()
			return nil, fmt.Errorf("stat %s: %w", display, err)
		}
		if !os.SameFile(fi, di) {
			_ = next.Close()
			_ = cur.Close()
			return nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		_ = cur.Close()
		cur = next
	}
	return cur, nil
}

func openNoSymlinkDirRoot(absDir, display string) (*os.Root, error) {
	anchor, segs, err := splitAnchorAndSegments(absDir)
	if err != nil {
		return nil, err
	}
	anchorRoot, err := os.OpenRoot(anchor)
	if err != nil {
		return nil, fmt.Errorf("open root %s: %w", anchor, err)
	}
	defer anchorRoot.Close()
	return stepNoSymlinkRoot(anchorRoot, segs, display)
}

func openNoSymlinkParentRoot(absPath string) (*os.Root, string, error) {
	clean := filepath.Clean(absPath)
	if !filepath.IsAbs(clean) {
		return nil, "", fmt.Errorf("path %q is not absolute", absPath)
	}
	parent := filepath.Dir(clean)
	base := filepath.Base(clean)
	if parent == clean || base == "" || base == "." || base == ".." || base == string(filepath.Separator) {
		return nil, "", fmt.Errorf("path %q has invalid file name", absPath)
	}
	root, err := openNoSymlinkDirRoot(parent, clean)
	if err != nil {
		return nil, "", err
	}
	return root, base, nil
}

func openNoSymlinkTargetInRoot(baseRoot *os.Root, canonBase, full, display string) (*os.Root, string, error) {
	rel, err := filepath.Rel(canonBase, full)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return nil, "", fmt.Errorf("path %q escapes base directory", display)
	}
	if rel == "." {
		return nil, "", fmt.Errorf("path %q refers to base directory itself", display)
	}
	parts := strings.Split(rel, string(filepath.Separator))
	parentRoot, err := stepNoSymlinkRoot(baseRoot, parts[:len(parts)-1], display)
	if err != nil {
		return nil, "", err
	}
	baseName := parts[len(parts)-1]
	if _, err := rejectLeafSymlink(parentRoot, baseName, display, true); err != nil {
		_ = parentRoot.Close()
		return nil, "", err
	}
	return parentRoot, baseName, nil
}

func rejectLeafSymlink(root *os.Root, baseName, display string, mustExist bool) (os.FileInfo, error) {
	fi, err := root.Lstat(baseName)
	if err != nil {
		if !mustExist && errors.Is(err, os.ErrNotExist) {
			return nil, nil
		}
		return nil, fmt.Errorf("stat %s: %w", display, err)
	}
	if fi.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("symlink not permitted along path %q", display)
	}
	return fi, nil
}

func readFileNoSymlink(root *os.Root, baseName, display string) ([]byte, os.FileInfo, error) {
	linfo, err := rejectLeafSymlink(root, baseName, display, true)
	if err != nil {
		return nil, nil, err
	}
	f, err := root.Open(baseName)
	if err != nil {
		if fi2, lerr := root.Lstat(baseName); lerr == nil && fi2.Mode()&os.ModeSymlink != 0 {
			return nil, nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		return nil, nil, fmt.Errorf("read %s: %w", display, err)
	}
	defer f.Close()
	finfo, err := f.Stat()
	if err != nil {
		return nil, nil, fmt.Errorf("stat %s: %w", display, err)
	}
	if !os.SameFile(linfo, finfo) {
		return nil, nil, fmt.Errorf("symlink not permitted along path %q", display)
	}
	data, err := io.ReadAll(f)
	if err != nil {
		return nil, nil, fmt.Errorf("read %s: %w", display, err)
	}
	return data, finfo, nil
}

func createTempFileInRoot(root *os.Root, prefix, suffix string, perm os.FileMode) (*os.File, string, error) {
	var rnd [12]byte
	for attempt := 0; attempt < 64; attempt++ {
		if _, err := rand.Read(rnd[:]); err != nil {
			return nil, "", fmt.Errorf("generate temp suffix: %w", err)
		}
		name := prefix + hex.EncodeToString(rnd[:]) + suffix
		f, err := root.OpenFile(name, os.O_CREATE|os.O_EXCL|os.O_WRONLY, perm|0600)
		if err == nil {
			return f, name, nil
		}
		if errors.Is(err, os.ErrExist) {
			continue
		}
		return nil, "", err
	}
	return nil, "", fmt.Errorf("create temp file: exhausted collision retries")
}

func syncDirRoot(root *os.Root) {
	d, err := root.Open(".")
	if err == nil {
		_ = d.Sync()
		_ = d.Close()
	}
}

func writeAtomicInRoot(root *os.Root, dir, baseName, display string, data []byte, perm os.FileMode) error {
	if _, err := rejectLeafSymlink(root, baseName, display, false); err != nil {
		return err
	}
	var tmpName string
	tmp, err := createTempFn(dir, ".probatio-apply-*.tmp")
	if err != nil {
		if !errors.Is(err, errUseRootCreateTemp) {
			return err
		}
		tmp, tmpName, err = createTempFileInRoot(root, ".probatio-apply-", ".tmp", perm)
		if err != nil {
			return err
		}
	} else {
		tmpName = filepath.Base(tmp.Name())
	}
	removeTmp := func() {
		if rerr := root.Remove(tmpName); rerr != nil && !errors.Is(rerr, os.ErrNotExist) {
			_ = root.Chmod(tmpName, 0600)
			_ = root.Remove(tmpName)
		}
	}
	cleanup := func() {
		_ = tmp.Close()
		removeTmp()
	}
	if _, err := tmp.Write(data); err != nil {
		cleanup()
		return err
	}
	if err := tmp.Chmod(perm); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Sync(); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Close(); err != nil {
		removeTmp()
		return err
	}
	if _, err := rejectLeafSymlink(root, baseName, display, false); err != nil {
		removeTmp()
		return err
	}
	if err := renameFileFn(filepath.Join(dir, tmpName), filepath.Join(dir, baseName)); err != nil {
		if !errors.Is(err, errUseRootRename) {
			removeTmp()
			return err
		}
		if rerr := root.Rename(tmpName, baseName); rerr != nil {
			if runtime.GOOS == "windows" && errors.Is(rerr, os.ErrPermission) {
				if _, lerr := rejectLeafSymlink(root, baseName, display, false); lerr == nil {
					_ = root.Chmod(baseName, 0600)
					if retryErr := root.Rename(tmpName, baseName); retryErr == nil {
						syncDirRoot(root)
						return nil
					}
				}
			}
			removeTmp()
			return rerr
		}
	}
	syncDirRoot(root)
	return nil
}

func writeAtomicSync(path string, data []byte, perm os.FileMode) error {
	abs, err := filepath.Abs(path)
	if err != nil {
		return err
	}
	root, baseName, err := openNoSymlinkParentRoot(abs)
	if err != nil {
		return err
	}
	defer root.Close()
	return writeAtomicInRoot(root, filepath.Dir(abs), baseName, abs, data, perm)
}

func schemaRuleHasKey(r schemaRule, key string) bool {
	for _, f := range r.Fields {
		if f.Path == key {
			return true
		}
	}
	return false
}

func validateCanonicalPlanPath(p string) error {
	if p == "" {
		return fmt.Errorf("has empty file path")
	}
	if strings.ContainsRune(p, 0) {
		return fmt.Errorf("path %q contains NUL byte", p)
	}
	if strings.ContainsRune(p, '\\') {
		return fmt.Errorf("path %q is not a canonical relative slash path", p)
	}
	if strings.HasPrefix(p, "/") || (len(p) >= 2 && p[1] == ':') {
		return fmt.Errorf("path %q escapes base directory (must be relative)", p)
	}
	for _, seg := range strings.Split(p, "/") {
		if seg == ".." {
			return fmt.Errorf("path %q escapes base directory (non-canonical '..' segment)", p)
		}
		if seg == "" || seg == "." {
			return fmt.Errorf("path %q is not a canonical relative path", p)
		}
	}
	return nil
}

func normRelPath(p string) string {
	return path.Clean(strings.ReplaceAll(p, "\\", "/"))
}

func flowWriteAllowed(entries []string, schema, key string) bool {
	for _, w := range entries {
		if w == schema {
			return true
		}
		if idx := strings.IndexByte(w, '.'); idx > 0 && idx+1 < len(w) {
			if _, err := rt.ValidateDotPath(w[idx+1:]); err != nil {
				continue
			}
			if w[:idx] == schema && rt.KeyAllowed([]string{w[idx+1:]}, key) {
				return true
			}
		}
	}
	return false
}

func canonConstraint(c constraintRule) string {
	var b strings.Builder
	fmt.Fprintf(&b, "k=%s;f=%v;a=%q;", c.Kind, c.IsFloat, c.Arg)
	if c.MinInt != nil {
		fmt.Fprintf(&b, "mini=%d;", *c.MinInt)
	}
	if c.MaxInt != nil {
		fmt.Fprintf(&b, "maxi=%d;", *c.MaxInt)
	}
	if c.MinFlt != nil {
		v := *c.MinFlt
		if v == 0 {
			v = 0
		}
		fmt.Fprintf(&b, "minf=%016x;", math.Float64bits(v))
	}
	if c.MaxFlt != nil {
		v := *c.MaxFlt
		if v == 0 {
			v = 0
		}
		fmt.Fprintf(&b, "maxf=%016x;", math.Float64bits(v))
	}
	return b.String()
}

func diffSchemaRule(got, want schemaRule) string {
	if normRelPath(got.File) != normRelPath(want.File) {
		return fmt.Sprintf("file %q != pinned %q", got.File, want.File)
	}
	if len(got.Fields) != len(want.Fields) {
		return fmt.Sprintf("field count %d != pinned %d", len(got.Fields), len(want.Fields))
	}
	gf := append([]fieldRule(nil), got.Fields...)
	wf := append([]fieldRule(nil), want.Fields...)
	sort.Slice(gf, func(i, j int) bool { return gf[i].Path < gf[j].Path })
	sort.Slice(wf, func(i, j int) bool { return wf[i].Path < wf[j].Path })
	for i := range gf {
		a, b := gf[i], wf[i]
		if a.Path != b.Path || a.Base != b.Base || a.Optional != b.Optional || a.IsUnion != b.IsUnion {
			return fmt.Sprintf("field %q signature differs from pinned policy", b.Path)
		}
		if !sortedStringsEqual(a.StringLiterals, b.StringLiterals) ||
			!sortedIntsEqual(a.IntLiterals, b.IntLiterals) ||
			!sortedFloatsEqual(a.FloatLiterals, b.FloatLiterals) ||
			!sortedBoolsEqual(a.BoolLiterals, b.BoolLiterals) {
			return fmt.Sprintf("field %q union literals differ from pinned policy", b.Path)
		}
		ac := make([]string, len(a.Constraints))
		for j, c := range a.Constraints {
			ac[j] = canonConstraint(c)
		}
		bc := make([]string, len(b.Constraints))
		for j, c := range b.Constraints {
			bc[j] = canonConstraint(c)
		}
		if !sortedStringsEqual(ac, bc) {
			return fmt.Sprintf("field %q constraints differ from pinned policy", b.Path)
		}
	}
	return ""
}

func sortedStringsEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	x := append([]string(nil), a...)
	y := append([]string(nil), b...)
	sort.Strings(x)
	sort.Strings(y)
	for i := range x {
		if x[i] != y[i] {
			return false
		}
	}
	return true
}

func sortedIntsEqual(a, b []int64) bool {
	if len(a) != len(b) {
		return false
	}
	x := append([]int64(nil), a...)
	y := append([]int64(nil), b...)
	sort.Slice(x, func(i, j int) bool { return x[i] < x[j] })
	sort.Slice(y, func(i, j int) bool { return y[i] < y[j] })
	for i := range x {
		if x[i] != y[i] {
			return false
		}
	}
	return true
}

func sortedFloatsEqual(a, b []float64) bool {
	if len(a) != len(b) {
		return false
	}
	bits := func(in []float64) []uint64 {
		out := make([]uint64, len(in))
		for i, v := range in {
			if v == 0 {
				v = 0
			}
			out[i] = math.Float64bits(v)
		}
		sort.Slice(out, func(i, j int) bool { return out[i] < out[j] })
		return out
	}
	x, y := bits(a), bits(b)
	for i := range x {
		if x[i] != y[i] {
			return false
		}
	}
	return true
}

func sortedBoolsEqual(a, b []bool) bool {
	if len(a) != len(b) {
		return false
	}
	var ta, tb int
	for _, v := range a {
		if v {
			ta++
		}
	}
	for _, v := range b {
		if v {
			tb++
		}
	}
	return ta == tb
}

func toRuntimeSchemaRule(sr schemaRule) rt.SchemaRule {
	fields := make([]rt.SchemaFieldRule, len(sr.Fields))
	for i, f := range sr.Fields {
		cs := make([]rt.ConstraintRule, len(f.Constraints))
		for j, c := range f.Constraints {
			cs[j] = rt.ConstraintRule{
				Kind:    c.Kind,
				MinInt:  c.MinInt,
				MaxInt:  c.MaxInt,
				MinFlt:  c.MinFlt,
				MaxFlt:  c.MaxFlt,
				IsFloat: c.IsFloat,
				Arg:     c.Arg,
			}
		}
		fields[i] = rt.SchemaFieldRule{
			Path:           f.Path,
			Base:           f.Base,
			Optional:       f.Optional,
			IsUnion:        f.IsUnion,
			StringLiterals: f.StringLiterals,
			IntLiterals:    f.IntLiterals,
			FloatLiterals:  f.FloatLiterals,
			BoolLiterals:   f.BoolLiterals,
			Constraints:    cs,
		}
	}
	return rt.SchemaRule{File: sr.File, Fields: fields}
}

func encodeRollbackPlan(manifestSHA string, files []rt.PlanFileSpec, schemas map[string]rt.SchemaRule, ops []rt.PlanOp) ([]byte, error) {
	return encodeRollbackPlanWithBase(manifestSHA, files, nil, schemas, ops)
}

func encodeRollbackPlanWithBase(manifestSHA string, files, baseFiles []rt.PlanFileSpec, schemas map[string]rt.SchemaRule, ops []rt.PlanOp) ([]byte, error) {
	if files == nil {
		files = []rt.PlanFileSpec{}
	}
	if schemas == nil {
		schemas = map[string]rt.SchemaRule{}
	}
	if ops == nil {
		ops = []rt.PlanOp{}
	}
	payload := rt.PlanDoc{
		DryRun:         true,
		Count:          len(ops),
		ManifestSHA256: manifestSHA,
		Files:          files,
		BaseFiles:      baseFiles,
		Schemas:        schemas,
		Reads:          []rt.PlanRead{},
		Plan:           ops,
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(payload); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

func writeRollbackPlanInRoot(target *preparedOutput, manifestSHA string, files []rt.PlanFileSpec, schemas map[string]rt.SchemaRule, ops []rt.PlanOp) error {
	return writeRollbackPlanWithBaseInRoot(target, manifestSHA, files, nil, schemas, ops)
}

func writeRollbackPlanWithBaseInRoot(target *preparedOutput, manifestSHA string, files, baseFiles []rt.PlanFileSpec, schemas map[string]rt.SchemaRule, ops []rt.PlanOp) error {
	data, err := encodeRollbackPlanWithBase(manifestSHA, files, baseFiles, schemas, ops)
	if err != nil {
		return err
	}
	return writeAtomicInRoot(target.root, target.canonDir, target.baseName, target.display, data, 0600)
}

const maxReplayOutputBytes = 1 << 20 // 1 MiB

type limitedBuffer struct {
	buf       bytes.Buffer
	max       int
	truncated bool
}

func (l *limitedBuffer) Write(p []byte) (int, error) {
	origLen := len(p)
	rem := l.max - l.buf.Len()
	if rem > 0 {
		if len(p) > rem {
			_, _ = l.buf.Write(p[:rem])
			l.truncated = true
		} else {
			_, _ = l.buf.Write(p)
		}
	} else if len(p) > 0 {
		l.truncated = true
	}
	return origLen, nil
}

func (l *limitedBuffer) String() string {
	s := strings.TrimSpace(l.buf.String())
	if l.truncated {
		return s + " [output truncated at 1 MiB]"
	}
	return s
}

func hasWindowsDrivePrefix(p string) bool {
	return len(p) >= 2 && ((p[0] >= 'a' && p[0] <= 'z') || (p[0] >= 'A' && p[0] <= 'Z')) && p[1] == ':'
}

func fileSHA256Hex(p string) (string, error) {
	f, err := os.Open(p)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func stringSlicesEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func verifyReplayPlan(binPath, workDir string, expected *planDocument) error {
	return verifyReplayPlanWithOptions(binPath, workDir, "", expected, nil)
}

func verifyReplayPlanWithOptions(binPath, workDir, expectedBinSHA string, expected *planDocument, stagedFiles map[string][]byte) error {
	if hasWindowsDrivePrefix(binPath) && (len(binPath) < 3 || (binPath[2] != '\\' && binPath[2] != '/')) {
		return fmt.Errorf("drive-relative replay binary path %q is not permitted", binPath)
	}
	resolvedBin := binPath
	if strings.ContainsRune(binPath, filepath.Separator) || strings.ContainsRune(binPath, '/') || strings.ContainsRune(binPath, '\\') || hasWindowsDrivePrefix(binPath) {
		abs, err := filepath.Abs(binPath)
		if err != nil {
			return fmt.Errorf("resolve replay binary %q: %w", binPath, err)
		}
		resolvedBin = abs
		if runtime.GOOS == "windows" && filepath.Ext(resolvedBin) == "" {
			if _, statErr := os.Stat(resolvedBin); errors.Is(statErr, os.ErrNotExist) {
				if _, exeErr := os.Stat(resolvedBin + ".exe"); exeErr == nil {
					resolvedBin += ".exe"
				}
			}
		}
	} else {
		lp, err := exec.LookPath(binPath)
		if err != nil {
			return fmt.Errorf("locate replay binary %q: %w", binPath, err)
		}
		resolvedBin = lp
	}
	if evalBin, err := filepath.EvalSymlinks(resolvedBin); err == nil {
		resolvedBin = filepath.Clean(evalBin)
	}

	tmpDir, err := os.MkdirTemp("", "probatio-apply-replay-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmpDir)

	execBin := resolvedBin
	if expectedBinSHA != "" {
		stagedBin, err := stageVerifiedReplayBinary(resolvedBin, binPath, tmpDir, expectedBinSHA)
		if err != nil {
			return err
		}
		execBin = stagedBin
	}

	replayWorkDir := filepath.Join(tmpDir, "work")
	if err := os.Mkdir(replayWorkDir, 0700); err != nil {
		return fmt.Errorf("create isolated replay work dir: %w", err)
	}
	for _, pf := range expected.Files {
		if err := validateCanonicalPlanPath(pf.File); err != nil {
			return fmt.Errorf("stage replay file %q: %w", pf.File, err)
		}
		relNative := filepath.FromSlash(pf.File)
		var data []byte
		if stagedFiles != nil {
			var ok bool
			data, ok = stagedFiles[pf.File]
			if !ok {
				return fmt.Errorf("missing verified snapshot for replay file %q", pf.File)
			}
		} else {
			var rerr error
			data, rerr = os.ReadFile(filepath.Join(workDir, relNative))
			if rerr != nil {
				return fmt.Errorf("read replay file %q: %w", pf.File, rerr)
			}
		}
		dst := filepath.Join(replayWorkDir, relNative)
		if err := os.MkdirAll(filepath.Dir(dst), 0700); err != nil {
			return fmt.Errorf("create staged parent dir for %q: %w", pf.File, err)
		}
		if err := os.WriteFile(dst, data, 0600); err != nil {
			return fmt.Errorf("stage replay file %q: %w", pf.File, err)
		}
	}

	tmpPlan := filepath.Join(tmpDir, "replay.json")
	args := []string{"--plan-out", tmpPlan}
	if len(expected.Args) > 0 {
		args = append(args, "--")
		args = append(args, expected.Args...)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, execBin, args...)
	cmd.Dir = replayWorkDir
	cmd.Env = minimalReplayEnv(tmpDir)
	outBuf := &limitedBuffer{max: maxReplayOutputBytes}
	cmd.Stdout = outBuf
	cmd.Stderr = outBuf
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("execute %s: %w: %s", binPath, err, outBuf.String())
	}
	raw, err := os.ReadFile(tmpPlan)
	if err != nil {
		return fmt.Errorf("read replayed plan: %w", err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return fmt.Errorf("parse replayed strict JSON: %w", err)
	}
	actual, err := decodePlan(root)
	if err != nil {
		return fmt.Errorf("decode replayed plan: %w", err)
	}
	if actual.ManifestSHA256 != expected.ManifestSHA256 {
		return fmt.Errorf("manifest_sha256 mismatch (expected %q, replayed %q)", expected.ManifestSHA256, actual.ManifestSHA256)
	}
	if (expected.HasArgs || actual.HasArgs || len(actual.Args) > 0) && !stringSlicesEqual(expected.Args, actual.Args) {
		return fmt.Errorf("args mismatch (expected %v, replayed %v)", expected.Args, actual.Args)
	}
	if len(actual.Files) != len(expected.Files) {
		return fmt.Errorf("file snapshot count mismatch (expected %d, replayed %d)", len(expected.Files), len(actual.Files))
	}
	ef := append([]planFile(nil), expected.Files...)
	af := append([]planFile(nil), actual.Files...)
	sort.Slice(ef, func(i, j int) bool { return ef[i].Schema < ef[j].Schema })
	sort.Slice(af, func(i, j int) bool { return af[i].Schema < af[j].Schema })
	for i := range ef {
		if ef[i].Schema != af[i].Schema || normRelPath(ef[i].File) != normRelPath(af[i].File) || ef[i].SHA256 != af[i].SHA256 {
			return fmt.Errorf("file snapshot mismatch for schema %q", ef[i].Schema)
		}
	}
	if len(actual.Schemas) != len(expected.Schemas) {
		return fmt.Errorf("schema rule count mismatch (expected %d, replayed %d)", len(expected.Schemas), len(actual.Schemas))
	}
	for name, es := range expected.Schemas {
		as, ok := actual.Schemas[name]
		if !ok {
			return fmt.Errorf("replayed plan missing schema %q", name)
		}
		if reason := diffSchemaRule(as, es); reason != "" {
			return fmt.Errorf("schema %q mismatch: %s", name, reason)
		}
	}
	if len(actual.Plan) != len(expected.Plan) {
		return fmt.Errorf("op count mismatch (expected %d, replayed %d)", len(expected.Plan), len(actual.Plan))
	}
	for i := range expected.Plan {
		eo, ao := expected.Plan[i], actual.Plan[i]
		oldMismatch := eo.HasOld != ao.HasOld || (eo.HasOld && rt.CanonicalJSONKey([]byte(eo.OldJSON)) != rt.CanonicalJSONKey([]byte(ao.OldJSON)))
		newMismatch := eo.HasNew != ao.HasNew || (eo.HasNew && rt.CanonicalJSONKey([]byte(eo.NewJSON)) != rt.CanonicalJSONKey([]byte(ao.NewJSON)))
		if eo.Flow != ao.Flow || eo.Schema != ao.Schema || normRelPath(eo.File) != normRelPath(ao.File) ||
			eo.Op != ao.Op || eo.Key != ao.Key || eo.Dynamic != ao.Dynamic ||
			!sortedStringsEqual(eo.Allow, ao.Allow) || !stringSlicesEqual(eo.WitnessRefs, ao.WitnessRefs) ||
			oldMismatch || newMismatch || eo.Origin != ao.Origin {
			return fmt.Errorf("plan[%d] diverged from deterministic replay", i)
		}
	}
	if expected.HasReads || len(actual.Reads) > 0 {
		if !planReadsEqual(expected.Reads, actual.Reads) {
			return fmt.Errorf("reads diverged from deterministic replay (expected %d, replayed %d)", len(expected.Reads), len(actual.Reads))
		}
	}
	if len(actual.Witnesses) != len(expected.Witnesses) {
		return fmt.Errorf("witness count mismatch (expected %d, replayed %d)", len(expected.Witnesses), len(actual.Witnesses))
	}
	for i := range expected.Witnesses {
		if !planWitnessEqual(expected.Witnesses[i], actual.Witnesses[i]) {
			return fmt.Errorf("witness[%d] diverged from deterministic replay", i)
		}
	}
	return nil
}

func stageVerifiedReplayBinary(resolvedBin, binPath, tmpDir, expectedBinSHA string) (string, error) {
	src, err := os.Open(resolvedBin)
	if err != nil {
		return "", fmt.Errorf("hash replay binary %q: %w", binPath, err)
	}
	defer src.Close()
	fi, err := src.Stat()
	if err != nil {
		return "", fmt.Errorf("stat replay binary %q: %w", binPath, err)
	}
	if !fi.Mode().IsRegular() {
		return "", fmt.Errorf("replay binary %q is not a regular file", binPath)
	}
	copyName := "replay-bin"
	if runtime.GOOS == "windows" {
		ext := filepath.Ext(resolvedBin)
		if ext == "" {
			ext = ".exe"
		}
		copyName += ext
	}
	dstPath := filepath.Join(tmpDir, copyName)
	dst, err := os.OpenFile(dstPath, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0700)
	if err != nil {
		return "", fmt.Errorf("stage replay binary copy: %w", err)
	}
	h := sha256.New()
	_, copyErr := io.Copy(dst, io.TeeReader(src, h))
	var syncErr error
	if copyErr == nil {
		syncErr = dst.Sync()
		if errors.Is(syncErr, errors.ErrUnsupported) {
			syncErr = nil
		}
	}
	closeErr := dst.Close()
	if copyErr != nil {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("copy replay binary %q: %w", binPath, copyErr)
	}
	if syncErr != nil {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("sync replay binary copy: %w", syncErr)
	}
	if closeErr != nil {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("close replay binary copy: %w", closeErr)
	}
	actualSHA := hex.EncodeToString(h.Sum(nil))
	if actualSHA != expectedBinSHA {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("replay binary sha256 mismatch: expected %s, got %s", expectedBinSHA, actualSHA)
	}
	if runtime.GOOS != "windows" {
		if err := os.Chmod(dstPath, 0500); err != nil {
			_ = os.Remove(dstPath)
			return "", fmt.Errorf("chmod replay binary copy: %w", err)
		}
	}
	return dstPath, nil
}

func stringMapsEqual(a, b map[string]string) bool {
	if len(a) != len(b) {
		return false
	}
	for k, av := range a {
		bv, ok := b[k]
		if !ok || av != bv {
			return false
		}
	}
	return true
}

func planReadsEqual(a, b []rt.PlanRead) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Schema != b[i].Schema || normRelPath(a[i].File) != normRelPath(b[i].File) ||
			a[i].Key != b[i].Key || a[i].Missing != b[i].Missing || a[i].Value != b[i].Value {
			return false
		}
	}
	return true
}

func planWitnessEqual(a, b rt.PlanWitness) bool {
	return a.ID == b.ID &&
		a.Tag == b.Tag &&
		a.BoundKey == b.BoundKey &&
		a.Flow == b.Flow &&
		a.Proves == b.Proves &&
		a.Consumed == b.Consumed &&
		a.Scope == b.Scope &&
		stringMapsEqual(a.FileSHA256, b.FileSHA256) &&
		stringMapsEqual(a.Reads, b.Reads)
}

func minimalReplayEnv(tmpDir string) []string {
	var allow, fixed []string
	if runtime.GOOS == "windows" {
		allow = []string{"PATH", "SYSTEMROOT", "WINDIR", "COMSPEC", "PATHEXT"}
		fixed = []string{
			"TEMP=" + tmpDir,
			"TMP=" + tmpDir,
			"TZ=UTC",
		}
	} else {
		allow = []string{"PATH"}
		fixed = []string{
			"TMPDIR=" + tmpDir,
			"HOME=" + tmpDir,
			"TZ=UTC",
			"LC_ALL=C",
		}
	}
	env := make([]string, 0, len(allow)+len(fixed))
	for _, key := range allow {
		if val, ok := os.LookupEnv(key); ok {
			env = append(env, key+"="+val)
		}
	}
	env = append(env, fixed...)
	return env
}
