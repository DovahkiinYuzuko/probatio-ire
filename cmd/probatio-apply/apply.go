package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"probatio-ire/runtime/rt"
	"runtime"
	"sort"
	"strconv"
	"strings"
)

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

	lockIn, pubIn, err := loadProofLockInputs(opts, pol)
	if err != nil {
		return res, err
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
	if err := verifyPlanProofBinding(planPath, doc, pol, lockIn, pubIn); err != nil {
		return res, err
	}
	populateProofResultFields(&res, doc.ProofMeta, pubIn)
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
		if lockIn != nil {
			entries = append(entries, pathCollisionEntry{label: "proof lock", canonPath: lockIn.canonPath, info: lockIn.info})
		}
		if pubIn != nil {
			entries = append(entries, pathCollisionEntry{label: "proof lock public key", canonPath: pubIn.canonPath, info: pubIn.info})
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
		if err := writeRollbackPlanWithBaseAndProofInRoot(rollbackTarget, doc.ManifestSHA256, postFiles, preFiles, postSchemas, revOps, doc.ProofMeta); err != nil {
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
	return encodeRollbackPlanWithBaseAndProof(manifestSHA, files, baseFiles, schemas, ops, nil)
}

func encodeRollbackPlanWithBaseAndProof(manifestSHA string, files, baseFiles []rt.PlanFileSpec, schemas map[string]rt.SchemaRule, ops []rt.PlanOp, proofMeta *rt.PlanProofMeta) ([]byte, error) {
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
		ProofMeta:      proofMeta,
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
	return writeRollbackPlanWithBaseAndProofInRoot(target, manifestSHA, files, baseFiles, schemas, ops, nil)
}

func writeRollbackPlanWithBaseAndProofInRoot(target *preparedOutput, manifestSHA string, files, baseFiles []rt.PlanFileSpec, schemas map[string]rt.SchemaRule, ops []rt.PlanOp, proofMeta *rt.PlanProofMeta) error {
	data, err := encodeRollbackPlanWithBaseAndProof(manifestSHA, files, baseFiles, schemas, ops, proofMeta)
	if err != nil {
		return err
	}
	return writeAtomicInRoot(target.root, target.canonDir, target.baseName, target.display, data, 0600)
}
