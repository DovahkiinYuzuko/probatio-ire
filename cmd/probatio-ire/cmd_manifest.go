package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
	"sort"
	"strings"
)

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
		fmt.Fprintln(os.Stderr, "usage: probatio-ire manifest [--format json|text|mermaid|policy|dag|dag-json|tools-schema] [--baseline-manifest <manifest.json>] [--binary <bin>] [--binary-sha256 <hex>] [--require-tag <TagA,TagB>]... [--json] <path>")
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
	m, bds := driver.CheckBaselineManifestBuild(cp, baselineManifest)
	if len(bds) > 0 {
		emitDiagnostics(bds, asJSON)
		return 1
	}
	if m == nil {
		m = manifest.Build(cp)
	}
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
