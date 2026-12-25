package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"probatio-ire/internal/diag"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/prove"
	"probatio-ire/internal/purity"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/witness"
	"probatio-ire/runtime/rt"
	"strconv"
	"strings"
)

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
		fmt.Fprintln(os.Stderr, "usage: probatio-ire prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--proof-lock-sign-key <priv.json>] [--goal <flow|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>")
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
		manifestSHA, err := manifest.DigestJSON(manifest.Build(cp))
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire prove: compute manifest_sha256: %v\n", err)
			return 1
		}
		pl.ManifestSHA256 = manifestSHA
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
		if err := rt.WriteFileAtomic(proofLockOut, b, 0644); err != nil {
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
