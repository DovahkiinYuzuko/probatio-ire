package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"

	"probatio-ire/internal/diagnose"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/prove"
	"probatio-ire/internal/witness"
)

func cmdAgentTools(args []string) int {
	asJSON := false
	checkCall := ""
	var held []string
	var bindings []manifest.BoundTagInput
	var pos []string

	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--held" || strings.HasPrefix(a, "--held="):
			val, next, ok := readFlagValue(args, i, "--held")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire agent-tools: missing value for --held")
				return 2
			}
			i = next
			for _, part := range strings.Split(val, ",") {
				if t := strings.TrimSpace(part); t != "" {
					held = append(held, t)
				}
			}
		case a == "--bind" || strings.HasPrefix(a, "--bind="):
			val, next, ok := readFlagValue(args, i, "--bind")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire agent-tools: missing value for --bind")
				return 2
			}
			i = next
			b, err := parseBoundTagFlag(val)
			if err != nil {
				fmt.Fprintf(os.Stderr, "probatio-ire agent-tools: invalid --bind %q: %v\n", val, err)
				return 2
			}
			bindings = append(bindings, b)
		case a == "--check-call" || strings.HasPrefix(a, "--check-call="):
			val, next, ok := readFlagValue(args, i, "--check-call")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire agent-tools: missing value for --check-call")
				return 2
			}
			i = next
			checkCall = strings.TrimSpace(val)
		case a == "-h" || a == "--help":
			fmt.Fprintln(os.Stdout, "usage: probatio-ire agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] <path>")
			return 0
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire agent-tools: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] <path>")
		return 2
	}

	cp, ds := driver.Check(pos[0])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}
	m := manifest.Build(cp)

	if checkCall != "" {
		allowed, tool, blocked, err := manifest.CheckAgentCall(m, cp, checkCall, held, bindings)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire agent-tools: %v\n", err)
			return 2
		}
		if asJSON {
			payload := struct {
				Allowed bool                       `json:"allowed"`
				Flow    string                     `json:"flow"`
				Tool    *manifest.ToolSchemaEntry  `json:"tool,omitempty"`
				Blocked *manifest.BlockedToolEntry `json:"blocked,omitempty"`
			}{
				Allowed: allowed,
				Flow:    checkCall,
				Tool:    tool,
				Blocked: blocked,
			}
			enc := json.NewEncoder(os.Stdout)
			enc.SetEscapeHTML(false)
			enc.SetIndent("", "  ")
			_ = enc.Encode(payload)
		} else if allowed {
			fmt.Fprintf(os.Stdout, "ALLOWED %s\n", checkCall)
		} else {
			fmt.Fprintf(os.Stdout, "BLOCKED %s: %s\n", checkCall, blocked.Reason)
			if len(blocked.MissingTags) > 0 {
				fmt.Fprintf(os.Stdout, "  missing tags: %s\n", strings.Join(blocked.MissingTags, ", "))
			}
			if blocked.Reachable && len(blocked.ShortestPath) > 0 {
				steps := make([]string, 0, len(blocked.ShortestPath))
				for _, s := range blocked.ShortestPath {
					steps = append(steps, s.Flow)
				}
				fmt.Fprintf(os.Stdout, "  next steps: %s -> %s\n", strings.Join(steps, " -> "), checkCall)
			} else if blocked.Note != "" {
				fmt.Fprintf(os.Stdout, "  note: %s\n", blocked.Note)
			}
		}
		if allowed {
			return 0
		}
		return 1
	}

	doc := manifest.ProjectAgentTools(m, cp, held, bindings)
	if asJSON {
		b, err := manifest.FormatAgentProjectionJSON(doc)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire agent-tools: %v\n", err)
			return 1
		}
		_, _ = os.Stdout.Write(b)
		return 0
	}
	fmt.Print(manifest.FormatAgentProjectionText(doc))
	return 0
}

func parseBoundTagFlag(raw string) (manifest.BoundTagInput, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return manifest.BoundTagInput{}, fmt.Errorf("empty tag binding")
	}
	open := strings.IndexByte(s, '(')
	if open < 0 {
		return manifest.BoundTagInput{Tag: s}, nil
	}
	if !strings.HasSuffix(s, ")") || open == 0 {
		return manifest.BoundTagInput{}, fmt.Errorf("expected Tag(k=v,...)")
	}
	tagName := strings.TrimSpace(s[:open])
	if tagName == "" {
		return manifest.BoundTagInput{}, fmt.Errorf("missing tag name before '('")
	}
	inner := strings.TrimSpace(s[open+1 : len(s)-1])
	vals := make(map[string]string)
	if inner == "" {
		return manifest.BoundTagInput{Tag: tagName, Values: vals}, nil
	}
	parts, err := splitCommaRespectingQuotes(inner)
	if err != nil {
		return manifest.BoundTagInput{}, err
	}
	for _, part := range parts {
		k, v, ok := strings.Cut(part, "=")
		if !ok {
			return manifest.BoundTagInput{}, fmt.Errorf("expected k=v entry, got %q", part)
		}
		k = strings.TrimSpace(k)
		v = strings.TrimSpace(v)
		if k == "" {
			return manifest.BoundTagInput{}, fmt.Errorf("empty key in %q", part)
		}
		if len(v) >= 2 && ((v[0] == '"' && v[len(v)-1] == '"') || (v[0] == '\'' && v[len(v)-1] == '\'')) {
			if v[0] == '"' {
				if uq, err := strconv.Unquote(v); err == nil {
					v = uq
				} else {
					v = v[1 : len(v)-1]
				}
			} else {
				v = v[1 : len(v)-1]
			}
		}
		vals[k] = v
	}
	return manifest.BoundTagInput{Tag: tagName, Values: vals}, nil
}

func splitCommaRespectingQuotes(s string) ([]string, error) {
	var out []string
	var cur strings.Builder
	var quote byte
	escaped := false
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if escaped {
			cur.WriteByte(ch)
			escaped = false
			continue
		}
		if quote != 0 {
			if ch == '\\' && quote == '"' {
				cur.WriteByte(ch)
				escaped = true
				continue
			}
			if ch == quote {
				quote = 0
			}
			cur.WriteByte(ch)
			continue
		}
		switch ch {
		case '"', '\'':
			quote = ch
			cur.WriteByte(ch)
		case ',':
			out = append(out, strings.TrimSpace(cur.String()))
			cur.Reset()
		default:
			cur.WriteByte(ch)
		}
	}
	if quote != 0 {
		return nil, fmt.Errorf("unclosed quote in %q", s)
	}
	if tail := strings.TrimSpace(cur.String()); tail != "" {
		out = append(out, tail)
	}
	return out, nil
}

func cmdAuditGaps(args []string) int {
	asJSON := false
	failOnHigh := false
	var opts prove.AuditGapsOptions
	var pos []string

	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--fail-on-high":
			failOnHigh = true
		case a == "--solver" || strings.HasPrefix(a, "--solver="):
			val, next, ok := readFlagValue(args, i, "--solver")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire audit-gaps: missing value for --solver")
				return 2
			}
			i = next
			opts.Solver = strings.TrimSpace(val)
		case a == "--timeout" || strings.HasPrefix(a, "--timeout="):
			val, next, ok := readFlagValue(args, i, "--timeout")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire audit-gaps: missing value for --timeout")
				return 2
			}
			i = next
			d, err := time.ParseDuration(strings.TrimSpace(val))
			if err != nil || d <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire audit-gaps: invalid --timeout %q\n", val)
				return 2
			}
			opts.Timeout = d
		case a == "--max-boundary" || strings.HasPrefix(a, "--max-boundary="):
			val, next, ok := readFlagValue(args, i, "--max-boundary")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire audit-gaps: missing value for --max-boundary")
				return 2
			}
			i = next
			n, err := strconv.Atoi(strings.TrimSpace(val))
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire audit-gaps: invalid --max-boundary %q\n", val)
				return 2
			}
			opts.MaxBoundaryPerType = n
		case a == "-h" || a == "--help":
			fmt.Fprintln(os.Stdout, "usage: probatio-ire audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] <path>")
			return 0
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire audit-gaps: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] <path>")
		return 2
	}

	cp, ds := driver.Check(pos[0])
	if len(ds) > 0 {
		emitDiagnostics(ds, asJSON)
		return 1
	}

	rep := prove.RunAuditGaps(context.Background(), pos[0], cp, opts)
	if asJSON {
		out, err := prove.FormatAuditGapsJSON(rep)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire audit-gaps: %v\n", err)
			return 1
		}
		fmt.Print(out)
	} else {
		fmt.Print(prove.FormatAuditGapsText(rep))
	}
	if failOnHigh && rep.Summary.High > 0 {
		return 1
	}
	return 0
}

func cmdDiagnose(args []string) int {
	asJSON := false
	opts := diagnose.Options{
		MaxSteps:       prove.DefaultMaxSteps,
		MaxStates:      prove.DefaultMaxStates,
		FailOnHighGaps: true,
	}
	var pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--no-fail-on-high":
			opts.FailOnHighGaps = false
		case a == "--baseline" || strings.HasPrefix(a, "--baseline=") || a == "--baseline-manifest" || strings.HasPrefix(a, "--baseline-manifest="):
			name := "--baseline"
			if strings.HasPrefix(a, "--baseline-manifest") {
				name = "--baseline-manifest"
			}
			val, next, ok := readFlagValue(args, i, name)
			if !ok {
				fmt.Fprintf(os.Stderr, "probatio-ire diagnose: missing value for %s\n", name)
				return 2
			}
			i = next
			opts.BaselineManifest = strings.TrimSpace(val)
		case a == "--solver" || strings.HasPrefix(a, "--solver="):
			val, next, ok := readFlagValue(args, i, "--solver")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire diagnose: missing value for --solver")
				return 2
			}
			i = next
			opts.Solver = strings.TrimSpace(val)
		case a == "--timeout" || strings.HasPrefix(a, "--timeout="):
			val, next, ok := readFlagValue(args, i, "--timeout")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire diagnose: missing value for --timeout")
				return 2
			}
			i = next
			d, err := time.ParseDuration(strings.TrimSpace(val))
			if err != nil || d <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire diagnose: invalid --timeout %q\n", val)
				return 2
			}
			opts.Timeout = d
		case a == "--max-steps" || strings.HasPrefix(a, "--max-steps="):
			val, next, ok := readFlagValue(args, i, "--max-steps")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire diagnose: missing value for --max-steps")
				return 2
			}
			i = next
			n, err := strconv.Atoi(strings.TrimSpace(val))
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire diagnose: invalid --max-steps %q\n", val)
				return 2
			}
			opts.MaxSteps = n
		case a == "--max-states" || strings.HasPrefix(a, "--max-states="):
			val, next, ok := readFlagValue(args, i, "--max-states")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire diagnose: missing value for --max-states")
				return 2
			}
			i = next
			n, err := strconv.Atoi(strings.TrimSpace(val))
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire diagnose: invalid --max-states %q\n", val)
				return 2
			}
			opts.MaxStates = n
		case a == "--max-boundary" || strings.HasPrefix(a, "--max-boundary="):
			val, next, ok := readFlagValue(args, i, "--max-boundary")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire diagnose: missing value for --max-boundary")
				return 2
			}
			i = next
			n, err := strconv.Atoi(strings.TrimSpace(val))
			if err != nil || n <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire diagnose: invalid --max-boundary %q\n", val)
				return 2
			}
			opts.MaxBoundaryPerType = n
		case a == "-h" || a == "--help":
			fmt.Fprintln(os.Stdout, "usage: probatio-ire diagnose [--baseline <manifest.json>] [--solver <bin>] [--timeout <dur>] [--max-steps <N>] [--max-states <N>] [--max-boundary <N>] [--no-fail-on-high] [--json] <path>")
			return 0
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire diagnose: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if len(pos) != 1 {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire diagnose [--baseline <manifest.json>] [--solver <bin>] [--timeout <dur>] [--max-steps <N>] [--max-states <N>] [--max-boundary <N>] [--no-fail-on-high] [--json] <path>")
		return 2
	}

	rep, err := diagnose.Run(context.Background(), pos[0], opts)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire diagnose: %v\n", err)
		return 1
	}
	if asJSON {
		out, err := diagnose.FormatJSON(rep)
		if err != nil {
			fmt.Fprintf(os.Stderr, "probatio-ire diagnose: %v\n", err)
			return 1
		}
		_, _ = os.Stdout.Write(out)
	} else {
		fmt.Print(diagnose.FormatText(rep))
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

func cmdWitness(args []string) int {
	if len(args) == 0 || args[0] == "-h" || args[0] == "--help" {
		printWitnessUsage(os.Stdout)
		if len(args) == 0 {
			return 2
		}
		return 0
	}
	switch args[0] {
	case "keygen":
		return cmdWitnessKeygen(args[1:])
	case "mint":
		return cmdWitnessMint(args[1:])
	case "verify":
		return cmdWitnessVerify(args[1:])
	default:
		fmt.Fprintf(os.Stderr, "probatio-ire witness: unknown subcommand %q\n", args[0])
		printWitnessUsage(os.Stderr)
		return 2
	}
}

func printWitnessUsage(w *os.File) {
	fmt.Fprintln(w, `Usage:
  probatio-ire witness keygen --priv-out <file> --pub-out <file> [--json]
  probatio-ire witness mint --key <priv> --tag <Name> [--bound <val>] [--issuer <who>] [--ttl <dur>] [--consumes] [--dir <base>] [--file <rel>]... [--read-file <Schema=rel>]... [--read <Schema.key=json>]... [--proves <expr>] --out <ticket.witness.json> [--json]
  probatio-ire witness verify --pub <pub> [--dir <base>] [--ledger <file>] [--consume] [--expect-tag <Name>] [--expect-bound <Key>] [--json] <ticket.witness.json>`)
}

func cmdWitnessKeygen(args []string) int {
	var privOut, pubOut string
	asJSON := false
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--priv-out" || strings.HasPrefix(a, "--priv-out="):
			val, next, ok := readFlagValue(args, i, "--priv-out")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness keygen: missing value for --priv-out")
				return 2
			}
			i = next
			privOut = val
		case a == "--pub-out" || strings.HasPrefix(a, "--pub-out="):
			val, next, ok := readFlagValue(args, i, "--pub-out")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness keygen: missing value for --pub-out")
				return 2
			}
			i = next
			pubOut = val
		default:
			fmt.Fprintf(os.Stderr, "probatio-ire witness keygen: unexpected argument %q\n", a)
			return 2
		}
	}
	if privOut == "" || pubOut == "" {
		fmt.Fprintln(os.Stderr, "usage: probatio-ire witness keygen --priv-out <file> --pub-out <file> [--json]")
		return 2
	}
	priv, pub, err := witness.GenerateKeypair()
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness keygen: %v\n", err)
		return 1
	}
	if err := witness.SavePrivateKey(privOut, priv); err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness keygen: %v\n", err)
		return 1
	}
	if err := witness.SavePublicKey(pubOut, pub); err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness keygen: %v\n", err)
		return 1
	}
	if asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(map[string]string{
			"algorithm": witness.Algorithm,
			"key_id":    pub.KeyID,
			"priv_out":  privOut,
			"pub_out":   pubOut,
		})
	} else {
		fmt.Fprintf(os.Stdout, "generated ed25519 keypair (key_id=%s)\n  private: %s\n  public:  %s\n", pub.KeyID, privOut, pubOut)
	}
	return 0
}

func cmdWitnessMint(args []string) int {
	var keyPath, outPath string
	asJSON := false
	req := witness.MintRequest{
		ReadFiles: make(map[string]string),
		Reads:     make(map[string]string),
	}
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--consumes":
			req.Consumes = true
		case a == "--key" || strings.HasPrefix(a, "--key="):
			val, next, ok := readFlagValue(args, i, "--key")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --key")
				return 2
			}
			i = next
			keyPath = val
		case a == "--tag" || strings.HasPrefix(a, "--tag="):
			val, next, ok := readFlagValue(args, i, "--tag")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --tag")
				return 2
			}
			i = next
			req.Tag = val
		case a == "--bound" || strings.HasPrefix(a, "--bound="):
			val, next, ok := readFlagValue(args, i, "--bound")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --bound")
				return 2
			}
			i = next
			req.BoundKey = val
		case a == "--issuer" || strings.HasPrefix(a, "--issuer="):
			val, next, ok := readFlagValue(args, i, "--issuer")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --issuer")
				return 2
			}
			i = next
			req.Issuer = val
		case a == "--ttl" || strings.HasPrefix(a, "--ttl="):
			val, next, ok := readFlagValue(args, i, "--ttl")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --ttl")
				return 2
			}
			i = next
			d, err := time.ParseDuration(strings.TrimSpace(val))
			if err != nil || d <= 0 {
				fmt.Fprintf(os.Stderr, "probatio-ire witness mint: invalid --ttl %q\n", val)
				return 2
			}
			req.TTL = d
		case a == "--dir" || strings.HasPrefix(a, "--dir="):
			val, next, ok := readFlagValue(args, i, "--dir")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --dir")
				return 2
			}
			i = next
			req.BaseDir = val
		case a == "--file" || strings.HasPrefix(a, "--file="):
			val, next, ok := readFlagValue(args, i, "--file")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --file")
				return 2
			}
			i = next
			req.Files = append(req.Files, val)
		case a == "--read-file" || strings.HasPrefix(a, "--read-file="):
			val, next, ok := readFlagValue(args, i, "--read-file")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --read-file")
				return 2
			}
			i = next
			k, v, ok := strings.Cut(val, "=")
			if !ok || strings.TrimSpace(k) == "" || strings.TrimSpace(v) == "" {
				fmt.Fprintf(os.Stderr, "probatio-ire witness mint: --read-file expects Schema=relpath, got %q\n", val)
				return 2
			}
			req.ReadFiles[strings.TrimSpace(k)] = strings.TrimSpace(v)
		case a == "--read" || strings.HasPrefix(a, "--read="):
			val, next, ok := readFlagValue(args, i, "--read")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --read")
				return 2
			}
			i = next
			k, v, ok := strings.Cut(val, "=")
			if !ok || strings.TrimSpace(k) == "" || strings.TrimSpace(v) == "" {
				fmt.Fprintf(os.Stderr, "probatio-ire witness mint: --read expects Schema.key=json, got %q\n", val)
				return 2
			}
			req.Reads[strings.TrimSpace(k)] = strings.TrimSpace(v)
		case a == "--proves" || strings.HasPrefix(a, "--proves="):
			val, next, ok := readFlagValue(args, i, "--proves")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --proves")
				return 2
			}
			i = next
			req.Proves = val
		case a == "--out" || strings.HasPrefix(a, "--out="):
			val, next, ok := readFlagValue(args, i, "--out")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness mint: missing value for --out")
				return 2
			}
			i = next
			outPath = val
		default:
			fmt.Fprintf(os.Stderr, "probatio-ire witness mint: unexpected argument %q\n", a)
			return 2
		}
	}
	if keyPath == "" || strings.TrimSpace(req.Tag) == "" || outPath == "" {
		printWitnessUsage(os.Stderr)
		return 2
	}
	if req.BaseDir == "" && (len(req.Files) > 0 || len(req.ReadFiles) > 0) {
		req.BaseDir = "."
	}
	if len(req.ReadFiles) == 0 {
		req.ReadFiles = nil
	}
	if len(req.Reads) == 0 {
		req.Reads = nil
	}
	priv, _, err := witness.LoadPrivateKey(keyPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness mint: %v\n", err)
		return 1
	}
	ticket, err := witness.MintTicket(priv, req)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness mint: %v\n", err)
		return 1
	}
	if err := witness.SaveTicket(outPath, ticket); err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness mint: %v\n", err)
		return 1
	}
	if asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(ticket)
	} else {
		fmt.Fprintf(os.Stdout, "minted witness ticket %s (tag=%s, issuer=%s) -> %s\n", ticket.TicketID, ticket.Tag, ticket.Issuer, outPath)
	}
	return 0
}

func cmdWitnessVerify(args []string) int {
	var pubPath string
	var opts witness.VerifyOptions
	asJSON := false
	var pos []string

	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--json":
			asJSON = true
		case a == "--consume":
			opts.Consume = true
		case a == "--pub" || strings.HasPrefix(a, "--pub="):
			val, next, ok := readFlagValue(args, i, "--pub")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness verify: missing value for --pub")
				return 2
			}
			i = next
			pubPath = val
		case a == "--dir" || strings.HasPrefix(a, "--dir="):
			val, next, ok := readFlagValue(args, i, "--dir")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness verify: missing value for --dir")
				return 2
			}
			i = next
			opts.BaseDir = val
		case a == "--ledger" || strings.HasPrefix(a, "--ledger="):
			val, next, ok := readFlagValue(args, i, "--ledger")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness verify: missing value for --ledger")
				return 2
			}
			i = next
			opts.LedgerPath = val
		case a == "--expect-tag" || strings.HasPrefix(a, "--expect-tag="):
			val, next, ok := readFlagValue(args, i, "--expect-tag")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness verify: missing value for --expect-tag")
				return 2
			}
			i = next
			opts.ExpectTag = val
		case a == "--expect-bound" || strings.HasPrefix(a, "--expect-bound="):
			val, next, ok := readFlagValue(args, i, "--expect-bound")
			if !ok {
				fmt.Fprintln(os.Stderr, "probatio-ire witness verify: missing value for --expect-bound")
				return 2
			}
			i = next
			opts.ExpectBoundKey = val
		case strings.HasPrefix(a, "-"):
			fmt.Fprintf(os.Stderr, "probatio-ire witness verify: unknown flag %q\n", a)
			return 2
		default:
			pos = append(pos, a)
		}
	}
	if pubPath == "" || len(pos) != 1 {
		printWitnessUsage(os.Stderr)
		return 2
	}
	pub, _, err := witness.LoadPublicKey(pubPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness verify: %v\n", err)
		return 1
	}
	ticket, err := witness.LoadTicket(pos[0])
	if err != nil {
		fmt.Fprintf(os.Stderr, "probatio-ire witness verify: %v\n", err)
		return 1
	}
	if opts.BaseDir == "" && (len(ticket.Files) > 0 || len(ticket.ReadFiles) > 0) {
		opts.BaseDir = "."
	}
	res := witness.VerifyTicket(pub, ticket, opts)
	if asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		_ = enc.Encode(res)
	} else if res.OK {
		extra := ""
		if res.ConsumedNow {
			extra = ", consumed"
		}
		fmt.Fprintf(os.Stdout, "VALID witness %s (tag=%s, issuer=%s, files=%d, reads=%d%s)\n",
			res.TicketID, res.Tag, res.Issuer, res.FilesChecked, res.ReadsChecked, extra)
	} else {
		fmt.Fprintf(os.Stdout, "INVALID witness %s: %s\n", res.TicketID, strings.Join(res.Errors, "; "))
	}
	if res.OK {
		return 0
	}
	return 1
}

func readFlagValue(args []string, idx int, name string) (string, int, bool) {
	prefix := name + "="
	if strings.HasPrefix(args[idx], prefix) {
		return strings.TrimPrefix(args[idx], prefix), idx, true
	}
	if idx+1 >= len(args) {
		return "", idx, false
	}
	return args[idx+1], idx + 1, true
}
