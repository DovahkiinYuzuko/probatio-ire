package rt

import (
	"fmt"
	"sort"
	"strconv"
	"strings"
)

// KeyPatternsOverlap reports whether two dot-path patterns overlap (exact match, prefix, or wildcard).
func KeyPatternsOverlap(pattern, key string) bool {
	if pattern == "" || pattern == "*" || key == "" || key == "*" {
		return true
	}
	return key == pattern || strings.HasPrefix(key, pattern+".") || strings.HasPrefix(pattern, key+".")
}

func (tx *Tx) maxSeqForCap(capSpec string) uint64 {
	schema, pattern, _ := strings.Cut(capSpec, ".")
	prefix := schema + "\x00"
	var maxSeq uint64
	for mk, seq := range tx.mutSeqs {
		if !strings.HasPrefix(mk, prefix) {
			continue
		}
		writtenKey := mk[len(prefix):]
		if KeyPatternsOverlap(pattern, writtenKey) && seq > maxSeq {
			maxSeq = seq
		}
	}
	return maxSeq
}

// ParseTagScope strictly parses a TagScope string ("d=<gen>|<len>:<cap>=<seq>;...")
// and returns (discardGen, map[capSpec]seq, err). Empty or malformed scopes fail closed.
func ParseTagScope(scope string) (uint64, map[string]uint64, error) {
	if !strings.HasPrefix(scope, "d=") {
		return 0, nil, fmt.Errorf("scope %q missing d= prefix", scope)
	}
	rest := scope[2:]
	bar := strings.IndexByte(rest, '|')
	if bar <= 0 {
		return 0, nil, fmt.Errorf("scope %q missing '|' delimiter", scope)
	}
	dgen, err := strconv.ParseUint(rest[:bar], 10, 64)
	if err != nil {
		return 0, nil, fmt.Errorf("scope %q has invalid discard generation: %w", scope, err)
	}
	rest = rest[bar+1:]
	if len(rest) == 0 {
		return 0, nil, fmt.Errorf("scope %q has empty capability list", scope)
	}
	caps := make(map[string]uint64)
	for len(rest) > 0 {
		colon := strings.IndexByte(rest, ':')
		if colon <= 0 {
			return 0, nil, fmt.Errorf("scope %q malformed capability length prefix", scope)
		}
		clen, err := strconv.Atoi(rest[:colon])
		if err != nil || clen <= 0 || clen >= len(rest)-colon-1 {
			return 0, nil, fmt.Errorf("scope %q invalid capability length %q", scope, rest[:colon])
		}
		capSpec := rest[colon+1 : colon+1+clen]
		rest = rest[colon+1+clen:]
		if !strings.HasPrefix(rest, "=") {
			return 0, nil, fmt.Errorf("scope %q missing '=' after %q", scope, capSpec)
		}
		semi := strings.IndexByte(rest, ';')
		if semi <= 1 {
			return 0, nil, fmt.Errorf("scope %q missing ';' after %q", scope, capSpec)
		}
		wantSeq, err := strconv.ParseUint(rest[1:semi], 10, 64)
		if err != nil {
			return 0, nil, fmt.Errorf("scope %q invalid sequence for %q: %w", scope, capSpec, err)
		}
		if _, dup := caps[capSpec]; dup {
			return 0, nil, fmt.Errorf("scope %q contains duplicate capability %q", scope, capSpec)
		}
		caps[capSpec] = wantSeq
		rest = rest[semi+1:]
	}
	return dgen, caps, nil
}

// TagScope snapshots the transaction's mutation generation for the provided
// read capability specs ("Schema.key" or "Schema.*") so minted proof tag
// witnesses can detect overlapping staged writes at runtime.
func (tx *Tx) TagScope(readCaps ...string) string {
	if tx == nil || len(readCaps) == 0 {
		return ""
	}
	sorted := append([]string(nil), readCaps...)
	sort.Strings(sorted)
	var b strings.Builder
	b.WriteString("d=")
	b.WriteString(strconv.FormatUint(tx.discardGen, 10))
	b.WriteByte('|')
	prev := ""
	for i, c := range sorted {
		if i > 0 && c == prev {
			continue
		}
		prev = c
		b.WriteString(strconv.Itoa(len(c)))
		b.WriteByte(':')
		b.WriteString(c)
		b.WriteByte('=')
		b.WriteString(strconv.FormatUint(tx.maxSeqForCap(c), 10))
		b.WriteByte(';')
	}
	return b.String()
}

// CheckTagScope reports whether no overlapping staged writes (or Discard/Commit calls)
// have occurred since scope was produced by TagScope. Malformed scopes (including
// empty-capability scopes like "d=0|") or a nil transaction with a non-empty scope
// fail closed (returning false).
func (tx *Tx) CheckTagScope(scope string) bool {
	if scope == "" {
		return true
	}
	if tx == nil {
		return false
	}
	dgen, caps, err := ParseTagScope(scope)
	if err != nil || dgen != tx.discardGen {
		return false
	}
	for capSpec, wantSeq := range caps {
		if tx.maxSeqForCap(capSpec) != wantSeq {
			return false
		}
	}
	return true
}

func KeyAllowed(allow []string, key string) bool {
	for _, a := range allow {
		if a == "" || key == a || strings.HasPrefix(key, a+".") {
			return true
		}
	}
	return false
}

// SchemaHasDeclaredKey reports whether key matches an explicitly declared field path
// in rule (protecting undeclared verbatim keys even under whole-schema writes).
func SchemaHasDeclaredKey(rule *SchemaRule, key string) bool {
	if rule == nil {
		return true
	}
	for _, f := range rule.Fields {
		if f.Path == key {
			return true
		}
	}
	return false
}

// TagBaseName strips any parameter list suffix (e.g. "Approved(x)" -> "Approved").
func TagBaseName(tag string) string {
	if idx := strings.IndexByte(tag, '('); idx >= 0 {
		return strings.TrimSpace(tag[:idx])
	}
	return strings.TrimSpace(tag)
}
