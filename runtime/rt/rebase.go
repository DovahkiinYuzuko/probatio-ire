package rt

import (
	"fmt"
	"path"
	"sort"
	"strings"
)

// KeyRef identifies a key (or wildcard pattern "*" / "") within a schema and file,
// annotated with its provenance ("write", "read", "witness_read", "witness_scope",
// "witness_file", "op_old") for conflict diagnostics.
type KeyRef struct {
	Schema string
	File   string
	Key    string
	Source string
}

// KeyConflict describes a key-granularity overlap between a prior plan's write-set
// and a subsequent plan's read-set or write-set.
type KeyConflict struct {
	Kind       string // "write-write", "write-read", "write-witness", "write-opaque-witness"
	Prior      KeyRef
	Subsequent KeyRef
}

func (c KeyConflict) String() string {
	pk := c.Prior.Key
	if pk == "" {
		pk = "*"
	}
	sk := c.Subsequent.Key
	if sk == "" {
		sk = "*"
	}
	pLabel := c.Prior.Schema + "." + pk
	if c.Prior.Schema == "" {
		pLabel = c.Prior.File + ":" + pk
	}
	sLabel := c.Subsequent.Schema + "." + sk
	if c.Subsequent.Schema == "" {
		sLabel = c.Subsequent.File + ":" + sk
	}
	if c.Subsequent.Source != "" {
		return fmt.Sprintf("%s conflict: prior write %s overlaps subsequent %s (%s)", c.Kind, pLabel, sLabel, c.Subsequent.Source)
	}
	return fmt.Sprintf("%s conflict: prior write %s overlaps subsequent %s", c.Kind, pLabel, sLabel)
}

func normPlanPath(p string) string {
	if p == "" {
		return ""
	}
	return path.Clean(strings.ReplaceAll(p, "\\", "/"))
}

// KeyRefOverlaps reports whether two key references target the same schema or
// normalized file path and have overlapping key patterns (exact, prefix, or wildcard).
func KeyRefOverlaps(a, b KeyRef) bool {
	sameTarget := false
	if a.Schema != "" && b.Schema != "" && a.Schema == b.Schema {
		sameTarget = true
	} else {
		fa := normPlanPath(a.File)
		fb := normPlanPath(b.File)
		if fa != "" && fb != "" && fa == fb {
			sameTarget = true
		}
	}
	if !sameTarget {
		return false
	}
	return KeyPatternsOverlap(a.Key, b.Key)
}

func conflictKindForRead(source string) string {
	switch source {
	case "witness_file":
		return "write-opaque-witness"
	case "witness_read", "witness_scope":
		return "write-witness"
	default:
		return "write-read"
	}
}

// CheckPlanDisjoint checks whether priorWrites is strictly disjoint from
// subsequentReads union subsequentWrites at key granularity (using KeyPatternsOverlap).
// Returns a deterministic, deduplicated slice of conflicts; empty means disjoint.
func CheckPlanDisjoint(priorWrites, subsequentReads, subsequentWrites []KeyRef) []KeyConflict {
	seen := make(map[string]bool)
	var conflicts []KeyConflict
	add := func(kind string, prior, sub KeyRef) {
		sig := kind + "\x00" + prior.Schema + "\x00" + normPlanPath(prior.File) + "\x00" + prior.Key + "\x00" +
			sub.Schema + "\x00" + normPlanPath(sub.File) + "\x00" + sub.Key + "\x00" + sub.Source
		if seen[sig] {
			return
		}
		seen[sig] = true
		conflicts = append(conflicts, KeyConflict{
			Kind:       kind,
			Prior:      prior,
			Subsequent: sub,
		})
	}
	for _, pw := range priorWrites {
		for _, sw := range subsequentWrites {
			if KeyRefOverlaps(pw, sw) {
				add("write-write", pw, sw)
			}
		}
		for _, sr := range subsequentReads {
			if KeyRefOverlaps(pw, sr) {
				add(conflictKindForRead(sr.Source), pw, sr)
			}
		}
	}
	sort.Slice(conflicts, func(i, j int) bool {
		return conflicts[i].String() < conflicts[j].String()
	})
	return conflicts
}
