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

type keyBucket struct {
	all         []int
	wildcards   []int
	exact       map[string][]int
	descendants map[string][]int
}

func (b *keyBucket) add(idx int, key string) {
	b.all = append(b.all, idx)
	if key == "" || key == "*" {
		b.wildcards = append(b.wildcards, idx)
		return
	}
	if b.exact == nil {
		b.exact = make(map[string][]int)
	}
	b.exact[key] = append(b.exact[key], idx)
	for i := 0; i < len(key); i++ {
		if key[i] == '.' {
			if b.descendants == nil {
				b.descendants = make(map[string][]int)
			}
			pfx := key[:i]
			b.descendants[pfx] = append(b.descendants[pfx], idx)
		}
	}
}

func (b *keyBucket) visitMatches(subKey string, fn func(pwIdx int)) {
	if b == nil {
		return
	}
	if subKey == "" || subKey == "*" {
		for _, idx := range b.all {
			fn(idx)
		}
		return
	}
	for _, idx := range b.wildcards {
		fn(idx)
	}
	if exact := b.exact[subKey]; len(exact) > 0 {
		for _, idx := range exact {
			fn(idx)
		}
	}
	if desc := b.descendants[subKey]; len(desc) > 0 {
		for _, idx := range desc {
			fn(idx)
		}
	}
	for i := 0; i < len(subKey); i++ {
		if subKey[i] == '.' {
			if anc := b.exact[subKey[:i]]; len(anc) > 0 {
				for _, idx := range anc {
					fn(idx)
				}
			}
		}
	}
}

type indexedPriorWrite struct {
	ref      KeyRef
	normFile string
}

// PlanDisjointIndex accelerates repeated key-granularity disjointness checks
// across multi-plan rebases by indexing accumulated prior writes by schema and
// normalized file path and exact/prefix/wildcard key buckets.
type PlanDisjointIndex struct {
	priors   []indexedPriorWrite
	bySchema map[string]*keyBucket
	byFile   map[string]*keyBucket
}

// NewPlanDisjointIndex initializes a bucketed index preloaded with priorWrites.
func NewPlanDisjointIndex(priorWrites []KeyRef) *PlanDisjointIndex {
	idx := &PlanDisjointIndex{}
	idx.AddPriorWrites(priorWrites)
	return idx
}

// AddPriorWrites inserts additional prior write references into the index.
func (idx *PlanDisjointIndex) AddPriorWrites(priorWrites []KeyRef) {
	for _, pw := range priorWrites {
		nf := normPlanPath(pw.File)
		pos := len(idx.priors)
		idx.priors = append(idx.priors, indexedPriorWrite{ref: pw, normFile: nf})
		if pw.Schema != "" {
			if idx.bySchema == nil {
				idx.bySchema = make(map[string]*keyBucket)
			}
			b := idx.bySchema[pw.Schema]
			if b == nil {
				b = &keyBucket{}
				idx.bySchema[pw.Schema] = b
			}
			b.add(pos, pw.Key)
		}
		if nf != "" {
			if idx.byFile == nil {
				idx.byFile = make(map[string]*keyBucket)
			}
			b := idx.byFile[nf]
			if b == nil {
				b = &keyBucket{}
				idx.byFile[nf] = b
			}
			b.add(pos, pw.Key)
		}
	}
}

// Check returns a deterministic, deduplicated slice of conflicts between all
// indexed prior writes and (subsequentReads union subsequentWrites).
func (idx *PlanDisjointIndex) Check(subsequentReads, subsequentWrites []KeyRef) []KeyConflict {
	if len(idx.priors) == 0 || (len(subsequentReads) == 0 && len(subsequentWrites) == 0) {
		return nil
	}
	var seen map[string]bool
	var conflicts []KeyConflict
	add := func(kind string, prior indexedPriorWrite, sub KeyRef, subNormFile string) {
		sig := kind + "\x00" + prior.ref.Schema + "\x00" + prior.normFile + "\x00" + prior.ref.Key + "\x00" +
			sub.Schema + "\x00" + subNormFile + "\x00" + sub.Key + "\x00" + sub.Source
		if seen == nil {
			seen = make(map[string]bool)
		} else if seen[sig] {
			return
		}
		seen[sig] = true
		conflicts = append(conflicts, KeyConflict{
			Kind:       kind,
			Prior:      prior.ref,
			Subsequent: sub,
		})
	}
	checkOne := func(kind string, sub KeyRef) {
		subNormFile := normPlanPath(sub.File)
		if sub.Schema != "" {
			if b := idx.bySchema[sub.Schema]; b != nil {
				b.visitMatches(sub.Key, func(pwIdx int) {
					add(kind, idx.priors[pwIdx], sub, subNormFile)
				})
			}
		}
		if subNormFile != "" {
			if b := idx.byFile[subNormFile]; b != nil {
				b.visitMatches(sub.Key, func(pwIdx int) {
					pw := idx.priors[pwIdx]
					if sub.Schema != "" && pw.ref.Schema == sub.Schema {
						return
					}
					add(kind, pw, sub, subNormFile)
				})
			}
		}
	}
	for _, sw := range subsequentWrites {
		checkOne("write-write", sw)
	}
	for _, sr := range subsequentReads {
		checkOne(conflictKindForRead(sr.Source), sr)
	}
	if len(conflicts) > 1 {
		sort.Slice(conflicts, func(i, j int) bool {
			return conflicts[i].String() < conflicts[j].String()
		})
	}
	return conflicts
}

// CheckPlanDisjoint checks whether priorWrites is strictly disjoint from
// subsequentReads union subsequentWrites at key granularity (using KeyPatternsOverlap).
// Returns a deterministic, deduplicated slice of conflicts; empty means disjoint.
func CheckPlanDisjoint(priorWrites, subsequentReads, subsequentWrites []KeyRef) []KeyConflict {
	if len(priorWrites) == 0 || (len(subsequentReads) == 0 && len(subsequentWrites) == 0) {
		return nil
	}
	idx := NewPlanDisjointIndex(priorWrites)
	return idx.Check(subsequentReads, subsequentWrites)
}
