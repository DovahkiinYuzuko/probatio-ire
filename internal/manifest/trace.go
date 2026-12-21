package manifest

import (
	"fmt"
	"os"
	"probatio-ire/internal/checker"
	"probatio-ire/runtime/rt"
	"sort"
	"strings"
)

// CheckTrace compares a flow-scoped runtime trace event log against
// each flow's individually declared read/write capabilities.
func CheckTrace(cp *checker.CheckedProgram, lockPath string) (*TraceReport, error) {
	data, err := os.ReadFile(lockPath)
	if err != nil {
		return nil, err
	}
	root, err := rt.ParseStrictJSON(data)
	if err != nil {
		return nil, fmt.Errorf("invalid strict trace lock JSON %s: %w", lockPath, err)
	}
	events, err := decodeTrace(root)
	if err != nil {
		return nil, fmt.Errorf("invalid trace lock JSON %s: %w", lockPath, err)
	}

	rep := &TraceReport{
		EventCount:       len(events),
		UnknownFiles:     []string{},
		UnknownFlows:     []string{},
		UndeclaredReads:  []string{},
		UndeclaredWrites: []string{},
		UnusedReads:      []string{},
		UnusedWrites:     []string{},
	}
	unknownFiles := map[string]bool{}
	unknownFlows := map[string]bool{}
	undeclReads := map[string]bool{}
	undeclWrites := map[string]bool{}
	seenReads := map[string]map[string]bool{}
	seenWrites := map[string]map[string]bool{}

	for _, ev := range events {
		sc, okSc := cp.Schemas[ev.Schema]
		if !okSc {
			label := ev.Schema
			if ev.HasFile && ev.File != "" {
				label += " (" + normalizeSchemaPath(ev.File) + ")"
			}
			unknownFiles[label] = true
			continue
		}
		if ev.HasFile && (ev.File == "" || normalizeSchemaPath(ev.File) != normalizeSchemaPath(sc.File)) {
			unknownFiles[fmt.Sprintf("%s: expected %s, got %s", ev.Schema, normalizeSchemaPath(sc.File), normalizeSchemaPath(ev.File))] = true
			continue
		}
		fi, okFn := cp.Funcs[ev.Flow]
		if !okFn || !fi.Decl.IsFlow {
			unknownFlows[ev.Flow] = true
			continue
		}
		full := ev.Schema + "." + ev.Key
		entry := ev.Flow + ": " + full
		switch ev.Operation {
		case "read":
			if seenReads[ev.Flow] == nil {
				seenReads[ev.Flow] = map[string]bool{}
			}
			seenReads[ev.Flow][full] = true
			if !capCovered(fi.Reads, full) {
				undeclReads[entry] = true
			}
		case "write", "delete":
			if seenWrites[ev.Flow] == nil {
				seenWrites[ev.Flow] = map[string]bool{}
			}
			seenWrites[ev.Flow][full] = true
			if !capCovered(fi.Writes, full) {
				undeclWrites[entry] = true
			}
		}
	}

	for _, name := range sortedCopy(cp.FuncOrder) {
		fi := cp.Funcs[name]
		if !fi.Decl.IsFlow {
			continue
		}
		for _, dr := range sortedCopy(fi.Reads) {
			if !anyCoveredBy(seenReads[name], dr) {
				rep.UnusedReads = append(rep.UnusedReads, name+": "+dr)
			}
		}
		for _, dw := range sortedCopy(fi.Writes) {
			if !anyCoveredBy(seenWrites[name], dw) {
				rep.UnusedWrites = append(rep.UnusedWrites, name+": "+dw)
			}
		}
	}

	rep.UnknownFiles = mapKeysSorted(unknownFiles)
	rep.UnknownFlows = mapKeysSorted(unknownFlows)
	rep.UndeclaredReads = mapKeysSorted(undeclReads)
	rep.UndeclaredWrites = mapKeysSorted(undeclWrites)
	sort.Strings(rep.UnusedReads)
	sort.Strings(rep.UnusedWrites)
	rep.OK = len(rep.UnknownFiles) == 0 && len(rep.UnknownFlows) == 0 && len(rep.UndeclaredReads) == 0 && len(rep.UndeclaredWrites) == 0
	return rep, nil
}

func capCovered(declared []string, target string) bool {
	for _, d := range declared {
		if d == target || strings.HasPrefix(target, d+".") {
			return true
		}
	}
	return false
}

func anyCoveredBy(observed map[string]bool, decl string) bool {
	for obs := range observed {
		if obs == decl || strings.HasPrefix(obs, decl+".") {
			return true
		}
	}
	return false
}

func capSchema(c string) string {
	if idx := strings.IndexByte(c, '.'); idx >= 0 {
		return c[:idx]
	}
	return c
}
