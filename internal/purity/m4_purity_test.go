package purity

import (
	"path/filepath"
	"testing"
)

func TestM4HeaderHashDepFilesGlobalsIsolatedMutAndImpact(t *testing.T) {
	root := t.TempDir()

	hdrHash := writeFile(t, filepath.Join(root, "dep", "defs.h"), "#define MAGIC 1\n")
	writeFile(t, filepath.Join(root, "dep", "dep.go"), `package dep

var ExportedErr = "boom"
var privTable = [2]int{7, 11}

func AsmBlocker(x int) int
func SecondaryBlocker(x int) int
func ReadPriv(i int) int { return privTable[i] }
func ReadExported() string { return ExportedErr }
func FillInPlace(buf []byte, v byte) { buf[0] = v }
func FillAndReturnAlias(buf []byte, v byte) []byte {
	buf[0] = v
	return buf
}
`)
	writeFile(t, filepath.Join(root, "top", "top.go"), `package top

import "dep"

func UsePriv(i int) int { return dep.ReadPriv(i) }
func UseExported() string { return dep.ReadExported() }
func ForwardMut(b []byte) { dep.FillInPlace(b, 3) }
func FreshLocalMut() byte {
	buf := make([]byte, 2)
	dep.FillInPlace(buf, 5)
	return buf[0]
}
func AliasMut(b []byte) []byte { return dep.FillAndReturnAlias(b, 9) }
func BlockedA(x int) int { return dep.AsmBlocker(x) }
func BlockedB(x int) int { return dep.AsmBlocker(x) + 1 }
func BlockedBoth(x int) int { return dep.AsmBlocker(x) + dep.SecondaryBlocker(x) }
`)

	lf, err := Scan([]string{"top"}, Options{
		SrcDir:    root,
		GoVersion: "go1.27.5",
		GOOS:      "linux",
		GOARCH:    "amd64",
	})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}

	// 1. Transitive dep files include .h header digest.
	depHashes, ok := lf.DepFiles["dep"]
	if !ok {
		t.Fatalf("expected dep in dep_files, got %+v", lf.DepFiles)
	}
	if depHashes["defs.h"] != hdrHash {
		t.Fatalf("expected defs.h sha256 %s, got %q", hdrHash, depHashes["defs.h"])
	}

	syms := lf.Packages["top"].Symbols
	// 2. Unexported post-init immutable global allowed; exported global rejected.
	if s := syms["UsePriv"]; s == nil || s.Status != PurePartial {
		t.Fatalf("UsePriv: expected PURE_PARTIAL, got %+v", s)
	}
	if s := syms["UseExported"]; s == nil || s.Status != Impure {
		t.Fatalf("UseExported: expected IMPURE (exported package global), got %+v", s)
	}
	// 3. PURE_ISOLATED_MUT vs fresh local vs aliasing return.
	if s := syms["ForwardMut"]; s == nil || s.Status != PureIsolatedMut || len(s.ReadOnlyParams) != 1 || s.ReadOnlyParams[0] {
		t.Fatalf("ForwardMut: expected PURE_ISOLATED_MUT [false], got %+v", s)
	}
	if s := syms["FreshLocalMut"]; s == nil || s.Status != PurePartial {
		t.Fatalf("FreshLocalMut: expected PURE_PARTIAL, got %+v", s)
	}
	if s := syms["AliasMut"]; s == nil || s.Status != Impure {
		t.Fatalf("AliasMut: expected IMPURE when returning alias to mutated param, got %+v", s)
	}
	// 4. Blocker impact ranking puts dep.AsmBlocker first (sole=2, blocked=3).
	if len(lf.BlockerImpact) == 0 {
		t.Fatalf("expected non-empty BlockerImpact")
	}
	topBlocker := lf.BlockerImpact[0]
	if topBlocker.Blocker != "dep.AsmBlocker" || topBlocker.SoleBlockerCount != 2 || topBlocker.BlockedCount != 3 {
		t.Fatalf("unexpected top blocker impact: %+v (all=%+v)", topBlocker, lf.BlockerImpact)
	}
}
