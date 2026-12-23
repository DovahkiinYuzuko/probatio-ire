package query_test

import (
	"context"
	"os"
	"path/filepath"
	"testing"

	"probatio-ire/internal/query"
)

func TestIncrementalCheckFunctionGranularityAndInvalidation(t *testing.T) {
	dir := t.TempDir()
	irePath := filepath.Join(dir, "app.ire")

	baseSrc := `
type Limit = int where 1..100

fn helperA(x: int) -> int {
  return x + 1
}

fn callerA(x: int) -> int {
  return helperA(x) + 2
}

fn independentB(x: int) -> int {
  return x * 2
}

fn independentC(x: int) -> int {
  return x - 3
}

entry flow main() -> Unit {
  let _ = callerA(1)
  let _ = independentB(2)
  let _ = independentC(3)
}
`
	if err := os.WriteFile(irePath, []byte(baseSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	eng := query.NewEngine(query.Options{CacheDir: t.TempDir()})

	// 1. Initial check computes all 5 functions.
	cp1, ds1 := eng.IncrementalCheck(irePath)
	if len(ds1) > 0 || cp1 == nil {
		t.Fatalf("initial check failed: %v", ds1)
	}
	st1 := eng.Stats()
	if st1.CheckFuncRecomputed != 5 || st1.CheckFuncReused != 0 {
		t.Fatalf("unexpected initial stats: %+v", st1)
	}

	// 2. Identical check reuses all 5 functions without recomputation.
	cp2, ds2 := eng.IncrementalCheck(irePath)
	if len(ds2) > 0 || cp2 == nil {
		t.Fatalf("second check failed: %v", ds2)
	}
	st2 := eng.Stats()
	if st2.CheckFuncRecomputed != 5 || st2.CheckFuncReused != 5 {
		t.Fatalf("expected 5 reused on unchanged file, got %+v", st2)
	}

	// 3. Modify only independentC -> only independentC and its caller (main) recompute;
	// helperA, callerA, independentB are reused.
	modIndependent := `
type Limit = int where 1..100

fn helperA(x: int) -> int {
  return x + 1
}

fn callerA(x: int) -> int {
  return helperA(x) + 2
}

fn independentB(x: int) -> int {
  return x * 2
}

fn independentC(x: int) -> int {
  return x - 99
}

entry flow main() -> Unit {
  let _ = callerA(1)
  let _ = independentB(2)
  let _ = independentC(3)
}
`
	if err := os.WriteFile(irePath, []byte(modIndependent), 0o644); err != nil {
		t.Fatal(err)
	}
	cp3, ds3 := eng.IncrementalCheck(irePath)
	if len(ds3) > 0 || cp3 == nil {
		t.Fatalf("incremental check after 1-func edit failed: %v", ds3)
	}
	st3 := eng.Stats()
	recompDelta := st3.CheckFuncRecomputed - st2.CheckFuncRecomputed
	reusedDelta := st3.CheckFuncReused - st2.CheckFuncReused
	if recompDelta != 2 || reusedDelta != 3 {
		t.Fatalf("expected 2 recomputed (independentC + main) and 3 reused, got recomp=%d reused=%d", recompDelta, reusedDelta)
	}

	// 4. Introduce a type error in independentB -> must be detected (no False Green).
	brokenSrc := `
type Limit = int where 1..100

fn helperA(x: int) -> int {
  return x + 1
}

fn callerA(x: int) -> int {
  return helperA(x) + 2
}

fn independentB(x: int) -> int {
  return "not-an-int"
}

fn independentC(x: int) -> int {
  return x - 99
}

entry flow main() -> Unit {
  let _ = callerA(1)
  let _ = independentB(2)
  let _ = independentC(3)
}
`
	if err := os.WriteFile(irePath, []byte(brokenSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	_, dsBroken := eng.IncrementalCheck(irePath)
	if len(dsBroken) == 0 {
		t.Fatalf("expected type error diagnostic after breaking independentB, got none (False Green)")
	}

	// 5. Modify a top-level type declaration -> triggers full recomputation of all 5 functions.
	declChangedSrc := `
type Limit = int where 1..200

fn helperA(x: int) -> int {
  return x + 1
}

fn callerA(x: int) -> int {
  return helperA(x) + 2
}

fn independentB(x: int) -> int {
  return x * 2
}

fn independentC(x: int) -> int {
  return x - 99
}

entry flow main() -> Unit {
  let _ = callerA(1)
  let _ = independentB(2)
  let _ = independentC(3)
}
`
	if err := os.WriteFile(irePath, []byte(declChangedSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	stBeforeDecl := eng.Stats()
	_, dsDecl := eng.IncrementalCheck(irePath)
	if len(dsDecl) > 0 {
		t.Fatalf("decl change check failed: %v", dsDecl)
	}
	stAfterDecl := eng.Stats()
	if stAfterDecl.CheckFuncRecomputed-stBeforeDecl.CheckFuncRecomputed != 5 {
		t.Fatalf("expected full 5-func recomputation on decl change, got delta=%d", stAfterDecl.CheckFuncRecomputed-stBeforeDecl.CheckFuncRecomputed)
	}
}

func TestTagProofL1MemoryAndL2DiskCacheInvalidation(t *testing.T) {
	dir := t.TempDir()
	cacheDir := t.TempDir()
	irePath := filepath.Join(dir, "proofs.ire")

	srcV1 := `
tag PosA(x: int) proves (x > 0)
tag PosB(y: int) proves (y >= 10)

flow gateA(x: int) -> Result<Unit, Error>
  produces PosA(x)
{
  if x <= 0 {
    return Err(error("not positive"))
  }
  return Ok(unit())
}

flow gateB(y: int) -> Result<Unit, Error>
  produces PosB(y)
{
  if y < 10 {
    return Err(error("too small"))
  }
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error> {
  gateA(5)?
  gateB(20)?
  return Ok(unit())
}
`
	if err := os.WriteFile(irePath, []byte(srcV1), 0o644); err != nil {
		t.Fatal(err)
	}

	// Process 1: cold cache -> 2 misses, populates L1 and L2 disk cache.
	eng1 := query.NewEngine(query.Options{CacheDir: cacheDir})
	cp1, ds := eng1.IncrementalCheck(irePath)
	if len(ds) > 0 {
		t.Fatalf("check v1 failed: %v", ds)
	}
	res1 := eng1.CheckTagProofs(context.Background(), cp1, "")
	if len(res1) != 2 || res1[0].Status != "PROVED" || res1[1].Status != "PROVED" {
		t.Fatalf("expected 2 PROVED tag proofs, got %+v", res1)
	}
	st1 := eng1.Stats()
	if st1.TagProofMisses != 2 || st1.TagProofMemHits != 0 || st1.TagProofDiskHits != 0 {
		t.Fatalf("unexpected cold stats: %+v", st1)
	}

	// Process 1 repeat: hits L1 memory cache.
	res1b := eng1.CheckTagProofs(context.Background(), cp1, "")
	if len(res1b) != 2 || res1b[0].Status != "PROVED" || res1b[1].Status != "PROVED" {
		t.Fatalf("unexpected L1 cached results: %+v", res1b)
	}
	if eng1.Stats().TagProofMemHits != 2 {
		t.Fatalf("expected 2 L1 mem hits, got %+v", eng1.Stats())
	}

	// Process 2 (fresh Engine, same disk cache): hits L2 disk cache for both flows.
	eng2 := query.NewEngine(query.Options{CacheDir: cacheDir})
	cp2, ds := eng2.IncrementalCheck(irePath)
	if len(ds) > 0 {
		t.Fatalf("check v1 (eng2) failed: %v", ds)
	}
	res2 := eng2.CheckTagProofs(context.Background(), cp2, "")
	if len(res2) != 2 || res2[0].Status != "PROVED" || res2[1].Status != "PROVED" {
		t.Fatalf("unexpected L2 disk results: %+v", res2)
	}
	st2 := eng2.Stats()
	if st2.TagProofDiskHits != 2 || st2.TagProofMisses != 0 {
		t.Fatalf("expected 2 L2 disk hits and 0 misses, got %+v", st2)
	}

	// Process 3: break ONLY gateB (remove guard) -> gateA hits L2 disk cache,
	// gateB misses and MUST report COUNTEREXAMPLE (zero False Green).
	srcV2 := `
tag PosA(x: int) proves (x > 0)
tag PosB(y: int) proves (y >= 10)

flow gateA(x: int) -> Result<Unit, Error>
  produces PosA(x)
{
  if x <= 0 {
    return Err(error("not positive"))
  }
  return Ok(unit())
}

flow gateB(y: int) -> Result<Unit, Error>
  produces PosB(y)
{
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error> {
  gateA(5)?
  gateB(20)?
  return Ok(unit())
}
`
	if err := os.WriteFile(irePath, []byte(srcV2), 0o644); err != nil {
		t.Fatal(err)
	}
	eng3 := query.NewEngine(query.Options{CacheDir: cacheDir})
	cp3, ds := eng3.IncrementalCheck(irePath)
	if len(ds) > 0 {
		t.Fatalf("check v2 failed: %v", ds)
	}
	res3 := eng3.CheckTagProofs(context.Background(), cp3, "")
	if len(res3) != 2 {
		t.Fatalf("expected 2 results, got %+v", res3)
	}
	if res3[0].Flow != "gateA" || res3[0].Status != "PROVED" {
		t.Fatalf("expected gateA PROVED, got %+v", res3[0])
	}
	if res3[1].Flow != "gateB" || res3[1].Status == "PROVED" {
		t.Fatalf("expected gateB non-PROVED after guard removal, got %+v", res3[1])
	}
	st3 := eng3.Stats()
	if st3.TagProofDiskHits != 1 || st3.TagProofMisses != 1 {
		t.Fatalf("expected 1 disk hit (gateA) and 1 miss (gateB), got %+v", st3)
	}
}

func TestNoCacheEnvDisablesDiskCache(t *testing.T) {
	t.Setenv("PROBATIO_IRE_NO_CACHE", "1")
	dir := t.TempDir()
	cacheDir := t.TempDir()
	irePath := filepath.Join(dir, "nocache.ire")

	src := `
tag Pos(x: int) proves (x > 0)
flow gate(x: int) -> Result<Unit, Error> produces Pos(x) {
  if x <= 0 { return Err(error("bad")) }
  return Ok(unit())
}
entry flow main() -> Result<Unit, Error> {
  gate(1)?
  return Ok(unit())
}
`
	if err := os.WriteFile(irePath, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	eng1 := query.NewEngine(query.Options{CacheDir: cacheDir})
	cp1, _ := eng1.IncrementalCheck(irePath)
	_ = eng1.CheckTagProofs(context.Background(), cp1, "")

	eng2 := query.NewEngine(query.Options{CacheDir: cacheDir})
	cp2, _ := eng2.IncrementalCheck(irePath)
	_ = eng2.CheckTagProofs(context.Background(), cp2, "")

	if eng2.Stats().TagProofDiskHits != 0 || eng2.Stats().TagProofMisses != 1 {
		t.Fatalf("expected disk cache disabled under PROBATIO_IRE_NO_CACHE=1, got %+v", eng2.Stats())
	}
}
