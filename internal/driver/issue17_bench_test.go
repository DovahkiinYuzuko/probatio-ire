package driver_test

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"probatio-ire/internal/diagnose"
	"probatio-ire/internal/driver"
	"probatio-ire/internal/query"
)

func TestIssue17PlanAndAuditMutationBenchmark(t *testing.T) {
	t.Run("plan_go_build_vs_core_eval", func(t *testing.T) {
		root := repoRoot(t)
		t.Chdir(filepath.Join(root, "examples", "release_gate"))
		t.Setenv("PROBATIO_IRE_NO_CACHE", "1")

		tmp := t.TempDir()
		goPlan := filepath.Join(tmp, "go_plan.json")
		evalPlan := filepath.Join(tmp, "eval_plan.json")

		var goOut, goErr bytes.Buffer
		startGo := time.Now()
		goCode, goDiags := driver.RunWithOptions(".", driver.RunOptions{
			DryRun:   true,
			PlanOut:  goPlan,
			UserArgs: []string{"release", "1.5.0", "alice", "REL-9999"},
			Backend:  driver.BackendGo,
		}, &goOut, &goErr)
		goDur := time.Since(startGo)
		if len(goDiags) > 0 || goCode != 0 {
			t.Fatalf("go backend failed: code=%d ds=%v stderr=%s", goCode, goDiags, goErr.String())
		}

		var evalOut, evalErr bytes.Buffer
		startEval := time.Now()
		evalCode, evalDiags := driver.RunWithOptions(".", driver.RunOptions{
			DryRun:   true,
			PlanOut:  evalPlan,
			UserArgs: []string{"release", "1.5.0", "alice", "REL-9999"},
			Backend:  driver.BackendEval,
		}, &evalOut, &evalErr)
		evalDur := time.Since(startEval)
		if len(evalDiags) > 0 || evalCode != 0 {
			t.Fatalf("eval backend failed: code=%d ds=%v stderr=%s", evalCode, evalDiags, evalErr.String())
		}

		goBytes, _ := os.ReadFile(goPlan)
		evalBytes, _ := os.ReadFile(evalPlan)
		if normalizeNewlines(string(goBytes)) != normalizeNewlines(string(evalBytes)) {
			t.Fatalf("plan JSON mismatch between go and eval backends")
		}

		speedup := float64(goDur) / float64(max(evalDur, time.Nanosecond))
		t.Logf("[BENCHMARK plan release_gate] go_build=%v | core_eval=%v | speedup=%.1fx", goDur, evalDur, speedup)
		if evalDur >= goDur {
			t.Fatalf("expected core_eval (%v) to be faster than go_build (%v)", evalDur, goDur)
		}
	})

	t.Run("incremental_audit_mutation_and_diagnose", func(t *testing.T) {
		dir := t.TempDir()
		cacheDir := t.TempDir()
		irePath := filepath.Join(dir, "multi_gates.ire")

		buildSrc := func(gate5Threshold int) string {
			var b strings.Builder
			for i := 0; i < 6; i++ {
				fmt.Fprintf(&b, "tag Gate%d(x: int) proves (x >= %d)\n", i, (i+1)*10)
			}
			b.WriteString("\n")
			for i := 0; i < 6; i++ {
				thresh := (i + 1) * 10
				if i == 5 {
					thresh = gate5Threshold
				}
				fmt.Fprintf(&b, `flow checkGate%d(x: int) -> Result<Unit, Error>
  produces Gate%d(x)
{
  if x < 0 {
    return Err(error("negative"))
  }
  if x < %d {
    return Err(error("below threshold"))
  }
  return Ok(unit())
}

`, i, i, thresh)
			}
			b.WriteString("entry flow main() -> Result<Unit, Error> {\n")
			for i := 0; i < 6; i++ {
				fmt.Fprintf(&b, "  checkGate%d(%d)?\n", i, (i+1)*10+5)
			}
			b.WriteString("  return Ok(unit())\n}\n")
			return b.String()
		}

		if err := os.WriteFile(irePath, []byte(buildSrc(60)), 0o644); err != nil {
			t.Fatal(err)
		}

		eng1 := query.NewEngine(query.Options{CacheDir: cacheDir})
		ctx1 := query.WithEngine(context.Background(), eng1)
		startCold := time.Now()
		rep1, err := diagnose.Run(ctx1, irePath, diagnose.Options{})
		coldDur := time.Since(startCold)
		if err != nil {
			t.Fatalf("cold diagnose failed: %v", err)
		}
		if rep1.AuditGaps == nil || rep1.Prove == nil {
			t.Fatalf("expected full diagnose report, got %+v", rep1)
		}
		st1 := eng1.Stats()

		// Edit ONLY checkGate5 (keep threshold valid so proves still holds, e.g. add extra check).
		if err := os.WriteFile(irePath, []byte(buildSrc(65)), 0o644); err != nil {
			t.Fatal(err)
		}
		startWarm := time.Now()
		rep2, err := diagnose.Run(ctx1, irePath, diagnose.Options{})
		warmDur := time.Since(startWarm)
		if err != nil {
			t.Fatalf("warm incremental diagnose failed: %v", err)
		}
		if rep2.AuditGaps == nil || rep2.Prove == nil {
			t.Fatalf("expected full warm diagnose report, got %+v", rep2)
		}
		st2 := eng1.Stats()

		// Fresh process (L2 disk cache) on the updated file.
		eng2 := query.NewEngine(query.Options{CacheDir: cacheDir})
		ctx2 := query.WithEngine(context.Background(), eng2)
		startDisk := time.Now()
		_, err = diagnose.Run(ctx2, irePath, diagnose.Options{})
		diskDur := time.Since(startDisk)
		if err != nil {
			t.Fatalf("disk-cached diagnose failed: %v", err)
		}
		stDisk := eng2.Stats()

		t.Logf("[BENCHMARK diagnose+audit-mutation] cold=%v (tagMiss=%d mutMiss=%d recheckMiss=%d) | warm_1func_edit=%v (tagMemHit=%d mutMemHit=%d recheckMemHit=%d reusedFuncs=%d) | disk_new_proc=%v (tagDiskHit=%d mutDiskHit=%d)",
			coldDur, st1.TagProofMisses, st1.MutationMisses, st1.RecheckMisses,
			warmDur, st2.TagProofMemHits, st2.MutationMemHits, st2.RecheckMemHits, st2.CheckFuncReused,
			diskDur, stDisk.TagProofDiskHits, stDisk.MutationDiskHits)

		if st2.TagProofMemHits < 5 {
			t.Fatalf("expected at least 5 unchanged flows to hit L1 tag-proof cache, got %+v", st2)
		}
		if st2.MutationMemHits < 10 {
			t.Fatalf("expected unchanged mutation tasks to hit L1 mutation cache, got %+v", st2)
		}
		if st2.RecheckMemHits < 10 {
			t.Fatalf("expected unchanged mutation rechecks to hit L1 recheck cache, got %+v", st2)
		}
		if st2.CheckFuncReused < 5 {
			t.Fatalf("expected at least 5 unchanged functions reused in incremental check, got %+v", st2)
		}
		if stDisk.TagProofDiskHits < 6 || stDisk.MutationDiskHits < 12 {
			t.Fatalf("expected fresh process to hit L2 disk cache, got %+v", stDisk)
		}
	})
}
