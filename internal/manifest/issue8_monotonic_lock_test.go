package manifest_test

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"probatio-ire/internal/manifest"
)

func int64Ptr(v int64) *int64 { return &v }

func TestIssue8MonotonicLockBlocksRelaxationsAndAllowsTightenings(t *testing.T) {
	baseSrc := `
type Port = int where 1..65535
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" {
  port: Port
  name: Name
  env: Env
  secret: string
}
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved {
  let _ = S.port.get()
}
flow writer() write S.port requires Approved {
  emit S.port.set(80)
}
`
	baseM := buildManifest(t, baseSrc)

	// Round-trip through JSON to verify len numeric bounds survive LoadJSON.
	raw, err := manifest.FormatJSON(baseM)
	if err != nil {
		t.Fatal(err)
	}
	basePath := filepath.Join(t.TempDir(), "base.manifest.json")
	if err := os.WriteFile(basePath, raw, 0644); err != nil {
		t.Fatal(err)
	}
	loadedBase, err := manifest.LoadJSON(basePath)
	if err != nil {
		t.Fatalf("LoadJSON failed: %v", err)
	}

	// Unchanged -> Allowed.
	if res := manifest.CheckMonotonicLock(loadedBase, baseM); !res.Allowed || len(res.Violations) != 0 {
		t.Fatalf("expected unchanged manifest to pass monotonic lock, got %+v", res)
	}

	// Tightening -> Allowed (range narrowed, len narrowed, union narrowed, write removed, read removed, pure fn/type/tag added).
	tightSrc := `
type Port = int where 80..8443
type Name = string where len(4..10)
type Env = "dev"
type NewHelper = int where 0..10
schema S @ "s.json" {
  port: Port
  name: Name
  env: Env
  secret: string
}
tag Approved
tag ExtraTag
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
fn newPure(x: int) -> int { return x + 1 }
flow readOnly() requires Approved {}
flow writer() requires Approved {}
`
	tightM := buildManifest(t, tightSrc)
	tightRes := manifest.CheckMonotonicLock(loadedBase, tightM)
	if !tightRes.Allowed {
		t.Fatalf("expected tightened manifest to pass monotonic lock, got violations: %+v", tightRes.Violations)
	}

	// Direct unit check for min_len and max_len numeric tightening vs widening.
	mkLenManifest := func(minL, maxL int64) *manifest.Manifest {
		return &manifest.Manifest{
			Version: 1,
			Types: []manifest.TypeEntry{{
				Name: "Code",
				Base: "string",
				Constraints: []manifest.ConstraintEntry{
					{Kind: "min_len", MinInt: int64Ptr(minL), Text: fmt.Sprintf("min_len(%d)", minL)},
					{Kind: "max_len", MaxInt: int64Ptr(maxL), Text: fmt.Sprintf("max_len(%d)", maxL)},
				},
			}},
		}
	}
	if res := manifest.CheckMonotonicLock(mkLenManifest(2, 16), mkLenManifest(4, 10)); !res.Allowed {
		t.Fatalf("expected min_len/max_len tightening to pass, got %+v", res.Violations)
	}
	if res := manifest.CheckMonotonicLock(mkLenManifest(2, 16), mkLenManifest(1, 16)); res.Allowed {
		t.Fatalf("expected min_len relaxation to fail, got %+v", res)
	}
	if res := manifest.CheckMonotonicLock(mkLenManifest(2, 16), mkLenManifest(2, 32)); res.Allowed {
		t.Fatalf("expected max_len relaxation to fail, got %+v", res)
	}

	// Relaxations that MUST be blocked:
	relaxCases := []struct {
		name string
		src  string
		kind string
	}{
		{
			name: "range_widened",
			kind: "constraint_widened",
			src: `
type Port = int where 1..70000
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved { let _ = S.port.get() }
flow writer() write S.port requires Approved { emit S.port.set(80) }
`,
		},
		{
			name: "len_widened",
			kind: "constraint_widened",
			src: `
type Port = int where 1..65535
type Name = string where len(1..32)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved { let _ = S.port.get() }
flow writer() write S.port requires Approved { emit S.port.set(80) }
`,
		},
		{
			name: "read_added_medium_blocked",
			kind: "read_added",
			src: `
type Port = int where 1..65535
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port, S.secret requires Approved { let _ = S.port.get(); let _ = S.secret.get() }
flow writer() write S.port requires Approved { emit S.port.set(80) }
`,
		},
		{
			name: "requires_removed",
			kind: "requires_removed",
			src: `
type Port = int where 1..65535
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved { let _ = S.port.get() }
flow writer() write S.port { emit S.port.set(80) }
`,
		},
		{
			name: "invariant_removed",
			kind: "invariant_removed",
			src: `
type Port = int where 1..65535
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
tag Approved
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved { let _ = S.port.get() }
flow writer() write S.port requires Approved { emit S.port.set(80) }
`,
		},
		{
			name: "schema_added_medium_blocked",
			kind: "schema_added",
			src: `
type Port = int where 1..65535
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
schema Extra @ "extra.json" { k: string }
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved { let _ = S.port.get() }
flow writer() write S.port requires Approved { emit S.port.set(80) }
`,
		},
		{
			name: "fn_to_flow_medium_blocked",
			kind: "fn_to_flow",
			src: `
type Port = int where 1..65535
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
flow pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved { let _ = S.port.get() }
flow writer() write S.port requires Approved { emit S.port.set(80) }
`,
		},
		{
			name: "extern_pure_added_medium_blocked",
			kind: "extern_pure_added",
			src: `
type Port = int where 1..65535
type Name = string where len(2..16)
type Env = "dev" | "staging"
schema S @ "s.json" { port: Port, name: Name, env: Env, secret: string }
tag Approved
invariant PosPort (new(S.port) >= 1)
extern pure fn strings.TrimSpace(s: string) -> string as trim
extern pure fn strings.ToLower(s: string) -> string as lower
fn pureCalc(x: int) -> int { return x }
flow readOnly() read S.port requires Approved { let _ = S.port.get() }
flow writer() write S.port requires Approved { emit S.port.set(80) }
`,
		},
	}

	for _, tc := range relaxCases {
		t.Run(tc.name, func(t *testing.T) {
			curM := buildManifest(t, tc.src)
			res := manifest.CheckMonotonicLock(loadedBase, curM)
			if res.Allowed {
				t.Fatalf("%s: expected monotonic lock violation (%s), got Allowed=true (changes=%+v)", tc.name, tc.kind, res.Changes)
			}
			found := false
			for _, v := range res.Violations {
				if v.Kind == tc.kind {
					found = true
					break
				}
			}
			if !found {
				t.Fatalf("%s: expected violation kind %q, got %+v", tc.name, tc.kind, res.Violations)
			}
		})
	}
}
