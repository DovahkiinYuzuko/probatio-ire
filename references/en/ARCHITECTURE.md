# Probatio Ire Architecture and Design Boundaries

← [README](../../README.en.md) | [日本語](../ja/ARCHITECTURE.md)

This document describes the compiler pipeline, standalone verifier and applier design, runtime transaction mechanics, repository layout, and scope/trust boundaries.

## Contents

- [Compilation and Verification Pipeline](#compilation-and-verification-pipeline)
- [Static Checking and Core IR Unification](#static-checking-and-core-ir-unification)
- [Four-Layer Isolated Modules and Shared TCB](#four-layer-isolated-modules-and-shared-tcb)
- [Transactions, Lenses, Rebase, and Witness Recording](#transactions-lenses-rebase-and-witness-recording)
- [Arithmetic Safety, Proof Locks, and Anti-Tampering](#arithmetic-safety-proof-locks-and-anti-tampering)
- [Performance Design](#performance-design)
- [Repository Layout](#repository-layout)
- [Design and Trust Boundaries](#design-and-trust-boundaries)
- [Related Documentation](#related-documentation)

## Compilation and Verification Pipeline

```mermaid
flowchart LR
  SRC[".ire + schema config"] --> CHK["parser / checker / query -> CoreProgram (ANF Core IR)"]
  CHK --> SMT["interval / prove / smt / diagnose"]
  CHK --> EVAL["eval (Core IR interpreter -> Plan JSON)"]
  CHK --> GEN["codegen (4-layer isolated Go module)"]
  CHK --> MAN["manifest.json / policy.json (v2)"]
  EVAL --> APP
  GEN --> BIN["compiled app -> Plan JSON"]
  GEN --> VER["probatio-verify (AST / template / puritycore)"]
  MAN --> VER
  BIN --> APP["probatio-apply (policy v2 / invariants / rebase / atomic write)"]
  MAN --> APP
```

The sections below walk through static checking and Core IR, isolated modules and standalone binaries, runtime update mechanics, safety proofs, and performance design.

## Static Checking and Core IR Unification

`internal/checker` checks types, constraints, purity, I/O capabilities, and proof tags, then lowers and validates the program into the ANF intermediate representation `CoreProgram` (`core_ir.go`, `core_lower.go`, `core_validate.go`). Downstream stages — direct Core IR evaluation (`internal/eval`), code generation (`internal/codegen`), model checking (`internal/prove`), and SMT encoding/predicate discharge (`internal/smt`) — all consume `CoreProgram` directly.

Single-function local rechecking (`recheck_func.go`) and the Salsa-style function-granularity incremental query engine (`internal/query`) narrow re-verification scope so edits that preserve declarations only recompute affected functions.

## Four-Layer Isolated Modules and Shared TCB

Generated Go modules rely on Go's `internal` package visibility rules to separate capabilities into four layers plus the `rt` runtime:

```mermaid
flowchart TD
  MAIN["main.go"] --> CAPS["internal/sealed/caps"]
  MAIN --> SEALED["internal/sealed"]
  MAIN --> RT["runtime/rt"]
  CAPS --> SEALED
  CAPS --> MINT["internal/sealed/internal/mint"]
  CAPS --> RT
  SEALED --> MINT
```

- `internal/sealed/internal/mint`: holds witness minting tokens; Go visibility rules prevent `package main` from importing it directly.
- `internal/sealed`: holds refined types (unexported-field structs) and affine tag types.
- `internal/sealed/caps`: mediates schema access, transactions, and witness recording.
- `main.go`: application entrypoint and lowered `flow` bodies.
- `runtime/rt`: shared runtime providing the strict JSON parser, format-preserving lenses, transactions, file locking, witness and two-state invariant evaluation, and `rebase` conflict checks (18 embedded files listed in `runtime/embed.go`).

The two standalone binaries import zero `probatio-ire/internal/*` packages:

- **Shared `puritycore` layer**: extracts Go package purity scanning and re-analysis outside `probatio-ire/internal/*`. Both `internal/purity` (a thin type-alias wrapper) and `probatio-verify` share this engine.
- **`probatio-verify`**: uses `go/parser`, `go/ast`, `go/types`, `puritycore`, and `runtime/rt` to audit `emit-go --out-dir` modules independently. With `--purity-lock <file>`, it re-analyzes `$GOROOT/src` (bounded to the AST import closure) on every run.
  - Implementation details: template matching (`verify_sealed_templates.go`, `verify_schema_templates.go`), canonical `rt` SHA-256 and `*types.Package` caching (`verify_rt_mint.go`, `export_cache.go`), synchronized forbidden FFI package checks, and `INCONCLUSIVE` degradation when loop fixed-point analysis does not converge.
- **`probatio-apply`**: imports only the Go standard library and `probatio-ire/runtime/rt`. It independently validates Plan JSON (normalized relative slash paths, symlink-free `os.Root` confinement, SHA-256 digests, strict `policy.json`, and two-state `invariants`), then writes each file atomically (create -> `Sync` -> `Close` -> `Rename` -> parent directory `Sync`).
  - `policy.json` requires `policy_version: 2` and `allowed_files` and rejects unknown keys (`schemas` is required when the plan touches target files).

## Transactions, Lenses, Rebase, and Witness Recording

- **Strict JSON parser and format-preserving lenses**: The built-in RFC 8259 strict parser ([`runtime/rt/jsonraw.go`](../../runtime/rt/jsonraw.go)) rejects duplicate keys (including via `\uXXXX`), invalid UTF-8, trailing garbage, and nesting deeper than 512 levels. Byte-span lenses (`lens_span.go`, `lens_env.go`, `lens_toml.go`, `lens_yaml.go`) update JSON, `.env`, `.toml`, and `.yaml` files while preserving unmanaged keys, comments, and line endings (CRLF / LF).
- **Wired `RecordWitness` emission**: Generated code (`internal/codegen/emit_caps.go`) calls `c.tx.RecordMintWitness(...)` (which delegates to `tx.RecordWitness`) inside `Mint_*`. On affine consumption it calls `c.tx.MarkWitnessConsumed(id)`, and on writes it calls `Stage*WithWitnesses(..., wrefs)` to emit witness records into compiler-generated Plan JSON.
- **Detached approval tickets**: `witness keygen` / `mint` / `verify` issue and single-use-consume Ed25519-signed `.witness.json` tickets for external approval workflows (`internal/witness`).
- **Proof-Preserving Rebase and rollback**: Beyond `--rollback-out` (emitting an inverse plan) and `--rollback` (applying it), `probatio-apply` supports `--rebase` and `--rebase-after` to check multi-plan conflicts and composed two-state invariants. `--replay-bin` re-executes the target executable under a minimal allowlisted environment to cross-check the plan.

## Arithmetic Safety, Proof Locks, and Anti-Tampering

- **Interval analysis and difference constraints**: Arbitrary-precision `math/big.Int` interval analysis combined with two-variable difference constraints ($x - y \le c$) proves signed `int64` overflow and division-by-zero safety. Unproved operations retain `rt.SafeAdd` / `SafeSub` / `SafeMul` / `SafeNeg` / `SafeDiv` / `SafeMod`.
- **Lean 4 formal proof foundation and Proof-Carrying Arithmetic (optional, source build)**: [`formal/lean/`](../../formal/lean) provides the pure-kernel soundness target `ProbatioCore` (confined to the standard 3 axioms `propext`, `Classical.choice`, and `Quot.sound`) for interval arithmetic, DBM, and `QF_BV`, plus the standalone `probatio-lean-kernel` verifier. Go implementations are cross-checked against Lean via differential random testing (DRT), arithmetic certificates emitted by `emit-go --arith-cert-out` can be independently checked via `probatio-verify --arith-cert --lean-kernel`, and `prove --solver lean_bv` cross-checks `QF_BV` obligations via `bv_decide`.
- **Ed25519-signed `proof.lock.json`**: Passing `--proof-lock-sign-key <priv.json>` alongside `prove --solver <bin> --proof-lock-out proof.lock.json` signs semantic-hash proof locks with Ed25519 (`internal/smt/proof_lock.go`). Passing `--proof-lock` and `--proof-lock-pub <pub.json>` to `emit-go`, `build`, `run`, or `plan` verifies both signature and semantic hashes before eliding proved checks.
- **Contract anti-tampering and integrated diagnostics**: Combines contract mutation auditing for weak or ritualized tags (`internal/prove/audit_mutation.go`) with monotonic non-relaxation locking against baseline manifests/policies (`manifest.CheckMonotonicLock`, `diff --fail-on-relax`, `probatio-apply --baseline-policy`). `diagnose` (`internal/diagnose`) merges `check`, `prove`, `audit-gaps`, and `manifest diff` into one pass with repair hints.

## Performance Design

- **Direct Core IR interpreter** (`internal/eval/`): executes `CoreProgram` directly for `plan` and `run --dry-run` without `go build`, sharing `runtime/rt` `Tx`, witnesses, and two-state invariants for parity with compiled Go execution (under `--backend=auto`, automatically falls back to Go compilation only when unsupported external Go `extern`s are referenced).
- **Salsa-style function-granularity incremental queries** (`internal/query/`): combines declaration fingerprints, structural function-body AST hashes, and reverse call-graph dependencies to reuse unchanged function checks, tag proofs, and contract mutation audits via an L1 in-memory cache and an L2 disk cache (`os.UserCacheDir()/probatio-ire/query-cache/v1`, controlled by `PROBATIO_IRE_NO_CACHE` and `PROBATIO_IRE_CACHE_DIR`).
- **`SolverPool`** (`internal/smt/solver_pool.go`): reuses solver sessions per command/context to reduce process startup overhead (including Windows Job Object child cleanup).
- **Tarjan SCC-based BFS** (`internal/prove/bfs_global.go`): groups strongly connected components to avoid redundant model-checking work.
- **Bitset-encoded `tagCodec`** (`internal/prove/synth.go`): packs tag sets into dense bitsets to lower search memory and comparison cost.
- **Content-addressed binary cache** (`internal/driver/bincache.go`): reuses compiled binaries matching the input content hash to skip redundant rebuilds.

## Repository Layout

| Group | Path | Responsibility |
| :--- | :--- | :--- |
| CLI | `cmd/probatio-ire` | Compiler, checker, prover, planner, manifest, diagnose, and witness CLI |
| CLI | `cmd/probatio-apply` | Standalone plan verification, apply, rollback, replay, and rebase CLI |
| CLI | `cmd/probatio-verify` | Standalone Go module AST, template, and purity auditor CLI |
| Compiler & Analysis | `internal/lexer`, `internal/parser`, `internal/ast` | Lexer, parser, AST definitions, and deterministic expression formatting |
| Compiler & Analysis | `internal/types`, `internal/interval`, `internal/checker`, `internal/query` | Type system, interval analysis, static checks, `CoreProgram` (ANF Core IR), and Salsa-style incremental queries with L1/L2 caches |
| Compiler & Analysis | `internal/eval`, `internal/codegen`, `internal/driver`, `internal/diag` | Direct Core IR interpreter, 4-layer module emission, binary cache and pipeline driver, structured diagnostics |
| Compiler & Analysis | `internal/manifest`, `internal/diagnose` | `manifest` / `policy` (v2) / DAG / `tools-schema`, monotonic lock, CEGIS integrated diagnostics |
| Compiler & Analysis | `internal/prove`, `internal/smt`, `internal/witness` | BFS model checking, synthesis, gap/mutation audits, `QF_BV`, `SolverPool`, `proof.lock.json`, detached tickets |
| Compiler & Analysis | `internal/purity`, `puritycore` | Thin purity wrapper and shared standalone TCB purity engine |
| Runtime & Stdlib | `runtime`, `runtime/rt`, `stdlib` | Embedded runtime (strict JSON parser, 4-format lenses, transactions, `rebase`, witness evaluation) and 8 `std/*` modules |
| Formal Proofs (optional) | `formal/lean/` | Lean 4 `ProbatioCore` soundness proofs (interval, DBM, `QF_BV`) and standalone `probatio-lean-kernel` certificate checker |
| Examples & Helpers | `examples/`, `sample/`, `tools/oracle`, `tools/pyz3shim` | 5 bundled example suites, output snapshots, independent Python Z3 oracle suite, and dev/CI Z3 wrapper |
| Documentation | `references/ja/`, `references/en/`, `docs/` | Bundled user/agent references (JA/EN) and repository contributor guides (`DEVELOPMENT*.md`) |

## Design and Trust Boundaries

### Execution and Transactions

- **Not an OS sandbox**: Verification covers language-level types, capabilities, and emitted Go module isolation, not kernel-level process confinement. Combine with containers or OS sandboxing (such as `seccomp`) when isolating untrusted native execution.
- **Not a multi-file distributed two-phase commit (2PC)**: All schemas are validated in memory and checked against SHA-256 digests (including read-only inputs), then written per file via temp-file creation -> `Sync` -> `Close` -> atomic `Rename` -> parent directory `Sync`. Use the inverse plan from `probatio-apply --rollback-out` to recover if power loss interrupts a multi-file apply.
- **Symlink aliases are rejected**: Multiple `schema` declarations resolving to the same underlying file are rejected at startup and during `probatio-apply`. Consolidate shared targets into one `schema`.

### Auditing and Lockfiles

- **`trace-lock.json` is self-reported by the generated binary**: It records `flow` execution traces for capability auditing and does not replace OS-level auditing (`auditd`). Pair with OS audit tooling when tamper-proof process telemetry is required.
- **`proof.lock.json` signing keys**: Supports Ed25519 signing via `--proof-lock-sign-key`; when left unsigned, it provides semantic-hash staleness detection only. To enforce signatures, protect the signing key in trusted CI and pass `--proof-lock-pub` on consumers.
- **`purity.lock.json` environment binding**: Tied to the generating Go version, OS/ARCH, and `$GOROOT/src` digests; regenerate it with `probatio-ire scan-purity --out purity.lock.json` when moving environments.

### Dependencies and Reflection

- **Zero core Go dependencies vs. helper tools**: The root `go.mod` has zero external Go dependencies, while `build`, mutating `run`, `scan-purity`, and `probatio-verify` (plus `plan` under `--backend=go` or unsupported `extern` fallback) require Go 1.27+ at runtime. Independent Python oracle tests live in [`tools/oracle/`](../../tools/oracle/README.en.md), and the Python-backed Z3 shim lives in [`tools/pyz3shim/`](../../tools/pyz3shim/README.en.md).
- **Use of `reflect` in tag-key canonicalization**: Reflection is forbidden in generated application code, whereas `rt.CanonicalTagKey` uses `fmt.Sprintf("%T", ...)` (which relies on `reflect` internally) in its generic fallback path and inside `TagKey()` on `Option`, `Result`, `List`, and `Map`.

## Related Documentation

- `.ire` types, syntax, proof tags, and `extern`: [`references/en/LANGUAGE.md`](./LANGUAGE.md)
- Commands, flags, and exit codes: [`references/en/CLI.md`](./CLI.md)
- Building, testing, and workflow walkthrough: [`docs/DEVELOPMENT.en.md`](../../docs/DEVELOPMENT.en.md)
