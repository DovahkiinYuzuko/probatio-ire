# Probatio Ire Development & Detailed Specification

[README (日本語)](../README.md) | [README (English)](../README.en.md) | [日本語](./DEVELOPMENT.md) | [English](./DEVELOPMENT.en.md)

This document holds the internal architecture, runtime dependency breakdown, design boundaries, complete CLI reference, syntax cheat sheet, and testing details separated from [`README.en.md`](../README.en.md).

## Contents

- [Requirements and Runtime Dependencies](#requirements-and-runtime-dependencies)
- [Architecture and Verification Pipeline](#architecture-and-verification-pipeline)
- [Design Boundaries (Scope and Non-Goals)](#design-boundaries-scope-and-non-goals)
- [Local Verification and Tests](#local-verification-and-tests)
- [Detailed Reference (CLI, Syntax, Production Workflow)](#detailed-reference-cli-syntax-production-workflow)
- [LICENSE](#license)

## Requirements and Runtime Dependencies

The core module (`go.mod`) depends only on the Go standard library, while individual subcommands differ in whether they invoke external `go` tools or a solver at runtime.

| Category | Commands | Runtime External Dependencies |
| :--- | :--- | :--- |
| **Standalone binary** | `probatio-ire` `check` (without `--solver`), `emit-go`, `validate`, `manifest`, `diff`, `trace-check`, `prove` (built-in checks only), `synthesize`, `emit-smt`, `agent-tools`, `audit-gaps` (without `--solver`), `witness` / `probatio-apply` (without `--replay-bin`) | None |
| **Requires Go 1.27+** | `probatio-ire build`, `run`, `plan`, `scan-purity` / `probatio-verify` | Invokes `go build` / `go list` / `go env` (and reads `$GOROOT/src` for `scan-purity` / `--purity-lock`) |
| **Optional external Z3** | `probatio-ire check --solver <bin>`, `prove --solver <bin>`, `audit-gaps --solver <bin>` | Specified `z3` binary (or [tools/pyz3shim](../tools/pyz3shim/README.en.md)) |

## Architecture and Verification Pipeline

```mermaid
flowchart LR
  SRC[".ire + schema config"] --> IRE["probatio-ire (check / prove / emit-go / plan)"]
  IRE --> MOD["Isolated Go Module (main / sealed / caps / mint / rt)"]
  IRE --> MAN["manifest.json / policy.json"]
  IRE --> PLAN["Plan JSON"]
  MOD --> VER["probatio-verify (independent AST & purity audit)"]
  MAN --> VER
  PLAN --> APP["probatio-apply (re-verify & atomic write)"]
  MAN --> APP
```

### Enforcing Types, Purity, Capabilities, and Ordering at Compile Time

`type` declarations support literal unions and value/string constraints (`nonempty`, `len`, `pattern`, `contains`, `prefix`, `suffix`), along with compile-time self-tests via `accept(...)` and `reject(...)`. Structured JSON diagnostics (`--json`) are classified into `code_fix`, `contract_change`, and `internal_compiler_error` (`do_not_workaround: true`).

Functions are strictly split between pure `fn` and capability-bearing `flow`. Pure `fn` cannot read or write files, call `emit`, `print`, read CLI arguments, or invoke side-effecting `extern` bindings. Each `flow` declares explicit `read` / `write` capabilities and four kinds of proof tags:

- **Bare tags (`tag`)**: Lightweight tags recording that a processing stage completed
- **Value-bound tags (`tag Name(x: T)`)**: Tags bound to specific argument values
- **Predicate-contract tags (`tag Name(...) proves (<expr>)`)**: Tags guaranteeing a predicate on values at issuance time
- **Affine tags (`consumes`)**: Single-use tags whose double consumption is rejected at compile time

Any write or write-capable `flow` call overlapping a tag's read keys invalidates that proof tag (also checked at runtime via `AssertFresh`), and consumed affine tags are cleared immediately in generated code via `ZeroTag_*()` / `delete(...)`.

Generated Go modules are isolated into four layers (`internal/sealed/internal/mint`, `internal/sealed`, `internal/sealed/caps`, `main.go`) plus the `rt` runtime. Go's `internal` package visibility rules prevent `package main` from importing `mint` tokens directly.

### Staging File Mutations and Verifying with Independent Binaries

`emit` never mutates files on disk immediately; it stages operations in a `Plan` and commits them together when `main` exits successfully. Subsequent reads in the same transaction observe staged writes (Read-Your-Own-Writes), while original bytes and SHA-256 digests are retained to detect external concurrent modifications. The built-in RFC 8259 strict parser ([`runtime/rt/jsonraw.go`](../runtime/rt/jsonraw.go)) rejects duplicate keys (including via `\uXXXX`), invalid UTF-8, trailing garbage, and nesting deeper than 512 levels. It also preserves unmanaged keys, comments, and line endings (CRLF / LF) across JSON, `.env`, `.toml`, and `.yaml`.

Emitted modules and staged plans can be audited and applied by two standalone binaries that import zero `probatio-ire/internal/*` packages:

- **`probatio-apply`**: Imports only the Go standard library and `probatio-ire/runtime/rt`. It independently re-validates Plan JSON (normalized relative slash paths, SHA-256 digests, schema constraints, `policy.json`, and `os.Root`-pinned symlink-free access). After validation passes, it writes each file atomically (create -> `Sync` -> `Close` -> `Rename` -> parent directory `Sync`). It also supports `--rollback-out` (inverse plan output) and `--replay-bin` (re-execution verification under a minimal allowlisted environment).
- **`probatio-verify`**: Uses the Go standard library (`go/parser`, `go/ast`, `go/types`) together with `probatio-ire/runtime/rt`, `probatio-ire/runtime`, and `probatio-ire/puritycore` to independently audit `emit-go --out-dir` modules. It exits with `0 = PASS`, `1 = FAIL`, `2 = INCONCLUSIVE`, or `3 = USAGE`, and when `--purity-lock <file>` is provided it re-analyzes `$GOROOT/src` directly on every run to reject tampering.

### Proving Arithmetic Safety and Extending to Model Checking, SMT, and Tooling

Alongside arbitrary-precision `math/big.Int` interval analysis, the checker tracks two-variable difference constraints ($x - y \le c$) to prove operations such as `b - a` when `0 <= a && a <= b`. Unproved arithmetic falls back to `rt.SafeAdd` / `SafeSub` / `SafeMul` / `SafeNeg` / `SafeDiv` / `SafeMod`. Saving Z3 proofs via `prove --solver z3 --proof-lock-out proof.lock.json` allows `emit-go` and `build` with `--proof-lock` to elide verified runtime checks; semantic hashing detects any change in expressions or assumptions.

- **Model checking, synthesis, and SMT output**: Provides BFS model checking (`prove` with `--forbid`, `--goal`, and `terminal` declarations), shortest `flow` sequence synthesis (`synthesize`), and SMT-LIB2 (`QF_BV`) emission (`emit-smt`).
- **Contract management and tooling**: Provides contract manifests (`manifest` with `dag`, `dag-json`, and `tools-schema`), breaking-change detection (`diff`), capability trace checking (`trace-check`), tag-filtered tool exposure (`agent-tools`), gap auditing (`audit-gaps`), and Ed25519-signed `witness` tickets.
- **Go interop and purity scanning**: Supports `extern` bindings (zero return, single return, and `(T, error)` / `(T, bool)` / `error` multi-value lifting), `rt.Copy*` defensive boundary copies, `opaque type`, embedded `std/*` modules, and transitive-dependency purity scanning (`scan-purity`).

## Design Boundaries (Scope and Non-Goals)

### Execution and Transaction Boundaries

- **Not an OS sandbox**: Verification targets language-level types, capabilities, and emitted Go module isolation, not kernel-level process confinement. Combine with containers or OS sandboxing (such as `seccomp`) when untrusted native execution must be isolated.
- **Not a multi-file distributed two-phase commit (2PC)**: All schemas are validated in memory and checked against SHA-256 digests (including read-only inputs), then written per file via temp-file creation -> `Sync` -> `Close` -> atomic `Rename`. Use the inverse plan emitted by `probatio-apply --rollback-out` to recover if power loss interrupts a multi-file apply.
- **Symlink aliases are rejected at runtime**: Multiple `schema` declarations resolving to the same underlying file are rejected at startup and during `probatio-apply`. Consolidate shared targets into a single `schema` declaration.

### Audit and Lockfile Trust Boundaries

- **`trace-lock.json` is self-reported by the generated binary**: It records `flow` execution traces for capability auditing and is not a replacement for OS-level auditing (`auditd`). Pair with OS audit facilities when tamper-proof process telemetry is required.
- **Lockfile trust and environment boundaries**: `proof.lock.json` is unsigned (semantic-hash staleness detection only), so generate and protect it under trusted CI or repository controls via `prove --solver z3 --proof-lock-out`. `purity.lock.json` is tied to the generating Go version, OS/ARCH, and `$GOROOT/src` digests; regenerate it with `probatio-ire scan-purity --out purity.lock.json` when switching environments.
- **Plan `witnesses` entries apply to manual/test plans only**: Validation inside `probatio-apply` is implemented, whereas automatic `RecordWitness` emission from `codegen` into compiler-generated Plan JSON is not yet wired.

### Dependency and Implementation Boundaries

- **Core zero-dependency boundary vs. helper tools**: `go.mod` has zero external Go dependencies, while `build` / `run` / `plan` / `scan-purity` / `probatio-verify` require Go 1.27+ at runtime. Independent Python oracle verification is isolated in [`tools/oracle/`](../tools/oracle/README.en.md).
- **Use of `reflect` in tag-key canonicalization**: Reflection is forbidden in generated application code, whereas `rt.CanonicalTagKey` uses `fmt.Sprintf("%T", ...)` (which uses `reflect` internally) in its generic fallback path and inside `TagKey()` on `Option`, `Result`, `List`, and `Map` to format type tags.

## Local Verification and Tests

On Go 1.27+, the test suite also runs [`runtime/rt/jsonraw_diff_go127_test.go`](../runtime/rt/jsonraw_diff_go127_test.go) (`//go:build go1.27`), differentially testing `rt.ParseStrictJSON` against `encoding/json/jsontext`.

bash:

```bash
go test ./...
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

PowerShell:

```powershell
go test ./...
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

For the independent Python (`z3-solver` + `hypothesis` + `pytest`) oracle suite, see [`tools/oracle/README.en.md`](../tools/oracle/README.en.md); for the Python-backed Z3 wrapper shim without a native `z3` binary, see [`tools/pyz3shim/README.en.md`](../tools/pyz3shim/README.en.md).

---

## Detailed Reference (CLI, Syntax, Production Workflow)

<details>
<summary>Complete CLI Reference (Flags, Defaults, Ranges, Exit Codes)</summary>

### `probatio-ire`

Invoking with no arguments or an unknown subcommand exits with `2`; `-h`, `--help`, and `help` exit with `0`.

| Subcommand | Syntax & Flags | Defaults, Ranges & Constraints | Exit Codes |
| :--- | :--- | :--- | :--- |
| `check` | `check [--json] [--require-proof] [--solver <bin>] <path>` | `UNVERIFIED` emits warnings only by default; `--require-proof` turns it into failure. Supports `--solver=<bin>`. | `0`=OK / `1`=diagnostic, `COUNTEREXAMPLE`, or `UNVERIFIED` with `--require-proof` / `2`=usage |
| `emit-go` | `emit-go [-o <file> \| --out <file> \| --out-dir <dir>] [--proof-lock <file>] [--json] <path>` | Writes `main.go` to stdout when no output target is given. `-o`/`--out` and `--out-dir` are mutually exclusive. Supports `-o=`, `--out-dir=`, `--proof-lock=`. | `0`=success / `1`=diagnostic or write error / `2`=usage |
| `build` | `build [-o <bin> \| --out <bin>] [--proof-lock <file>] [--json] <path>` | Defaults to the input basename (`probatio-ire-app` for `.`, auto-appends `.exe` on Windows). Supports `-o=`, `--proof-lock=`. | `0`=success / `1`=build or diagnostic error / `2`=usage |
| `run` | `run [--dry-run] [--plan-out <file>] [--trace-lock <file>] [--json] <path> [-- args...]` | `--plan-out` implies `--dry-run`. Supports `--plan-out=`, `--trace-lock=`. | `1`=compile error / `2`=usage / compiled app exit code at runtime |
| `plan` | `plan [-o\|--out\|--plan-out <file>] [--trace-lock <file>] [--json] <path> [-- args...]` | Shorthand for `run --dry-run`. `-o`/`--out` alias `--plan-out`. Prints Plan JSON to stdout when omitted. | `1`=compile error / `2`=usage / compiled app exit code at runtime |
| `validate` | `validate [--data <file>] [--json] <path>` | Supports JSON (default), `.env`, `.toml`, and `.yaml`/`.yml`. Fails when 0 schemas exist; `--data` requires exactly 1 schema. Supports `--data=`. | `0`=ok / `1`=validation error / `2`=usage |
| `manifest` | `manifest [--format\|-f json\|text\|mermaid\|policy\|dag\|dag-json\|tools-schema] [--json] <path>` | Default `format=text`. `--json` overrides format to `json`. Supports `--format=`. | `0`=success / `1`=generation error / `2`=usage or unknown format |
| `diff` | `diff [--fail-on-expand] [--json] <old-manifest.json> <path>` | Orders changes `HIGH` / `MEDIUM` / `LOW`. `--fail-on-expand` exits with `1` on `HIGH` expansion. | `0`=no expansion / `1`=error or `HIGH` expansion / `2`=usage |
| `trace-check` | `trace-check [--quiet-unused] [--json] <trace-lock.json> <path>` | Strictly parses ordered event arrays against `flow` capabilities. | `0`=match / `1`=mismatch or read error / `2`=usage |
| `prove` | `prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--goal <flow\|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>` | Defaults: `--max-steps 64`, `--max-states 10000` (both `> 0`). `--forbid` cannot be empty. `--proof-lock-out` requires `--solver`. All value flags support `=`. | `0`=PASS / `1`=FAIL / `2`=UNVERIFIED or usage |
| `synthesize` | `synthesize --goal\|-g <flow\|tag> [--from <t1,t2>]... [--format\|-f text\|json\|ire\|mermaid] [--json] [--max-steps <N>] [--max-states <N>] <path>` | `--goal` required. Defaults: `format=text`, `--max-steps 64`, `--max-states 10000` (`> 0`). `--json` sets `format=json`. Value flags support `=`. | `0`=reachable / `1`=unreachable or error / `2`=bounded cutoff or usage |
| `emit-smt` | `emit-smt [-o\|--out <file> \| --out-dir <dir>] [--fn <name>] [--json] <path>` | `-o`/`--out` and `--out-dir` are mutually exclusive. Does not support `=value` syntax. | `0`=success / `1`=error / `2`=usage |
| `scan-purity` | `scan-purity [-o\|--out <file>] [--pkg <import>]... [--src-dir <dir>] [--goroot <dir>] [--waivers <file>] [--go-version <ver>] [--goos <os>] [--goarch <arch>] [--impact] [--json] [pkg...]` | Defaults to the 8 `std/*` packages when no package is given. When `-o`/`--out` is set, returns immediately after writing (no `--impact` output). Only `--out=` and `--pkg=` support `=`. | `0`=success / `1`=scan or write error / `2`=usage |
| `agent-tools` | `agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] [-h\|--help] <path>` | Filters exposed tools by held tags/bindings and guides unlocking steps. Value flags support `=`. | `0`=success or `ALLOWED` / `1`=error or `BLOCKED` / `2`=usage or unknown flow |
| `audit-gaps` | `audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] [-h\|--help] <path>` | `--timeout` is a Go duration (`> 0`); `--max-boundary` defaults to `4` (`> 0`). Value flags support `=`. | `0`=ok / `1`=error or `--fail-on-high` triggered / `2`=usage |
| `witness keygen` | `witness keygen --priv-out <file> --pub-out <file> [--json]` | Generates an Ed25519 key pair. Both `--priv-out` and `--pub-out` are required (supports `=`). | `0`=success / `1`=write error / `2`=usage |
| `witness mint` | `witness mint --key <priv> --tag <Name> --issuer <who> --out <file> [--bound <val>] [--ttl <dur>] [--consumes] [--dir <base>] [--file <rel>]... [--read-file <Schema=rel>]... [--read <Schema.key=json>]... [--proves <expr>] [--json]` | `--key`, `--tag`, and `--out` are required (`--issuer` is also required and exits with `1` on mint error if omitted). `--ttl` is a Go duration (`> 0`). `--dir` defaults to `.` when file flags are used (supports `=`). | `0`=success / `1`=mint error / `2`=usage |
| `witness verify` | `witness verify --pub <pub> [--dir <base>] [--ledger <file>] [--consume] [--expect-tag <Name>] [--expect-bound <Key>] [--json] <ticket.witness.json>` | `--pub` required. `--consume` enforces single-use verification against `--ledger` (supports `=`). | `0`=VALID / `1`=INVALID or read error / `2`=usage |

### Compiled Application Runtime Flags

Executables built via `probatio-ire build` accept the following flags at runtime (including `=value` syntax):

| Flag | Behavior |
| :--- | :--- |
| `--dry-run` | Stages and validates the plan without modifying target files |
| `--plan-out <file>` | Writes Plan JSON to `<file>` (implicitly enables `--dry-run`) |
| `--trace-lock <file>` | Writes a `flow` execution trace JSON file |
| `-- <args...>` | Forwards trailing arguments to `envArg(i)` |

### `probatio-apply` / `probatio-verify`

| Binary | Syntax & Flags | Constraints & Defaults | Exit Codes |
| :--- | :--- | :--- | :--- |
| `probatio-apply` | `probatio-apply [--dir <base-dir>] [--policy <policy.json>] [--rollback-out <file>] [--replay-bin <bin>] [--replay-sha256 <hex>] [--witness-mermaid-out <file>] [--check-only] [--json] [-h\|--help\|help] <plan.json>` | `--dir` defaults to `.`. `--check-only` and `--rollback-out` cannot be combined. `--replay-sha256` requires 64 lowercase hex chars and `--replay-bin`. Value flags support `=`. | `0`=success or help / `1`=validation or apply failure / `2`=usage |
| `probatio-verify` | `probatio-verify [--json] [--purity-lock <file>] [--waivers <file>] [-h\|--help] <module-dir> <manifest.json>` | `--waivers` requires `--purity-lock` (otherwise reports `FAIL`). Supports `--purity-lock=`, `--waivers=`. | `0`=PASS / `1`=FAIL (takes precedence over `INCONCLUSIVE`) / `2`=INCONCLUSIVE / `3`=USAGE |

</details>

<details>
<summary>Syntax Cheat Sheet</summary>

All `.ire` files directly inside the same directory are compiled together automatically (subdirectories are not scanned recursively).

#### Type Definitions (Unions, Refinements, `accept` / `reject`)

```ire
type Theme = "light" | "dark" | "system"
  accept("light")
  reject("blue")

type Port = int where 1..65535
  accept(443, 8080)
  reject(0, 70000)

type Ratio = float64 where 0.0..1.0

type Username = string where nonempty, len(2..32), pattern("^[a-z0-9_-]+$")
```

- **Strings (`string`)**: `nonempty`, `len(min..max)` (UTF-8 rune count, integer bounds only), `pattern("regex")`, `contains("s")`, `prefix("s")`, `suffix("s")`
- **Numbers (`int` = signed 64-bit integer, `float64`)**: `min..max` (inclusive; `int` requires integer bounds, `float64` rejects `NaN`)
- **Literal unions**: `|`-separated string literals or integer literals (no mixing)
- **Runtime parsing**: `Theme.parse(raw)` returns `Result<Theme, Error>`. Widening from a named refined type to its base primitive is automatic; narrowing succeeds automatically only for compile-time-verified literals/constants.

#### Primitives, Collections, `Option` / `Result`

- **Base types**: `Unit`, `string`, `int`, `float64`, `bool`, `bytes`, `uint64`, `Error`, `JsonVal`, `JsonView`
- **Optional**: `T?` (`Some(x)` / `None`). Narrowed automatically to `T` via `if x != None`, `if x == None { return ... }`, and short-circuit conditions.
- **Errors**: `Result<T, Error>` (`Ok(x)` / `Err(error(msg))`). Postfix `?` performs early return in `Result`-returning functions and `flow`s.
- **Collections**: `List<T>` (`.len()`, `.get(i)`, `.append(x)`), `Map<string, V>` (`.len()`, `.get(k)`, `.has(k)`, `.set(k, v)`). Empty literals require type annotations.
- **`struct`**: Immutable records; `s with { field: newVal }` creates an updated copy.
- **Bindings**: `let x = ...` (immutable), `var x = ...` (mutable), top-level `const NAME = ...`.
- **String interpolation**: `"hello ${name}"` (`\$` outputs a literal dollar sign).
- **Control flow**: `if` / `else if` / `else` (statements), `for item in list`, `while cond`, `break`, `continue`, `match` (expression or statement, with exhaustiveness and unreachable-arm checks).

#### `schema` and `flow` (Static & Dynamic Keys)

```ire
schema Config @ "config.json" {
  ui.theme: Theme
  ui.banner: string?
}

entry flow main() -> Result<Unit, Error>
  read Config.ui.theme, Config.ui.banner
  write Config.ui.theme
{
  let theme = Config.ui.theme.get()?
  emit Config.ui.theme.set("dark")
  return Ok(unit())
}
```

- `read Config` / `write Config` grants whole-schema access; dot paths grant key-level access.
- Dynamic reads use `Config.view("ui.theme", ...)?`; dynamic writes/deletes use `emit Config.setDynamic(keyExpr, jsonVal)` / `emit Config.deleteDynamic(keyExpr)`.
- Returning `Err(...)` or panicking in `main` discards the staged `Plan`.

#### Ordering, Value-Bound, and Affine Tags (`tag` / `requires` / `produces` / `consumes`)

```ire
tag GateChecked
tag VersionVerified(target)

flow ensureGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateChecked
{ ... }

flow ensureUpgrade(next: SemVer) -> Result<SemVer, Error>
  read Service.release.version
  produces VersionVerified(next)
{ ... }

flow commitRelease(next: SemVer)
  write Service.release.version
  requires GateChecked, VersionVerified(next)
{ ... }
```

- Supports bare tags, 0-to-N typed/untyped value-bound tags (e.g., `tag RolloutApproved(flag: FlagName, next: Percent)`), predicate-contract tags (`tag GateChecked proves (Flags.freeze == false)`), and single-use affine `consumes Tag` (`entry flow main()` cannot declare unproved `requires`).
- `let alias = next` preserves proofs; `var` reassignment, diverging branch merges, and loop reassignments/writes invalidate them.

#### Go Standard Library Interop (`extern`)

```ire
extern pure fn strings.TrimSpace(s: string) -> string as trimSpace
extern fn os.Getenv(key: string) -> Result<Username, Error> as getUser
```

- Binds non-variadic Go standard library functions with zero returns, single returns, or multi-value lifting via `(T, error)` / `error` (`-> Result<T, Error> from error`) and `(T, bool)` (`-> Option<T> from bool`). `int` converts to and from Go `int` across the boundary.
- Supports `bytes`, `uint64`, `List<T>`, `Map<string, V>`, `opaque type` (deep-clone-verified pointer or value types such as `*"math/big".Int`), Go width annotations (`int64`, `int as rune`), and embedded `import "std/strings"`.
- `probatio-verify` independently audits `extern` signature fidelity, `rt.Copy*` defensive copies, and `extern pure` declarations; `--purity-lock <file>` checks Go version, OS/ARCH, and `$GOROOT/src/<pkg>` SHA-256 digests and fails with `PURITY_LOCK_MISMATCH` on mismatch.

</details>

<details>
<summary>Production-Style Workflow (examples/release_gate)</summary>

End-to-end verification of `emit-go` -> `probatio-verify` -> `plan` -> `trace-check` -> `probatio-apply --check-only` -> `diff`.

bash:

```bash
# 1. Emit isolated Go module and run the independent verifier (0=PASS, 1=FAIL, 2=INCONCLUSIVE)
./probatio-ire emit-go examples/release_gate --out-dir /tmp/rg_mod
./probatio-ire manifest --format json examples/release_gate > /tmp/rg_manifest.json
./probatio-ire manifest --format policy examples/release_gate > /tmp/rg_policy.json
./probatio-verify --json /tmp/rg_mod /tmp/rg_manifest.json

# 2. Generate Plan JSON and Trace JSON without modifying files
(cd examples/release_gate && ../../probatio-ire plan --plan-out /tmp/plan.json --trace-lock /tmp/trace.json . -- release 1.5.0 yuzuko REL-2048)

# 3. Verify flow-level access trace
./probatio-ire trace-check /tmp/trace.json examples/release_gate

# 4. Run independent applier with policy and SHA-256 checks (drop --check-only to apply)
./probatio-apply --dir examples/release_gate --policy /tmp/rg_policy.json --check-only --json /tmp/plan.json

# 5. Diff contract manifests (exits 1 on HIGH expansion)
./probatio-ire diff --fail-on-expand --json /tmp/rg_manifest.json examples/release_gate
```

PowerShell:

```powershell
# 1. Emit isolated Go module and run the independent verifier (0=PASS, 1=FAIL, 2=INCONCLUSIVE)
.\probatio-ire.exe emit-go examples/release_gate --out-dir "$env:TEMP\rg_mod"
.\probatio-ire.exe manifest --format json examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_manifest.json"
.\probatio-ire.exe manifest --format policy examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_policy.json"
.\probatio-verify.exe --json "$env:TEMP\rg_mod" "$env:TEMP\rg_manifest.json"

# 2. Generate Plan JSON and Trace JSON without modifying files
Push-Location examples/release_gate
..\..\probatio-ire.exe plan --plan-out "$env:TEMP\plan.json" --trace-lock "$env:TEMP\trace.json" . -- release 1.5.0 yuzuko REL-2048
Pop-Location

# 3. Verify flow-level access trace
.\probatio-ire.exe trace-check "$env:TEMP\trace.json" examples/release_gate

# 4. Run independent applier with policy and SHA-256 checks (drop --check-only to apply)
.\probatio-apply.exe --dir examples/release_gate --policy "$env:TEMP\rg_policy.json" --check-only --json "$env:TEMP\plan.json"

# 5. Diff contract manifests (exits 1 on HIGH expansion)
.\probatio-ire.exe diff --fail-on-expand --json "$env:TEMP\rg_manifest.json" examples/release_gate
```

</details>

## LICENSE

[MIT](../LICENSE.MIT)
