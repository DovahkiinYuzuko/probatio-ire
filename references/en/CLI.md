# Probatio Ire CLI Reference

← [README](../../README.en.md) | [日本語](../ja/CLI.md)

This document lists the runtime dependencies, subcommands, flag constraints, defaults, and exit codes for `probatio-ire`, `probatio-apply`, `probatio-verify`, and compiled executables.

## Contents

- [Runtime Dependencies](#runtime-dependencies)
- [`probatio-ire` Subcommands](#probatio-ire-subcommands)
- [Compiled Application Runtime Flags](#compiled-application-runtime-flags)
- [`probatio-apply`](#probatio-apply)
- [`probatio-verify`](#probatio-verify)
- [Example Inputs, Outputs, and Exit Codes](#example-inputs-outputs-and-exit-codes)
- [Related Documentation](#related-documentation)

## Runtime Dependencies

The root `go.mod` depends only on the Go standard library, while individual subcommands differ in whether they invoke external `go` tools or an SMT solver at runtime.

| Category | Commands | Runtime External Dependencies |
| :--- | :--- | :--- |
| **Standalone binary** | `probatio-ire`: `check` (without `--solver`), `emit-go`, `plan` / `run --dry-run` (default `--backend=auto` when only supported stdlib `extern`s are used), `validate`, `manifest`, `diff`, `trace-check`, `prove` (built-in checks only), `synthesize`, `emit-smt`, `agent-tools`, `audit-gaps` (without `--solver`), `diagnose` (without `--solver`), `witness`<br>`probatio-apply` (without `--replay-bin`) | None |
| **Requires Go 1.27+** | `probatio-ire`: `build`, `run` (mutating runs, `--backend=go`, or unsupported `extern` fallback), `plan` (`--backend=go` or unsupported `extern` fallback), `scan-purity`<br>`probatio-verify` | Invokes `go build` / `go list` / `go env` (reads `$GOROOT/src` for `scan-purity` and `--purity-lock`) |
| **Optional external Z3** | `probatio-ire`: `check --solver <bin>`, `prove --solver <bin>`, `audit-gaps --solver <bin>`, `diagnose --solver <bin>` | Specified `z3` binary (or [tools/pyz3shim](../../tools/pyz3shim/README.en.md)) |
| **Optional Lean 4 (`v4.37.1`) + source build** | `probatio-ire`: `prove --solver lean_bv`<br>`probatio-verify`: `--arith-cert <file> [--lean-kernel <file>]` | Pinned Lean 4 (`formal/lean/lean-toolchain`) and `lake build` artifacts (`formal/lean/`, `probatio-lean-kernel`; not bundled in release archives) |

## `probatio-ire` Subcommands

- Invoking `probatio-ire` with no arguments or an unknown subcommand exits with `2`; top-level `-h`, `--help`, and `help` exit with `0`.
- Only `agent-tools`, `audit-gaps`, `diagnose`, and `witness` implement subcommand-level `-h` / `--help` (`witness keygen` / `mint` / `verify` and all other subcommands treat them as unknown flags and exit with `2`).
- Value-taking long flags support `--flag=value` by default; only exceptions are listed per row.
- Diagnostic categories (`code_fix` / `contract_change` / `internal_compiler_error`) are documented in [`references/en/LANGUAGE.md`](./LANGUAGE.md#structured-diagnostic-categories).

### Build, Check, and Execution

| Subcommand | Syntax & Flags | Defaults, Ranges & Exceptions | Exit Codes |
| :--- | :--- | :--- | :--- |
| `check` | `check [--json] [--require-proof] [--solver <bin>] <path>` | `--require-proof` defaults to `false`. `UNVERIFIED` emits warnings only unless `--require-proof` is set. | `0`=OK<br>`1`=diagnostic, `COUNTEREXAMPLE`, or `UNVERIFIED` with `--require-proof`<br>`2`=usage |
| `emit-go` | `emit-go [-o\|--out <file> \| --out-dir <dir>] [--package <name>] [--module <path>] [--target <cli\|lib\|wasm>] [--js-namespace <name>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--arith-cert-out <file>] [--json] <path>` | `--target` defaults to `cli` (`lib` emits an embeddable Go library; `wasm` emits a WASM bridge). `--target lib` requires a non-`main` `--package <name>`. `--module` sets the generated `go.mod` path, and `--js-namespace` sets the global JS object name for `wasm`. `--arith-cert-out` writes an interval/DBM arithmetic certificate JSON. Writes `main.go` to stdout when omitted (`<package>.go` alone for `--target lib`; use `--out-dir` for complete multi-file modules). `-o`/`--out` and `--out-dir` are mutually exclusive. `--out=` is not supported. | `0`=success<br>`1`=pubkey read, diagnostic, or write error<br>`2`=usage |
| `build` | `build [-o\|--out <bin>] [--target <cli\|wasm>] [--module <path>] [--js-namespace <name>] [--no-wasm-exec] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>` | `--target` defaults to `cli` (`wasm` compiles a `.wasm` binary with `GOOS=js GOARCH=wasm` and copies `wasm_exec.js` alongside it unless `--no-wasm-exec` is set). Defaults to the input basename (`probatio-ire-app` for `.`, auto-appends `.wasm` for `wasm` or `.exe` for Windows `cli`). `--out=` is not supported. | `0`=success<br>`1`=pubkey read, build, or diagnostic error<br>`2`=usage |
| `run` | `run [--dry-run] [--plan-out <file>] [--backend <auto\|eval\|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]` | `--plan-out` implies `--dry-run`. `--backend` defaults to `auto` (uses zero-build Core IR evaluation for `--dry-run`/`--plan-out` and falls back to Go compilation only for unsupported `extern`s; mutating `run` always uses compiled Go binaries and rejects `--backend=eval` with exit `2`; `--backend=eval` fails with exit `1` on unsupported `extern`s). `--trace-lock` writes a trace JSON consumed by `trace-check`. | `1`=pubkey read, compile, or unsupported `extern` error<br>`2`=usage or invalid `--backend`<br>runtime app exit code |
| `plan` | `plan [-o\|--out\|--plan-out <file>] [--backend <auto\|eval\|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]` | Shorthand for `run --dry-run`. Default `--backend=auto` prioritizes zero-build Core IR execution (falling back to Go build only for unsupported `extern`s). `-o`/`--out` alias `--plan-out` (`-o=`/`--out=` are not supported). Prints Plan JSON to stdout when omitted. | `1`=error<br>`2`=usage or invalid `--backend`<br>runtime app exit code |
| `validate` | `validate [--data <file>] [--json] <path>` | Supports JSON (default), `.env`, `.toml`, and `.yaml`/`.yml`. Fails when 0 schemas exist; `--data` requires exactly 1 schema. | `0`=ok<br>`1`=validation error<br>`2`=usage |

### Contracts, Diffs, and Integrated Diagnostics

| Subcommand | Syntax & Flags | Defaults, Ranges & Exceptions | Exit Codes |
| :--- | :--- | :--- | :--- |
| `manifest` | `manifest [--format\|-f json\|text\|mermaid\|policy\|dag\|dag-json\|tools-schema] [--baseline-manifest <manifest.json>] [--binary <bin>] [--binary-sha256 <hex>] [--require-tag <TagA,TagB>]... [--json] <path>` | Default `format=text`. `--json` overrides format to `json`. Formats: `policy` (for `probatio-apply`), `dag`/`dag-json` (tag dependency graph), `tools-schema` (agent tool schema). `--binary`, `--binary-sha256`, and `--require-tag` require `--format policy`. `--binary-sha256` must be 64 lowercase hex chars. `-f=` is not supported. | `0`=success<br>`1`=hash error/mismatch, diagnostic, baseline relaxation, undeclared tag, or output error<br>`2`=usage or unknown format |
| `diff` | `diff [--fail-on-expand] [--fail-on-relax] [--json] <old-manifest.json> <path>` | Orders changes `HIGH` / `MEDIUM` / `LOW`. `--fail-on-expand` fails on `HIGH` expansion; `--fail-on-relax` fails on contract relaxation (monotonic lock violation). | `0`=ok<br>`1`=read/diagnostic error or gate triggered<br>`2`=usage |
| `trace-check` | `trace-check [--quiet-unused] [--json] <trace-lock.json> <path>` | Strictly parses ordered events from `--trace-lock` against `flow` capabilities. | `0`=match<br>`1`=mismatch, read, or diagnostic error<br>`2`=usage |
| `audit-gaps` | `audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] [-h\|--help] <path>` | `--timeout` is a Go duration (`> 0`); `--max-boundary` defaults to `4` (`> 0`). Values `<= 0` exit with `2`. | `0`=ok<br>`1`=diagnostic error or `--fail-on-high` triggered<br>`2`=usage |
| `diagnose` | `diagnose [--baseline\|--baseline-manifest <manifest.json>] [--solver <bin>] [--timeout <dur>] [--max-steps <N>] [--max-states <N>] [--max-boundary <N>] [--no-fail-on-high] [--json] [-h\|--help] <path>` | One-pass report combining `check`, `prove`, `audit-gaps`, and `manifest diff` monotonic lock. Defaults: `--max-steps 64`, `--max-states 10000` (both `> 0`); `--timeout` (Go duration) and `--max-boundary` (matching `audit-gaps`) must also be `> 0` (`<= 0` exits with `2`). Fails on high gaps unless `--no-fail-on-high` is set. | `0`=PASS<br>`1`=FAIL or error<br>`2`=UNVERIFIED or usage |

### Proofs, Synthesis, and External Boundaries

| Subcommand | Syntax & Flags | Defaults, Ranges & Exceptions | Exit Codes |
| :--- | :--- | :--- | :--- |
| `prove` | `prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--proof-lock-sign-key <priv.json>] [--goal <flow\|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>` | Defaults: `--max-steps 64`, `--max-states 10000` (both `> 0`). Passing `--solver lean_bv` cross-checks `QF_BV` proofs via Lean 4 (`bv_decide`; requires Lean 4 and a source checkout). `--forbid` cannot be empty. `--proof-lock-out` requires `--solver`; `--proof-lock-sign-key` requires `--proof-lock-out`. Output explicitly lists verified scope (`checked`: declared tag order, affine consumption, reachability, int64 interval arithmetic, plus `tag ... proves` / SMT when active) and unverified scope (`not-checked`: whether each `flow` can succeed with `Ok` at runtime, plus external SMT when `--solver` is unset; `scope.checked` / `scope.not_checked` in `--json`). | `0`=PASS<br>`1`=FAIL or fatal error<br>`2`=UNVERIFIED or usage |
| `synthesize` | `synthesize --goal\|-g <flow\|tag> [--from <t1,t2>]... [--format\|-f text\|json\|ire\|mermaid] [--json] [--max-steps <N>] [--max-states <N>] <path>` | `--goal` required. Defaults: `format=text`, `--max-steps 64`, `--max-states 10000` (both `> 0`). `--json` sets `format=json`. `-g=` and `-f=` are not supported. | `0`=reachable<br>`1`=unreachable or error<br>`2`=search limit reached or usage |
| `emit-smt` | `emit-smt [-o\|--out <file> \| --out-dir <dir>] [--fn <name>] [--json] <path>` | `-o`/`--out` and `--out-dir` are mutually exclusive. Does not support `=value` syntax. | `0`=success<br>`1`=error<br>`2`=usage |
| `scan-purity` | `scan-purity [-o\|--out <file>] [--pkg <import>]... [--src-dir <dir>] [--goroot <dir>] [--waivers <file>] [--go-version <ver>] [--goos <os>] [--goarch <arch>] [--impact] [--json] [pkg...]` | Defaults to the 8 `std/*` packages (`bytes`, `math`, `math/big`, `math/bits`, `path`, `strconv`, `strings`, `unicode/utf8`). When `-o`/`--out` is set, exits immediately after writing without `--impact` output. Only `--out=` and `--pkg=` support `=`. | `0`=success<br>`1`=scan or write error<br>`2`=usage |
| `agent-tools` | `agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] [-h\|--help] <path>` | Filters exposed tools by held tags/bindings; `--check-call` returns `ALLOWED` or `BLOCKED`. | `0`=success or `ALLOWED`<br>`1`=diagnostic error or `BLOCKED`<br>`2`=usage or unknown flow |

### Detached Tickets (`witness`)

| Subcommand | Syntax & Flags | Defaults, Ranges & Constraints | Exit Codes |
| :--- | :--- | :--- | :--- |
| `witness keygen` | `witness keygen --priv-out <file> --pub-out <file> [--json]` | Generates an Ed25519 key pair (including `key_id`). Both `--priv-out` and `--pub-out` are required. | `0`=success<br>`1`=generation or write error<br>`2`=usage |
| `witness mint` | `witness mint --key <priv> --tag <Name> --issuer <who> --out <ticket.witness.json> [--bound <val>] [--ttl <dur>] [--consumes] [--dir <base>] [--file <rel>]... [--read-file <Schema=rel>]... [--read <Schema.key=json>]... [--proves <expr>] [--json]` | `--key`, `--tag`, and `--out` are required (exit `2` if omitted). `--issuer` is enforced during minting (exit `1` if omitted). `--ttl` is a Go duration (`> 0`). `--dir` defaults to `.` when file flags are set. | `0`=success<br>`1`=key load, mint, or write error<br>`2`=usage |
| `witness verify` | `witness verify --pub <pub> [--dir <base>] [--ledger <file>] [--consume] [--expect-tag <Name>] [--expect-bound <Key>] [--json] <ticket.witness.json>` | `--pub` and one ticket path are required. `--dir` defaults to `.` when the ticket contains `Files` or `ReadFiles`. `--consume` checks single-use consumption via `--ledger`. | `0`=VALID<br>`1`=INVALID or read error<br>`2`=usage |

## Compiled Application Runtime Flags

Executables built with `probatio-ire build` accept the following flags at runtime (including `=value` syntax):

| Flag | Behavior |
| :--- | :--- |
| `--dry-run` | Stages and validates the plan without modifying target files |
| `--plan-out <file>` | Writes Plan JSON to `<file>` (implicitly enables `--dry-run`) |
| `--trace-lock <file>` | Writes a `flow` execution trace JSON file consumed by `probatio-ire trace-check` |
| `-- <args...>` | Forwards trailing arguments to `envArg(i)` |

## `probatio-apply`

Standalone binary that imports zero `probatio-ire/internal/*` packages. All value-taking long flags support `=value`.

```text
probatio-apply [--policy <policy.json> | --allow-no-policy] [--baseline-policy <old-policy.json>]
  [--dir <base-dir>] [--rollback] [--rollback-out <inverse.json>]
  [--rebase] [--rebase-after <prior-or-rollback.json>]
  [--replay-bin <bin>] [--replay-sha256 <hex>]
  [--witness-mermaid-out <file.mmd>] [--check-only] [--json] [-h|--help|help]
  <plan.json> [plan2.json ...]
```

| Flag | Requirement / Default | Role |
| :--- | :--- | :--- |
| `--policy <policy.json>` | **Required by default** | Verification policy (`policy_version: 2` and `allowed_files` required; unknown keys rejected; `schemas` required when the plan touches files). |
| `--allow-no-policy` | Default `false` | Explicitly allows omitting `--policy` (local development). |
| `--baseline-policy <file>` | Optional | Enforces monotonic non-relaxation lock against a prior policy. |
| `--dir <base-dir>` | Default `.` | Target base directory. |
| `--rollback` / `--rollback-out <file>` | Default `false` / optional | Applies an inverse plan / writes an inverse plan before applying. |
| `--rebase` / `--rebase-after <file>` | Default `false` / optional | Checks multi-plan conflicts and composed two-state invariants (Proof-Preserving Rebase). |
| `--replay-bin <bin>` / `--replay-sha256 <hex>` | Optional | Re-executes the target binary under a minimal environment. `--replay-sha256` must be 64 lowercase hex chars. |
| `--witness-mermaid-out <file.mmd>` | Optional | Emits the witness graph in Mermaid format. |
| `--check-only` / `--json` | Default `false` | Validates without writing / emits JSON output. |

- **Mutual exclusion and conditional requirements**:
  - `--rollback`, `--rebase`, and `--rebase-after` are mutually exclusive (exit **`2`**). `--rebase` requires at least 2 plan arguments; `--rebase-after` requires 1 (exit **`2`**).
  - `--check-only` conflicts with `--rollback-out`; `--witness-mermaid-out` conflicts with `--rebase` and `--rebase-after` (exit **`1`**).
  - `--baseline-policy` requires `--policy`. `--replay-sha256` requires `--replay-bin`. When `policy.binary_sha256` is pinned, `--replay-bin` is required; when `policy.deterministic == false`, `--replay-bin` is rejected (all exit **`1`**).
- **Exit codes**: `0`=success or help, `1`=validation/apply failure (including missing `--policy` and the conflicts/conditional errors above), `2`=usage or conflicting `--rollback`/`--rebase`/`--rebase-after`.

## `probatio-verify`

Standalone binary that imports zero `probatio-ire/internal/*` packages.

```text
probatio-verify [--json] [--purity-lock <file>] [--waivers <file>] [--arith-cert <file> [--lean-kernel <file>]] [-h|--help] <module-dir> <manifest.json>
```

| Flag / Argument | Constraint | Role |
| :--- | :--- | :--- |
| `<module-dir> <manifest.json>` | 2 positional args required | Emitted module from `emit-go --out-dir` and matching manifest. |
| `--purity-lock <file>` | Optional (`=` supported) | Independently re-analyzes `$GOROOT/src` (AST import closure). |
| `--waivers <file>` | Optional (`=` supported) | Requires `--purity-lock` (otherwise fails with `WAIVERS_WITHOUT_LOCK`). |
| `--arith-cert <file>` | Optional (`=` supported) | Independently verifies an arithmetic certificate JSON produced by `emit-go --arith-cert-out`. |
| `--lean-kernel <file>` | Optional (`=` supported) | Requires `--arith-cert`. Explicitly specifies the `probatio-lean-kernel` binary path (built from source). |
| `--json` | Default `false` | Emits the audit report as structured JSON. |

- **Exit codes**: `0`=PASS, `1`=FAIL (takes precedence over `INCONCLUSIVE`), `2`=INCONCLUSIVE, `3`=USAGE.

## Example Inputs, Outputs, and Exit Codes

Valid check (no contract violations):

```text
Input: probatio-ire check examples/theme_app
Output: ok
Exit code: 0
```

Contract violations (12 structured diagnostics):

```text
Input: probatio-ire check --json examples/bad_cases
Output: {"ok": false, "count": 12, "diagnostics": [ ... ]}  (full sample: sample/bad_cases_diag.json)
Exit code: 1
```

Missing required policy:

```text
Input: probatio-apply plan.json  (neither --policy nor --allow-no-policy passed)
Result: stops before applying with a missing-policy error
Exit code: 1 (usage or conflicting --rollback/--rebase/--rebase-after return 2)
```

## Related Documentation

- `.ire` types, syntax, proof tags, and `extern`: [`references/en/LANGUAGE.md`](./LANGUAGE.md)
- Internal architecture and trust boundaries: [`references/en/ARCHITECTURE.md`](./ARCHITECTURE.md)
- Building, testing, and workflow walkthrough: [`docs/DEVELOPMENT.en.md`](../../docs/DEVELOPMENT.en.md)
