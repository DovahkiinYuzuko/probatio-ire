# Probatio Ire

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](./LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md) | [WASM Playground (Try in Browser)](https://dovahkiinyuzuko.github.io/probatio-ire/?lang=en)

A Go / WebAssembly domain-core language and compiler toolchain with zero third-party Go module dependencies (Go standard library only), built around the idea: **what if not only variables, but also functions and file I/O had type definitions?** It takes `.ire` sources and statically checks value constraints, purity, I/O capabilities, ordering tags, and arithmetic safety at compile time. Passing programs emit embeddable Go libraries, WebAssembly modules for browsers or Node.js, standalone native executables, or change-plan JSON.

It fits domain cores where missed range checks, skipped procedural steps, or capability drift in automation and AI-agent workflows carry high cost. Safe configuration file updates are one application built on its I/O capability types. Because strict type definitions across variables, functions, and file I/O also pair naturally with formal verification, interval analysis, state-space model checking, and SMT solver integration are included as secondary capabilities.

## Contents

- [File-Free Pure Domain Core](#file-free-pure-domain-core)
- [One Mechanism for State Machines and AI Agent Gates](#one-mechanism-for-state-machines-and-ai-agent-gates)
- [Usage](#usage)
- [Agent Skill](#agent-skill)
- [Name Origin](#name-origin)
- [Bundled Examples and Sample Outputs](#bundled-examples-and-sample-outputs)
- [Detailed Documentation](#detailed-documentation)
- [LICENSE](#license)

## File-Free Pure Domain Core

You can define domain calculation rules with value-refined types (`type`) and pure functions (`fn`) without declaring any external file `schema`. Below are the type definitions and all four pure functions from [`examples/pure_ledger/main.ire`](./examples/pure_ledger/main.ire).

```ire
type Balance = int where 0..10000000
  accept(0, 25000, 10000000)
  reject(-1, 10000001)

type Amount = int where 1..1000000
  accept(1, 15000, 1000000)
  reject(0, -10, 1000001)

type Parts = int where 1..100
  accept(1, 4, 100)
  reject(0, 101)

fn calcRemaining(bal: Balance, amt: Amount) -> int {
  return bal - amt
}

fn calcReceived(bal: Balance, amt: Amount) -> int {
  return bal + amt
}

fn calcPerShare(amt: Amount, parts: Parts) -> int {
  return amt / parts
}

fn checkConservation(beforeA: Balance, beforeB: Balance, afterA: Balance, afterB: Balance) -> bool {
  return (beforeA + beforeB) == (afterA + afterB)
}
```

- Because `Parts` is bounded to `1..100`, the compiler proves `calcPerShare` never divides by zero; together, the bounded domains of `Balance`, `Amount`, and `Parts` prove all five 64-bit integer operations across the four functions never overflow.
- When external Go or JavaScript callers pass out-of-range values (such as `parts = 0` or `amount = 1000001`), the generated boundary wrapper rejects the call before the calculation body executes.

The commands below run and prove the example from a cloned repository root using a local `./probatio-ire` binary (if installed onto `PATH` via [Install](#install), replace `./probatio-ire` with `probatio-ire`). Omit `--solver z3` when the Z3 SMT solver is not installed to run interval analysis and model checking only.

bash:

```bash
./probatio-ire run examples/pure_ledger
./probatio-ire prove --solver z3 examples/pure_ledger
```

PowerShell:

```powershell
.\probatio-ire.exe run examples/pure_ledger
.\probatio-ire.exe prove --solver z3 examples/pure_ledger
```

Actual output of `run` and `prove --solver z3` (full JSON report: [`sample/pure_ledger_prove.json`](./sample/pure_ledger_prove.json)):

```text
remaining=35000 received=40000 perShare=3750 (4 parts)

probatio-ire prove: PASS (examples/pure_ledger)
  model-check: states=1 max_depth=0 bounded=false reachable_tags=0 unreachable_tags=0 reachable_flows=0 unreachable_flows=0 deadlocks=0
  interval int64: proved=5 runtime_checked=0 failed=0
  smt (z3): proved=4 counterexample=0 unverified=0
  checked: declared tag order, affine consumption, and reachability (model-check); int64 interval arithmetic; SMT pure-function VCs (z3)
  not-checked: whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok)
```

From the same `.ire` source, you can emit a zero-dependency Go library or a WebAssembly module (`build --target wasm` also copies `wasm_exec.js` into the output directory unless `--no-wasm-exec` is passed):

bash:

```bash
./probatio-ire emit-go --target lib --package pureledger --module example.com/pureledger --out-dir /tmp/pure_lib examples/pure_ledger
./probatio-ire build --target wasm --js-namespace ProbatioLedger -o /tmp/pure_ledger.wasm examples/pure_ledger
```

PowerShell:

```powershell
.\probatio-ire.exe emit-go --target lib --package pureledger --module example.com/pureledger --out-dir "$env:TEMP\pure_lib" examples/pure_ledger
.\probatio-ire.exe build --target wasm --js-namespace ProbatioLedger -o "$env:TEMP\pure_ledger.wasm" examples/pure_ledger
```

To try `calcPerShare(15000, 0)` boundary rejection and the next two examples without local installation, open the [WASM Playground](https://dovahkiinyuzuko.github.io/probatio-ire/?lang=en).

## One Mechanism for State Machines and AI Agent Gates

Probatio Ire's tag system (`requires`, `produces`, `consumes`, `scoped under`, `terminal`) expresses seemingly unrelated domains—game progression rules and staged capability gates for AI agents—with the exact same type checker and model checker.

### 1. Deadlock-Free Dungeon Escape ([`examples/dungeon_escape/`](./examples/dungeon_escape))

A player lights a torch (`TorchLit`), discovers a hidden passage (`SecretFound scoped under TorchLit`), consumes a single-use brass key (`BrassKey`) to unlock the vault, takes the treasure, and escapes. Consuming `TorchLit` automatically revokes its dependent tag `SecretFound`, so picking up the key in the dark is impossible. Declaring `terminal Escaped` lets `prove` confirm zero protocol-level deadlock states and `synthesize` derive the shortest escape path (sample output: [`sample/dungeon_escape_synthesize.mmd`](./sample/dungeon_escape_synthesize.mmd)).

```mermaid
flowchart LR
  S0["{}"]
  S1["{TorchLit}"]
  S0 -->|"lightTorch()"| S1
  S2["{SecretFound, TorchLit}"]
  S1 -->|"inspectSecretWall()"| S2
  S3["{BrassKey, SecretFound, TorchLit}"]
  S2 -->|"pickupBrassKey()"| S3
  S4["{DoorUnlocked, TorchLit}"]
  S3 -->|"unlockVaultDoor()"| S4
  S5["{TorchLit, TreasureTaken}"]
  S4 -->|"takeTreasure()"| S5
  S6["{Escaped}"]
  S5 -->|"escapeDungeon()"| S6
```

The diagram above is the direct output of the `synthesize` command below:

bash:

```bash
./probatio-ire prove examples/dungeon_escape
./probatio-ire synthesize --goal Escaped --format mermaid examples/dungeon_escape
```

PowerShell:

```powershell
.\probatio-ire.exe prove examples/dungeon_escape
.\probatio-ire.exe synthesize --goal Escaped --format mermaid examples/dungeon_escape
```

### 2. Staged AI Agent Tool Exposure ([`examples/agent_gate/`](./examples/agent_gate))

The same tag mechanism governs an article publishing pipeline. Passing currently held tags to `agent-tools` exposes only the tools whose prerequisites are satisfied as JSON Schema, while blocking unready tools with their missing tags and shortest path to unlock them.

| Held tags (`--held`) | Exposed tools | Blocked tools | Sample output |
| :--- | :--- | :--- | :--- |
| None (initial state) | `inspectDraft` only | `checkEditorialPolicy`, `acceptHumanApproval`, `publishArticle` | [`sample/agent_gate_tools_before.json`](./sample/agent_gate_tools_before.json) |
| `DraftInspected,PolicyPassed,HumanApproved` | All 4 tools (`publishArticle` unlocked) | None | [`sample/agent_gate_tools_after.json`](./sample/agent_gate_tools_after.json) |
| `Published` (after publish) | `inspectDraft` only (all 3 prerequisite tags consumed) | `checkEditorialPolicy`, `acceptHumanApproval`, `publishArticle` | — |

Inspect how exposed tools change across held-tag sets with these commands:

bash:

```bash
./probatio-ire agent-tools --json examples/agent_gate
./probatio-ire agent-tools --held DraftInspected,PolicyPassed,HumanApproved --json examples/agent_gate
```

PowerShell:

```powershell
.\probatio-ire.exe agent-tools --json examples/agent_gate
.\probatio-ire.exe agent-tools --held DraftInspected,PolicyPassed,HumanApproved --json examples/agent_gate
```

## Usage

### Install

Downloads the latest GitHub Releases archive (`probatio-ire`, `probatio-apply`, and `probatio-verify`), verifies its SHA-256 checksum against `checksums.txt`, places the binaries in `$HOME/.probatio/probatio-ire/bin/`, and adds `bin/` to `PATH` without duplicates. The parent directory also holds `LICENSE.MIT`, `README*`, `references/`, `examples/`, `sample/`, and `stdlib/`.

bash:

```bash
curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh | sh
```

PowerShell:

```powershell
irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1 | iex
```

<details>
<summary>Install Options, Uninstall, and Building from Source</summary>

| Goal | macOS / Linux (`sh`) | Windows (`pwsh` / PowerShell) |
| :--- | :--- | :--- |
| Pin a version | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --version v0.1.0` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -Version v0.1.0` |
| Skip `PATH` update | `--no-modify-path` (or `PROBATIO_IRE_NO_MODIFY_PATH=1`) | `-NoModifyPath` (or `$env:PROBATIO_IRE_NO_MODIFY_PATH='1'`) |
| Custom install root | `PROBATIO_IRE_HOME=/path/to/dir` | `$env:PROBATIO_IRE_HOME='C:\path\to\dir'` |
| Uninstall | `--uninstall` | `-Uninstall` |

- You can also pin the version via `PROBATIO_IRE_VERSION`.
- You can also download the scripts directly from GitHub Releases (`https://github.com/DovahkiinYuzuko/probatio-ire/releases/latest/download/install.sh` and `install.ps1`).
- To build from source, use Go 1.27 or later from the repository root (see [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md) for building `probatio-apply` / `probatio-verify` and running the test suite):

bash:

```bash
go build -o probatio-ire ./cmd/probatio-ire
```

PowerShell:

```powershell
go build -o probatio-ire.exe ./cmd/probatio-ire
```

</details>

### Inspect Emitted Go Code

The commands below assume a cloned repository root (if installed onto `PATH`, invoke `probatio-ire` directly). Compile-and-run the file-free [`examples/formal_stdlib/main.ire`](./examples/formal_stdlib/main.ire) with `run`, and inspect emitted Go source with `emit-go` (`emit-go` writes the full output to stdout when `-o` and `--out-dir` are omitted).

bash:

```bash
./probatio-ire run examples/formal_stdlib
./probatio-ire emit-go -o /tmp/formal_stdlib.go examples/formal_stdlib
```

PowerShell:

```powershell
.\probatio-ire.exe run examples/formal_stdlib
.\probatio-ire.exe emit-go -o "$env:TEMP\formal_stdlib.go" examples/formal_stdlib
```

Output of `run`:

```text
deploying on port 8080
total=100 bigSq=81000000000000000000000000000000000000 fmt=100
```

`emit-go` lowers refined types into unexported-field structs (such as `sealed.Probatio_Percent`) and single-use (affine) consumption tags into Go values zeroed immediately on use, with zero third-party module dependencies (full generated file: [`sample/formal_stdlib.go`](./sample/formal_stdlib.go)).

### Application: File I/O Schemas and Safe Change Plans (`plan` / `probatio-apply`)

Adding `schema` declarations grants per-key read/write capabilities on JSON, TOML, YAML, or `.env` files through format-preserving lenses that keep unmanaged keys and comments intact. Try the 3-file [`examples/theme_app/`](./examples/theme_app) example and the 12-violation [`examples/bad_cases/`](./examples/bad_cases) suite.

bash:

```bash
./probatio-ire check examples/theme_app
(cd examples/theme_app && ../../probatio-ire plan . -- dark)
./probatio-ire check --json examples/bad_cases
```

PowerShell:

```powershell
.\probatio-ire.exe check examples/theme_app
Push-Location examples/theme_app
..\..\probatio-ire.exe plan . -- dark
Pop-Location
.\probatio-ire.exe check --json examples/bad_cases
```

- `check examples/theme_app` prints `ok` and exits with `0`.
- `plan` leaves target files untouched and outputs a JSON change plan containing diffs, validation schemas, and witness records (recorded reads and file hashes backing each tag and operation; sample output: [`sample/theme_app_plan.json`](./sample/theme_app_plan.json)). The standalone `probatio-apply` binary applies plans only after verifying policy rules and file hashes.
- `check --json examples/bad_cases` emits 12 structured diagnostics and exits with `1` (full sample: [`sample/bad_cases_diag.json`](./sample/bad_cases_diag.json)).

```json
{
  "ok": false,
  "count": 12,
  "diagnostics": [
    { "code": "E_ACCEPT_FAIL", "category": "code_fix", "symbol": "Mode", ... }
  ]
}
```

### Verification Scope and Dependencies

- **What `prove` verifies**: Model checking of declared tag ordering, single-use (affine) consumption, and reachability; 64-bit integer interval arithmetic; and built-in path-fact verification of `tag ... proves` predicates. Passing `--solver z3` additionally checks pure-function arithmetic verification conditions and discharges predicates not settled by the built-in checker.
- **Bounded search and runtime separation**: Model checking defaults to `--max-steps 64` and `--max-states 10000`, exiting with code `2` (`UNVERIFIED`) when bounds are exceeded. To keep static checks deterministic and side-effect free, `prove` does not inspect live files or decide whether each `flow` returns `Ok` at runtime; those checks belong to `validate`, runtime execution, and `probatio-apply`.
- **Runtime tool dependencies**: `check`, `prove` (without `--solver`), `emit-go`, `plan` (default backend), `agent-tools`, and `synthesize` run as standalone binaries. `build`, mutating `run`, `scan-purity`, and `probatio-verify` invoke Go 1.27+ on `PATH`, and `prove --solver z3` requires an external `z3` binary. Emitted Go libraries and WebAssembly modules themselves have zero external dependencies.
- **Where plain Go is simpler**: Workflows centered on arbitrary network or database I/O, or heavily dynamic untyped schemas, are more straightforward in plain Go. Probatio Ire fits core domain logic where value bounds, capabilities, and step order are enforced statically and embedded into host applications.

## Agent Skill

In **Agent Skills-compatible environments**, you can install the bundled skill ([`skills/probatio-ire/`](./skills/probatio-ire)) so AI agents can operate the `probatio-ire` toolchain. The `probatio-ire`, `probatio-verify`, and `probatio-apply` binaries must already be available on `PATH`.

```bash
npx skills add DovahkiinYuzuko/probatio-ire
```

With this skill installed, AI agents follow the toolchain's safety contracts across three stages:

- Authoring, checking, and proving `.ire` sources (`check` / `diagnose` / `prove`)
- Auditing emitted Go modules independently (`emit-go` + `probatio-verify`)
- Staging and applying change plans (`plan` + `probatio-apply`)

Agents pause for human confirmation before mutating files with `probatio-apply` or when a `contract_change` diagnostic requires expanding capabilities or relaxing type boundaries.

## Name Origin

- **Probatio**: Latin noun meaning "verification, proof, examination", coined while combining `Proba` (imperative: test, prove, approve) and `Stipulatio` (the strict formal contract of Roman law).
- **Ire**: Latin infinitive of `eo` ("to go"), paired with the compilation target **Go**. Future targets in the series follow the same Latin naming convention, such as `Probatio Rubigo` (Rust) or `Probatio Anguis` (Python).

## Bundled Examples and Sample Outputs

| Example | Files | Description | Sample output ([`sample/`](./sample)) |
| :--- | ---: | :--- | :--- |
| [`examples/pure_ledger/`](./examples/pure_ledger) | 1 | File-free pure calculation core (interval analysis, Z3 proof, Go library / WASM output) | [`pure_ledger_prove.json`](./sample/pure_ledger_prove.json) |
| [`examples/dungeon_escape/`](./examples/dungeon_escape) | 4 | `scoped under` revocation, `consumes`, `terminal`, `synthesize` path generation, and TOML / YAML / JSON lenses | [`dungeon_escape_synthesize.mmd`](./sample/dungeon_escape_synthesize.mmd) / [`dungeon_escape_witness.mmd`](./sample/dungeon_escape_witness.mmd) |
| [`examples/agent_gate/`](./examples/agent_gate) | 3 | `agent-tools` tag-gated tool exposure, `proves`, single-use approval consumption, and `.env` + JSON lenses | [`agent_gate_tools_before.json`](./sample/agent_gate_tools_before.json) / [`agent_gate_tools_after.json`](./sample/agent_gate_tools_after.json) |
| [`examples/formal_stdlib/`](./examples/formal_stdlib) | 1 | `consumes`, interval-proved `int64`, `from error`, `BigInt`, and `std/*` reference example | [`formal_stdlib.go`](./sample/formal_stdlib.go) |
| [`examples/theme_app/`](./examples/theme_app) | 3 | Minimal file I/O schema tutorial application | [`theme_app_plan.json`](./sample/theme_app_plan.json) |
| [`examples/release_gate/`](./examples/release_gate) | 7 | Release and feature-flag CLI spanning two files (guide in Japanese: [`examples/release_gate/README.md`](./examples/release_gate/README.md)) | — |
| [`examples/dogfood_baseline/`](./examples/dogfood_baseline) | 5 | CLI gating updates on test and manifest diff results | — |
| [`examples/bad_cases/`](./examples/bad_cases) | 1 | 12 contract violations and structured JSON diagnostics | [`bad_cases_diag.json`](./sample/bad_cases_diag.json) |

Browser playground sources and local build scripts live in [`playground/`](./playground).

## Detailed Documentation

Documentation is split by audience and purpose:

| Document | Contents | Audience |
| :--- | :--- | :--- |
| [`references/en/LANGUAGE.md`](./references/en/LANGUAGE.md) | `.ire` types, constraints, `schema`, `flow`, proof tags, and `extern` | People writing `.ire` |
| [`references/en/CLI.md`](./references/en/CLI.md) | Runtime dependencies, all 17 `probatio-ire` subcommands, `probatio-apply`, and `probatio-verify` flags and exit codes | Operators and CI users |
| [`references/en/ARCHITECTURE.md`](./references/en/ARCHITECTURE.md) | Compilation pipeline, `CoreProgram`, 4-layer isolated modules, `puritycore`, lenses, transactions, trust boundaries, and repository layout | Architects, auditors, and maintainers |
| [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md) | Cloning the repository, building all binaries, running tests, end-to-end workflow walkthrough, and CI/release overview | Contributors and local verifiers |

## LICENSE

[MIT](./LICENSE.MIT)
