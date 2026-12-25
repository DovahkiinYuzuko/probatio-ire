# Probatio Ire

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
[![CI](https://img.shields.io/github/actions/workflow/status/DovahkiinYuzuko/probatio-ire/ci.yml?branch=banana&label=CI&style=flat-square&logo=githubactions&logoColor=white)](https://github.com/DovahkiinYuzuko/probatio-ire/actions/workflows/ci.yml)
[![Lean 4 Paranoid](https://img.shields.io/github/actions/workflow/status/DovahkiinYuzuko/probatio-ire/lean-paranoid.yml?branch=banana&label=Lean%204%20Paranoid&style=flat-square&logo=githubactions&logoColor=white)](https://github.com/DovahkiinYuzuko/probatio-ire/actions/workflows/lean-paranoid.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](./LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

A Go / WebAssembly domain-core language and compiler toolchain with zero third-party Go module dependencies (Go standard library only), built around the idea: **what if not only variables, but also functions and file I/O had type definitions?** It takes `.ire` sources and statically checks value constraints, purity, arithmetic safety, I/O capabilities, and tags describing step prerequisites and consumption order at compile time. Passing programs emit embeddable Go libraries, WebAssembly modules for browsers or Node.js, standalone native executables, or change-plan JSON.

It fits domain cores where you want to prevent missed range checks, skipped procedural steps, or capability drift in automation and AI-agent workflows. Safe configuration file updates are one application built on its I/O capability types. Because strict type definitions across variables, functions, and file I/O seemed like a good fit for formal verification as well, interval analysis, state-space model checking, and SMT solver integration are included as secondary capabilities. An optional Lean 4 formal proof foundation ([`formal/lean/`](./formal/lean)) and standalone kernel checker backing interval arithmetic, DBM, and `QF_BV` checks are also available when building from source.

## Contents

- [Usage](#usage)
- [Combining with Plain Go](#combining-with-plain-go)
- [Requirements, Verification Scope, and Design Constraints](#requirements-verification-scope-and-design-constraints)
- [Agent Skill](#agent-skill)
- [Examples and Sample Outputs](#examples-and-sample-outputs)
- [Detailed Documentation](#detailed-documentation)
- [Name Origin](#name-origin)
- [LICENSE](#license)

## Usage

### Try in Browser (No Install)

To run demos without installing anything, open the [WASM Playground](https://dovahkiinyuzuko.github.io/probatio-ire/?lang=en) in your browser. It runs three live demos: boundary rejection on pure calculations, escape-room state transitions with dependent tag invalidation, and staged AI tool gating.

- Playground sources and local build scripts → [`playground/`](./playground)

### Install

Install the latest release and add it to `PATH` with one command (SHA-256 verification runs automatically during download).

bash:

```bash
curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh | sh
```

PowerShell:

```powershell
irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1 | iex
```

Restart or reload your shell to pick up the `PATH` change (on Windows, the current window updates automatically; restart any other already-open windows).

<details>
<summary>Install Details, Options, Uninstall, and Building from Source</summary>

- Verifies SHA-256 checksums against `checksums.txt`, then installs three binaries: `probatio-ire`, `probatio-apply`, and `probatio-verify`.
- Installs binaries to `$HOME/.probatio/probatio-ire/bin/` on macOS / Linux and `$HOME\.probatio\probatio-ire\bin` on Windows (falling back to `USERPROFILE` or the Windows user profile folder when `HOME` is unset). The parent directory also includes `LICENSE.MIT`, `README.md`, `README.en.md`, `references/`, `examples/`, `sample/`, and `stdlib/`.
- On macOS / Linux, appends a `PATH` block without duplicates to your shell rc file (`.zshrc`, `.bashrc`, `.bash_profile`, `config.fish`, or `.profile`).

| Goal | macOS / Linux (`sh`) | Windows (`pwsh` / PowerShell) |
| :--- | :--- | :--- |
| Pin a version | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --version v0.4.0` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -Version v0.4.0` |
| Skip `PATH` update | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --no-modify-path` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -NoModifyPath` |
| Custom install root | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| PROBATIO_IRE_HOME=/path/to/dir sh` | `$env:PROBATIO_IRE_HOME='C:\path\to\dir'; irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1 \| iex` |
| Uninstall | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --uninstall` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -Uninstall` |

- You can also set `PROBATIO_IRE_VERSION` (pin a version) or `PROBATIO_IRE_NO_MODIFY_PATH=1` (skip `PATH` updates) via environment variables.
- Also published as GitHub Releases assets → [install.sh](https://github.com/DovahkiinYuzuko/probatio-ire/releases/latest/download/install.sh) / [install.ps1](https://github.com/DovahkiinYuzuko/probatio-ire/releases/latest/download/install.ps1)

#### Building from Source

With Go 1.27 or later, build all three binaries from the repository root:

bash:

```bash
go build -o probatio-ire ./cmd/probatio-ire
go build -o probatio-apply ./cmd/probatio-apply
go build -o probatio-verify ./cmd/probatio-verify
```

PowerShell:

```powershell
go build -o probatio-ire.exe ./cmd/probatio-ire
go build -o probatio-apply.exe ./cmd/probatio-apply
go build -o probatio-verify.exe ./cmd/probatio-verify
```

- Test suite and local development workflow → [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md)

</details>

### Verify Installation

Once installed, run `prove` on the bundled example ([`examples/pure_ledger/`](./examples/pure_ledger))—it uses the standalone binary only and runs even without Go installed.

bash:

```bash
probatio-ire prove "$HOME/.probatio/probatio-ire/examples/pure_ledger"
```

PowerShell:

```powershell
probatio-ire prove "$env:USERPROFILE\.probatio\probatio-ire\examples\pure_ledger"
```

<details>
<summary>See example output (PASS confirms the install)</summary>

The parentheses on line 1 show the path you passed.

```text
probatio-ire prove: PASS (examples/pure_ledger)
  model-check: states=1 max_depth=0 bounded=false reachable_tags=0 unreachable_tags=0 reachable_flows=0 unreachable_flows=0 deadlocks=0
  interval int64: proved=5 runtime_checked=0 failed=0
  checked: declared tag order, affine consumption, and reachability (model-check); int64 interval arithmetic
  not-checked: whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok); external SMT solver checks (--solver not set)
```

</details>

If you built from a cloned repository, run `./probatio-ire prove examples/pure_ledger` instead. If you installed into a custom `PROBATIO_IRE_HOME` or set `$env:HOME` separately on Windows, point to that folder.

## Combining with Plain Go

Probatio Ire emits plain Go packages with zero third-party module dependencies. Write only the parts whose value bounds, step order, and file permissions need compile-time checks in `.ire`, then `import` the generated package directly from plain Go code.

[`examples/battle_core/`](./examples/battle_core) puts RPG damage math, a single-use burst tag, and save-file JSON permissions into `.ire`, then calls the generated package from a plain Go program.

**Calling it from plain Go** (excerpt from [`examples/battle_core/main.go`](./examples/battle_core/main.go)):

```go
import "example.com/battlecore"

// 1. Normal combat calculation
dmg, _ := battlecore.CalcDamage(180, 40, 1)
left, _ := battlecore.RemainingHp(300, dmg)

// 2. Out-of-range attack values and zero divisor fail at the boundary before running the body
_, errCheat := battlecore.CalcDamage(99999, 40, 1)
_, errZero := battlecore.CalcDamage(180, 40, 0)

// 3. Stage a save-file change plan in memory without modifying save.json on disk
saveBytes, _ := os.ReadFile("save.json")
res, _ := battlecore.Run(battlecore.RunOptions{
	Files: map[string][]byte{"save.json": saveBytes},
})
```

**Output (`go run .`)**:

```text
normal hit: damage=320 boss_hp_after=0
cheat atk(99999) rejected: atk: Atk value 99999 outside 1..999
zero critDiv(0) rejected: critDiv: CritDiv value 0 outside 1..10
flow stdout: boss defeated! save update staged
staged save changes (2 ops, save.json untouched):
  - boss_hp: 300 -> 0
  - cleared: false -> true
```

- Out-of-range attack values (`atk=99999`) or `critDiv=0` passed from plain Go return an error at the generated boundary before the calculation body runs.
- Passing `save.json` in memory to `battlecore.Run` returns a change-plan JSON for `boss_hp` and `cleared` without modifying the file on disk.
- Because `hero_hp` has no write permission in `save.json`, any code attempting to modify it is rejected at compile time.
- `prove` checks ahead of time that `Charged` is consumed once, `Victory` is reachable with zero deadlocks, and all 4 integer operations cannot overflow or divide by zero.

<details>
<summary>See the .ire rules (excerpt from examples/battle_core/main.ire)</summary>

```ire
type Atk = int where 1..999
  accept(1, 180, 999)
  reject(0, -10, 1000)

type Def = int where 1..999
type CritDiv = int where 1..10
type Hp = int where 0..9999
type Damage = int where 1..9999

schema Save @ "save.json" {
  hero_hp: Hp
  boss_hp: Hp
  cleared: bool
}

tag Charged
tag Victory
terminal Victory

fn calcDamage(atk: Atk, def: Def, critDiv: CritDiv) -> int {
  let base = (atk * 2) / critDiv
  if base > def {
    return base - def
  }
  return 1
}

fn remainingHp(hp: Hp, dmg: Damage) -> int {
  if dmg >= hp {
    return 0
  }
  return hp - dmg
}

// ... (see examples/battle_core/main.ire for flow chargeBurst producing Charged and entry flow main)

flow finishBoss(atk: Atk, def: Def, critDiv: CritDiv) -> Result<Unit, Error>
  read Save.boss_hp
  write Save.boss_hp, Save.cleared
  consumes Charged
  produces Victory
{
  let bossHp = Save.boss_hp.get()?
  let dmg = calcDamage(atk, def, critDiv)
  let nextHp = remainingHp(bossHp, Damage.parse(dmg)?)
  if nextHp > 0 {
    return Err(error("boss still standing: ${nextHp} hp left"))
  }
  emit Save.boss_hp.set(0)
  emit Save.cleared.set(true)
  return Ok(unit())
}
```

</details>

<details>
<summary>Commands to run it locally and prove output</summary>

Run these from the root of a cloned repository (same commands on bash and PowerShell; the final `go run .` needs Go 1.27+; `emit-go` silently generates `examples/battle_core/gen/battlecore`):

```bash
probatio-ire prove examples/battle_core
probatio-ire emit-go --target lib --package battlecore --module example.com/battlecore --out-dir examples/battle_core/gen/battlecore examples/battle_core
cd examples/battle_core
go run .
```

`prove` output:

```text
probatio-ire prove: PASS (examples/battle_core)
  model-check: states=4 max_depth=3 bounded=false reachable_tags=2 unreachable_tags=0 reachable_flows=2 unreachable_flows=0 deadlocks=0 terminal_states=1
  interval int64: proved=4 runtime_checked=0 failed=0
  checked: declared tag order, affine consumption, and reachability (model-check); int64 interval arithmetic
  not-checked: whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok); external SMT solver checks (--solver not set)
```

</details>

- `.ire` syntax for types, constraints, `schema`, and tags → [`references/en/LANGUAGE.md`](./references/en/LANGUAGE.md)
- Emitting WebAssembly modules and optional Z3 checks (`prove --solver z3`) → [`references/en/CLI.md`](./references/en/CLI.md)

## Requirements, Verification Scope, and Design Constraints

| Requirement | Commands / Conditions |
| :--- | :--- |
| Standalone binary only | `check`, `prove`, `audit-gaps`, `diagnose` (all without `--solver`), `emit-go`, `validate`, `manifest`, `diff`, `trace-check`, `synthesize`, `emit-smt`, `agent-tools`, `witness`, and `probatio-apply` (without `--replay-bin`) |
| Go 1.27+ conditionally | `plan` and `run --dry-run` (no Go needed when the built-in interpreter covers the external functions used; needs Go only with `--backend=go` or an unsupported external function) |
| Go 1.27+ on `PATH` | `build`, plain `run` (without `--dry-run` or `--plan-out`), `scan-purity`, `probatio-verify`, and building or running emitted Go libraries |
| External solver (e.g., `z3`) | `prove`, `check`, `audit-gaps`, or `diagnose` when `--solver <bin>` is passed |
| Optional Lean 4 (`v4.37.1`) + source build | `prove --solver lean_bv`, `emit-go --arith-cert-out` with `probatio-verify --arith-cert --lean-kernel` (`formal/lean/` and `probatio-lean-kernel` are not bundled in release archives; clone and run `lake build` — see [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md) and [`references/en/CLI.md`](./references/en/CLI.md)) |

Emitted Go libraries and WebAssembly modules themselves have zero third-party Go module dependencies (running WebAssembly in a browser or Node.js uses Go's standard `wasm_exec.js` loader).

### Static vs. Runtime Verification Boundary

**Live file data and runtime outcomes**: At compile time, `prove` checks declared tag transitions and integer intervals, but does not inspect live external file contents or decide whether each `flow` returns `Ok` at runtime. Keeping compile-time proofs focused on declared contracts—separate from runtime inputs and file contents—avoids recompiling or analyzing full runtime execution paths whenever a config file or input changes. Live file validation is handled by `validate`, dry-run execution and plan staging by `plan` (or `run --dry-run`), and pre-apply policy checks plus atomic writes by `probatio-apply`.

**Bounded state-space search**: Model checking runs with default limits of 64 steps and 10,000 states, stopping with `UNVERIFIED` (exit code `2`) if a graph exceeds them. Bounding the search caps compile-time cost and prevents state explosion from hanging compilation. For state graphs exceeding those defaults, raise the limits with `--max-steps` and `--max-states`.

- Search limit flags and exit codes → [`references/en/CLI.md`](./references/en/CLI.md)

### Why Network, Database, and Dynamic Schemas Stay Outside `.ire`

`.ire` schemas cover statically typed JSON, YAML, TOML, and `.env` files only; arbitrary network I/O, database access, and data whose structure is unknown until runtime cannot be written directly in `.ire`. To verify field-level types and guarantee at compile time that no side effects occur outside declared I/O capabilities, `.ire` limits data structures and side-effect paths to static schemas and allowlisted external functions (`extern`). For applications that need networking, databases, or UI, keep only the parts requiring static range, order, and permission checks in `.ire` and emit them with `emit-go --target lib`. Write the surrounding I/O and dynamic logic in plain Go, as shown in [`examples/battle_core/`](./examples/battle_core) above.

- 4-layer isolated codegen and trust boundaries → [`references/en/ARCHITECTURE.md`](./references/en/ARCHITECTURE.md)

## Agent Skill

Once the tools are installed, you can also add [`skills/probatio-ire/`](./skills/probatio-ire) in any Agent Skills-compatible environment so your AI agent can use them directly:

```bash
npx skills add DovahkiinYuzuko/probatio-ire
```

With the skill installed, the agent follows three stages:

- Write `.ire` sources and run static checks and proofs (`check` / `diagnose` / `prove`)
- Independently verify the emitted Go code (`emit-go` + `probatio-verify`)
- Stage a change plan and apply it with policy checks (`plan` + `probatio-apply`)

The skill instructs the agent to stop and ask for human confirmation before modifying real files or whenever loosening a type bound or I/O permission is required.

- Full skill specification → [`skills/probatio-ire/SKILL.md`](./skills/probatio-ire/SKILL.md)

## Examples and Sample Outputs

Other examples and verified outputs live in `examples/` and `sample/`.

| Example | Files | Description | Sample output ([`sample/`](./sample)) |
| :--- | ---: | :--- | :--- |
| [`examples/battle_core/`](./examples/battle_core) | 4 | RPG combat math, single-use burst tag, and save-file JSON permissions in `.ire`, called from a plain Go app | — |
| [`examples/pure_ledger/`](./examples/pure_ledger) | 1 | File-free pure calculation core (interval analysis, Z3 proof, Go library / WASM output) | [`pure_ledger_prove.json`](./sample/pure_ledger_prove.json) |
| [`examples/dungeon_escape/`](./examples/dungeon_escape) | 4 | Escape-room progression rules, dependent state invalidation, shortest-path synthesis, and 3-format config editing | [`dungeon_escape_synthesize.mmd`](./sample/dungeon_escape_synthesize.mmd) / [`dungeon_escape_witness.mmd`](./sample/dungeon_escape_witness.mmd) |
| [`examples/agent_gate/`](./examples/agent_gate) | 3 | Article publishing gate that narrows which tools an AI agent sees based on held tags | [`agent_gate_tools_before.json`](./sample/agent_gate_tools_before.json) / [`agent_gate_tools_after.json`](./sample/agent_gate_tools_after.json) |
| [`examples/formal_stdlib/`](./examples/formal_stdlib) | 1 | Standard library, arbitrary-precision integers (`BigInt`), approval consumption, and emitted Go code reference | [`formal_stdlib.go`](./sample/formal_stdlib.go) |
| [`examples/theme_app/`](./examples/theme_app) | 3 | 3-file starter app that stages configuration change plans | [`theme_app_plan.json`](./sample/theme_app_plan.json) |
| [`examples/release_gate/`](./examples/release_gate) | 7 | Release and feature-flag CLI spanning two files (guide in Japanese: [`examples/release_gate/README.md`](./examples/release_gate/README.md)) | — |
| [`examples/dogfood_baseline/`](./examples/dogfood_baseline) | 5 | CLI gating updates on test and manifest diff results | — |
| [`examples/bad_cases/`](./examples/bad_cases) | 1 | 12 contract violations and structured JSON diagnostics | [`bad_cases_diag.json`](./sample/bad_cases_diag.json) |

- Browser playground sources and local build scripts → [`playground/`](./playground)

## Detailed Documentation

Documentation is split into four guides by purpose:

| Document | Contents | Audience |
| :--- | :--- | :--- |
| [`references/en/LANGUAGE.md`](./references/en/LANGUAGE.md) | Language spec (types, constraints, file I/O schemas, step tags, external functions, diagnostic categories) | People writing `.ire` |
| [`references/en/CLI.md`](./references/en/CLI.md) | All 17 subcommands, companion binary flags, search limits, exit codes, and runtime dependencies | Operators and CI users |
| [`references/en/ARCHITECTURE.md`](./references/en/ARCHITECTURE.md) | Compilation pipeline, 4-layer isolated code generation, purity analysis, trust boundaries, and repository layout | Architects, auditors, and maintainers |
| [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md) | Cloning the repository, building all binaries, running tests, workflow walkthrough, and CI/release setup | Contributors and local verifiers |

## Name Origin

- **Probatio**: Latin noun meaning "verification, proof, examination", coined while combining `Proba` (imperative: test, prove, approve) and `Stipulatio` (the strict formal contract of Roman law).
- **Ire**: Latin infinitive of `eo` ("to go"), paired with the compilation target **Go**. Future targets in the series follow the same Latin naming convention, such as `Probatio Rubigo` (rust -> Rust) or `Probatio Anguis` (snake -> Python).

## LICENSE

[MIT](./LICENSE.MIT)
