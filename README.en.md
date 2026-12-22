# Probatio Ire

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](./LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

A language and compiler toolchain targeting Go 1.27, built around the idea: **what if not only variables, but also functions and file I/O had type definitions?** It takes `.ire` sources and target configuration files and statically checks value constraints, purity, I/O capabilities, ordering tags, and arithmetic safety. Passing programs emit isolated Go modules, native executables, or change-plan JSON. It fits workflows where manual checks or ad-hoc config scripts risk missed validation, capability drift, or partial file corruption.

Because strict type definitions across variables, functions, and file I/O also pair naturally with formal verification, features such as interval analysis, model checking, and SMT solver integration are included as secondary capabilities.

## Contents

- [What You Can Write](#what-you-can-write)
- [Usage](#usage)
- [Agent Skill](#agent-skill)
- [Name Origin](#name-origin)
- [Bundled Examples and Sample Outputs](#bundled-examples-and-sample-outputs)
- [Detailed Documentation](#detailed-documentation)
- [LICENSE](#license)

## What You Can Write

Value-refined types (`type`), file schemas (`schema`), pure functions (`fn`), and capability-bearing procedures with ordering tags (`flow`) all live in one syntax.

```ire
type Theme = "light" | "dark"
type Port  = int where 1..65535

schema Config @ "config.json" {
  ui.theme: Theme
  server.port: Port
}

tag Validated

fn formatPort(p: Port) -> string {
  return "port=${p}"
}

flow checkTheme() -> Result<Theme, Error>
  read Config.ui.theme
  produces Validated
{
  return Ok(Config.ui.theme.get()?)
}

entry flow main() -> Result<Unit, Error>
  read Config.ui.theme, Config.server.port
  write Config.ui.theme
{
  let _ = checkTheme()?
  let p = Config.server.port.get()?
  print(formatPort(p))
  emit Config.ui.theme.set("dark")
  return Ok(unit())
}
```

## Usage

### 1. Install

Downloads the latest GitHub Releases archive (`probatio-ire`, `probatio-apply`, and `probatio-verify`), verifies its SHA-256 checksum against `checksums.txt`, installs binaries under `$HOME/.probatio/probatio-ire/bin/` (with `LICENSE.MIT` and `README*` in the parent directory), and adds `bin/` to `PATH` without duplicating entries.

bash:

```bash
curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh | sh
```

PowerShell:

```powershell
irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1 | iex
```

<details>
<summary>Options and Uninstall</summary>

| Goal | macOS / Linux (`sh`) | Windows (`pwsh` / PowerShell) |
| :--- | :--- | :--- |
| Pin a version | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --version v0.1.0` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -Version v0.1.0` |
| Skip `PATH` update | `--no-modify-path` (or `PROBATIO_IRE_NO_MODIFY_PATH=1`) | `-NoModifyPath` (or `$env:PROBATIO_IRE_NO_MODIFY_PATH='1'`) |
| Custom install root | `PROBATIO_IRE_HOME=/path/to/dir` | `$env:PROBATIO_IRE_HOME='C:\path\to\dir'` |
| Uninstall | `--uninstall` | `-Uninstall` |

- You can also pin the version via `PROBATIO_IRE_VERSION`.
- You can also download the scripts directly from GitHub Releases (`https://github.com/DovahkiinYuzuko/probatio-ire/releases/latest/download/install.sh` and `install.ps1`).

</details>

### 2. Build (from source)

Build the `probatio-ire` compiler. For building the companion `probatio-apply` and `probatio-verify` binaries and running tests, see [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md).

bash:

```bash
go build -o probatio-ire ./cmd/probatio-ire
```

PowerShell:

```powershell
go build -o probatio-ire.exe ./cmd/probatio-ire
```

### 3. Compile `.ire` to Go and Run It

Compile-and-run [`examples/formal_stdlib/main.ire`](./examples/formal_stdlib/main.ire) (which needs no config file) with `run`, and inspect emitted Go source with `emit-go` (`emit-go` writes the full output to stdout when `-o` is omitted).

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

<details>
<summary>Overview of emitted Go code (full output in sample/formal_stdlib.go)</summary>

`emit-go` lowers refined types into unexported-field structs (such as `sealed.Probatio_Percent`) and affine-consumed tags into Go values zeroed immediately on use. The full generated Go file is saved in [`sample/formal_stdlib.go`](./sample/formal_stdlib.go).

</details>

### 4. Checking File I/O Schemas and Staging Plans

Run static checks (`check`) and dry-run plan generation (`plan`) on the 3-file [`examples/theme_app/`](./examples/theme_app) example, or inspect contract violations on [`examples/bad_cases/`](./examples/bad_cases).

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
- `plan` leaves target files untouched and outputs a JSON change plan with validation schemas and witness records (sample output: [`sample/theme_app_plan.json`](./sample/theme_app_plan.json)).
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

## Agent Skill

In **Agent Skills-compatible environments**, you can install the bundled skill ([`skills/probatio-ire/`](./skills/probatio-ire)) so AI agents can operate the `probatio-ire` toolchain (requires the `probatio-ire`, `probatio-verify`, and `probatio-apply` binaries to be installed on `PATH`):

```bash
npx skills add DovahkiinYuzuko/probatio-ire
```

With this skill installed, AI agents follow the toolchain's safety contracts when authoring, checking, and proving `.ire` files (`check` / `diagnose` / `prove`), running independent module audits (`emit-go` + `probatio-verify`), and staging or applying change plans (`plan` + `probatio-apply`). Agents pause for human confirmation before mutating files with `probatio-apply` or when a `contract_change` diagnostic requires expanding capabilities or relaxing type boundaries.

## Name Origin

- **Probatio**: Latin noun meaning "verification, proof, examination", coined while combining `Proba` (imperative: test, prove, approve) and `Stipulatio` (the strict formal contract of Roman law).
- **Ire**: Latin infinitive of `eo` ("to go"), paired with the compilation target **Go**. Future targets in the series follow the same Latin naming convention, such as `Probatio Rubigo` (Rust) or `Probatio Anguis` (Python).

## Bundled Examples and Sample Outputs

| Example | Files | Description |
| :--- | ---: | :--- |
| [`examples/theme_app/`](./examples/theme_app) | 3 | Minimal tutorial application |
| [`examples/release_gate/`](./examples/release_gate) | 7 | Release and feature-flag CLI spanning two files (guide in Japanese: [`examples/release_gate/README.md`](./examples/release_gate/README.md)) |
| [`examples/dogfood_baseline/`](./examples/dogfood_baseline) | 5 | CLI gating updates on test and manifest diff results |
| [`examples/formal_stdlib/`](./examples/formal_stdlib) | 1 | Demonstrates `consumes`, interval-proved `int64`, `from error`, `BigInt`, and `std/*` |
| [`examples/bad_cases/`](./examples/bad_cases) | 1 | Demonstrates 12 contract violations and JSON diagnostics |

Pre-generated output samples are stored in [`sample/`](./sample) ([`formal_stdlib.go`](./sample/formal_stdlib.go) / [`theme_app_plan.json`](./sample/theme_app_plan.json) / [`bad_cases_diag.json`](./sample/bad_cases_diag.json)).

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
