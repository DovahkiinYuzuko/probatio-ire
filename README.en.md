# Probatio Ire

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](./LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

A language and compiler toolchain targeting Go 1.27, built around the idea: **what if not only variables, but also functions and file I/O had type definitions?** It takes `.ire` sources and target configuration files, statically checks value constraints, purity, I/O capabilities, ordering tags, and arithmetic safety, and emits isolated Go modules, native executables, or change-plan JSON.

Because strict type definitions across variables, functions, and file I/O also pair naturally with formal verification, features such as interval analysis, model checking, and SMT solver integration are included as secondary capabilities.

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

### 1. Build

Build the `probatio-ire` compiler (see [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md) for the companion `probatio-apply` and `probatio-verify` binaries).

bash:

```bash
go build -o probatio-ire ./cmd/probatio-ire
```

PowerShell:

```powershell
go build -o probatio-ire.exe ./cmd/probatio-ire
```

### 2. Compile `.ire` to Go and Run It

Emit Go source from [`examples/formal_stdlib/main.ire`](./examples/formal_stdlib/main.ire) (which needs no config file) with `emit-go`, and compile-and-run it with `run`.

bash:

```bash
./probatio-ire emit-go examples/formal_stdlib
./probatio-ire run examples/formal_stdlib
```

PowerShell:

```powershell
.\probatio-ire.exe emit-go examples/formal_stdlib
.\probatio-ire.exe run examples/formal_stdlib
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

### 3. Checking File I/O Schemas and Staging Plans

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

<details>
<summary>Sample outputs for plan and check --json (sample/theme_app_plan.json & sample/bad_cases_diag.json)</summary>

- `check examples/theme_app` prints `ok` and exits with `0`.
- `plan` leaves target files untouched and outputs a JSON change plan with validation schemas (sample output: [`sample/theme_app_plan.json`](./sample/theme_app_plan.json)).
- `check --json examples/bad_cases` emits 12 structured diagnostics (sample output: [`sample/bad_cases_diag.json`](./sample/bad_cases_diag.json)) and exits with `1`.

</details>

## Name Origin

- **Probatio**: Latin noun meaning "verification, proof, examination", coined while combining `Proba` (imperative: test, prove, approve) and `Stipulatio` (the strict formal contract of Roman law).
- **Ire**: Latin infinitive of `eo` ("to go"), paired with the compilation target **Go**. Future targets in the series follow the same Latin naming convention, such as `Probatio Rubigo` (Rust) or `Probatio Anguis` (Python).

## Bundled Examples and Sample Outputs

| Example | Files | Description |
| :--- | ---: | :--- |
| [`examples/theme_app/`](./examples/theme_app) | 3 | Minimal tutorial application |
| [`examples/release_gate/`](./examples/release_gate) | 7 | Release and feature-flag CLI spanning two files |
| [`examples/dogfood_baseline/`](./examples/dogfood_baseline) | 5 | CLI gating updates on test and manifest diff results |
| [`examples/formal_stdlib/`](./examples/formal_stdlib) | 1 | Demonstrates `consumes`, interval-proved `int64`, `from error`, `BigInt`, and `std/*` |
| [`examples/bad_cases/`](./examples/bad_cases) | 1 | Demonstrates 12 contract violations and JSON diagnostics |

Pre-generated output samples are stored in [`sample/`](./sample) ([`formal_stdlib.go`](./sample/formal_stdlib.go) / [`theme_app_plan.json`](./sample/theme_app_plan.json) / [`bad_cases_diag.json`](./sample/bad_cases_diag.json)).

## Detailed Documentation

For the full CLI reference, syntax cheat sheet, isolated 4-layer Go module architecture, `probatio-apply` / `probatio-verify` details, design boundaries, tests, and auxiliary tools, see [`docs/DEVELOPMENT.en.md`](./docs/DEVELOPMENT.en.md).

## LICENSE

[MIT](./LICENSE.MIT)
