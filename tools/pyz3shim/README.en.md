# Probatio Ire Python Z3 Shim (`tools/pyz3shim`)

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
![Python + z3-solver](https://img.shields.io/badge/Python-z3--solver-3776AB?style=flat-square&logo=python&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](../../LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

A Z3-compatible wrapper binary for development and CI environments where no native `z3` executable is installed, intended for `probatio-ire --solver <bin>`.
`main.go` embeds `z3_shim.py` via `//go:embed` and invokes the Python `z3-solver` package at runtime through `python -u -c`.

## How It Works and Prerequisites

- **Build time**: Go 1.27 or later (zero external Go module dependencies).
- **Runtime**: A `python` executable on `PATH` with `z3-solver` installed (for example, from the `tools/oracle` environment) so `import z3` succeeds.

`probatio-ire check --solver`, `prove --solver`, and `audit-gaps --solver` expect `--version` output and interactive `-in` SMT-LIB2 evaluation. `pyz3shim` bridges both to `z3.Z3_eval_smtlib2_string`.

## Build and Usage

bash:

```bash
go build -o pyz3shim ./tools/pyz3shim
./pyz3shim --version
probatio-ire prove --solver ./pyz3shim examples/release_gate
```

PowerShell:

```powershell
go build -o pyz3shim.exe ./tools/pyz3shim
.\pyz3shim.exe --version
probatio-ire.exe prove --solver .\pyz3shim.exe examples\release_gate
```

## Supported Interface and Boundaries

| Item | Specification & Constraints |
| :--- | :--- |
| Version query | `--version` or `-version` prints `Z3 version <version>` to stdout and exits with `0`. |
| SMT-LIB2 evaluation | Reads S-expressions from stdin when `-in` or no file argument is given, or from the specified file argument, and evaluates them sequentially (terminates on `(exit)`). |
| Distribution & runtime boundary | This is a development and CI helper shim, not part of the release binary distribution. Because `main.go` spawns an external `python` process at runtime, it does not run in environments without Python and `z3-solver`. |

## LICENSE

[MIT](../../LICENSE.MIT)

Third-Party → [NOTICE.md](./NOTICE.md)
