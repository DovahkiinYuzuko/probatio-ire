# Probatio Ire Verification Oracle (`tools/oracle`)

![Python 3.11+](https://img.shields.io/badge/Python-3.11%2B-3776AB?style=flat-square&logo=python&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](../../LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

Auxiliary verification oracle and CLI written in Python so the core Go toolchain can keep zero external Go dependencies.
Because the `z3-solver` wheel bundles the native Z3 library, you can verify SMT-LIB2 scripts emitted by `probatio-ire emit-smt` and run `hypothesis` differential property tests without installing a separate system `z3` binary.

## Contents

- [Included Files](#included-files)
- [Prerequisites](#prerequisites)
- [Setup and Running Tests](#setup-and-running-tests)
- [Running `solve_smt.py` (`probatio-solve-smt`) Standalone](#running-solve_smtpy-probatio-solve-smt-standalone)
- [Environment Variables](#environment-variables)
- [LICENSE](#license)

## Included Files

| File | Role |
| :--- | :--- |
| `solve_smt.py` (`probatio-solve-smt`) | Solves `.smt2` files, directories, stdin, or `--target <ire-path>` with Z3 and reports `PROVED`, `COUNTEREXAMPLE`, `UNVERIFIED`, or `UNSUPPORTED` (with signed 64-bit integer witnesses for counterexamples). |
| `tests/test_examples_smt.py` | Verifies `emit-smt` output across `examples/` with Z3 and checks that intentional overflow and division-by-zero cases produce counterexamples. |
| `tests/test_interval_vs_z3.py` | Generates bounded `int64` functions via `hypothesis` and cross-checks Go interval analysis, `emit-smt` output, and `rt.Safe*` elision/retention in `emit-go` against an independent Python Z3 `QF_NIA` oracle. |
| `tests/test_strict_json_oracle.py` | Cross-checks `probatio-ire validate` against an independent Python strict JSON oracle (RFC 8259 + duplicate-key rejection / `int64` bounds / schema constraints). |
| `tests/test_audit_regression.py` | Regression tests for the SMT-LIB2 parser in `solve_smt.py`, including n-ary `xor` and `=` translations. |

- **Fallback behavior in `solve_smt.py`**: Queries `QF_BV` first and falls back to an exact signed `QF_NIA` encoding when bit-blasting returns `unknown` on wide 64-bit multiplications (`SAT` counterexamples are returned only after re-verification against the original `QF_BV` formula).
- **Oracle equivalence checks**: The Python `QF_NIA` oracle in `test_interval_vs_z3.py` models arbitrary-precision integers with Go-style truncation-toward-zero division/remainder, and also tests 4-bit exhaustive equivalence between `QF_BV` and `QF_NIA`.

## Prerequisites

- Python 3.11 or later
- Go 1.27 or later (used once at test session startup to build `probatio-ire` into a temporary directory unless `PROBATIO_IRE_BIN` is set)

## Setup and Running Tests

Run the commands below from the repository root (each block starts with `cd tools/oracle`).

### Using `uv` (Shortest Path)

bash:

```bash
cd tools/oracle
uv sync --extra verify
uv run pytest -v
```

PowerShell:

```powershell
cd tools\oracle
uv sync --extra verify
uv run pytest -v
```

### Using `pip` (Standard `venv`)

PowerShell:

```powershell
cd tools\oracle
python -m venv .venv
.\.venv\Scripts\Activate.ps1
pip install -e ".[verify]"
pytest -v
```

bash:

```bash
cd tools/oracle
python3 -m venv .venv
source .venv/bin/activate
pip install -e ".[verify]"
pytest -v
```

## Running `solve_smt.py` (`probatio-solve-smt`) Standalone

Passing a `probatio-ire emit-smt` target directory directly:

bash:

```bash
# With uv
uv run probatio-solve-smt --target ../../examples/formal_stdlib

# With pip (inside an activated venv)
probatio-solve-smt --target ../../examples/formal_stdlib
```

PowerShell:

```powershell
# With uv
uv run probatio-solve-smt --target ..\..\examples\formal_stdlib

# With pip (inside an activated venv)
probatio-solve-smt --target ..\..\examples\formal_stdlib
```

Passing pre-generated `.smt2` files or directories:

bash:

```bash
python solve_smt.py path/to/output.smt2 --json
python solve_smt.py path/to/smt_dir --strict
```

PowerShell:

```powershell
python solve_smt.py path\to\output.smt2 --json
python solve_smt.py path\to\smt_dir --strict
```

### CLI Options and Exit Codes

| Option / Argument | Type & Default | Behavior |
| :--- | :--- | :--- |
| `inputs` | Positional (0 or more) | `.smt2` file(s), directory containing `.smt2` files, or `-` for stdin. Combinable with `--target` (omitting both exits with `2`). |
| `--target <path>` | String (unset) | Runs `probatio-ire emit-smt` on the given `.ire` file or directory and solves the emitted conditions. |
| `--bin <path>` | String (unset) | Path to a prebuilt `probatio-ire` binary used when `--target` is specified. |
| `--timeout-ms <ms>` | Integer (default: `15000`) | Per-verification-condition Z3 timeout in milliseconds. |
| `--json` | Flag (default: `false`) | Emits structured JSON output to stdout. |
| `--strict` | Flag (default: `false`) | Returns exit code `1` if any function has status `UNSUPPORTED`. |

- **Exit codes**: `0` = all functions `PROVED` (and zero `UNSUPPORTED` when `--strict` is set), `1` = any `COUNTEREXAMPLE` / `UNVERIFIED` (or `UNSUPPORTED` under `--strict`), `2` = missing input, read error, or execution failure.

## Environment Variables

| Variable | Default | Purpose |
| :--- | :--- | :--- |
| `PROBATIO_ORACLE_EXAMPLES` | `20` | Number of `hypothesis` batch trials (`test_interval_vs_z3.py` checks 6 functions per batch, covering 120 functions by default). |
| `PROBATIO_IRE_BIN` | Unset | Path to a prebuilt `probatio-ire` binary (`.exe` on Windows). Skips the per-session Go build during tests and `--target` runs. |

## LICENSE

[MIT](../../LICENSE.MIT)

Third-Party → [NOTICE.md](./NOTICE.md)
