# Probatio Ire Development and Verification Guide

← [README](../README.en.md) | [日本語](./DEVELOPMENT.md)

This guide covers cloning the repository, building all three binaries, running local tests and fuzz checks, walking through the end-to-end verification workflow, and understanding the CI/release setup.

## Contents

- [Prerequisites and Building the Three Binaries](#prerequisites-and-building-the-three-binaries)
- [Local Tests and Verification](#local-tests-and-verification)
- [Lean 4 Formal Verification and Standalone Kernel Build & Tests](#lean-4-formal-verification-and-standalone-kernel-build--tests)
- [End-to-End Production Workflow](#end-to-end-production-workflow)
- [CI and Release Configuration](#ci-and-release-configuration)
- [Repository Conventions](#repository-conventions)
- [Related Documentation](#related-documentation)

## Prerequisites and Building the Three Binaries

- **Go 1.27 or later** (zero external Go module dependencies in the root `go.mod`)
- **Optional: Python 3.11 or later** (for the independent oracle suite in [`tools/oracle/`](../tools/oracle/README.en.md) or the Python-backed Z3 shim in [`tools/pyz3shim/`](../tools/pyz3shim/README.en.md))
- **Optional: Lean 4 (`leanprover/lean4:v4.37.1`, managed via `elan`)** (for building [`formal/lean/`](../formal/lean), the standalone `probatio-lean-kernel` verifier, `--solver lean_bv`, DRT tests, and `lake check`)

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

## Local Tests and Verification

On Go 1.27+, the test suite also runs [`runtime/rt/jsonraw_diff_go127_test.go`](../runtime/rt/jsonraw_diff_go127_test.go) (`//go:build go1.27`), which differentially tests `rt.ParseStrictJSON` against `encoding/json/jsontext`.

bash:

```bash
go vet ./...
go test -count=1 ./...
go test -fuzz=FuzzParseStrictJSON -fuzztime=10s ./runtime/rt
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

PowerShell:

```powershell
go vet ./...
go test -count=1 ./...
# On Windows, limit parallelism if hitting virtual memory limits:
# go test -count=1 -p 4 ./...
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

For the independent Python (`z3-solver` + `hypothesis` + `pytest`) oracle suite, see [`tools/oracle/README.en.md`](../tools/oracle/README.en.md); for the wrapper shim without a native `z3` binary, see [`tools/pyz3shim/README.en.md`](../tools/pyz3shim/README.en.md). Z3-dependent Go tests skip by default when the `z3` CLI is unavailable; set `PROBATIO_REQUIRE_Z3=1` to fail instead of skipping when `z3` is missing.

## Lean 4 Formal Verification and Standalone Kernel Build & Tests

[`formal/lean/`](../formal/lean) contains the pure-kernel soundness target `ProbatioCore` (`PreludeCore`, `CoreBVSoundness`, `IntervalSoundness`, `DBMSoundness`) for interval arithmetic, DBM, and `QF_BV`, along with the standalone arithmetic-certificate checker `probatio-lean-kernel`. The toolchain is pinned in [`formal/lean/lean-toolchain`](../formal/lean/lean-toolchain) (`leanprover/lean4:v4.37.1`).

bash:

```bash
# 1. Build Lean libraries and the standalone kernel binary (formal/lean/.lake/build/bin/probatio-lean-kernel)
(cd formal/lean && lake build Probatio ProbatioCore probatio-lean-kernel)

# 2. Check forbidden syntax (sorry / admit / native_decide / axiom, etc.) and standard 3-axiom confinement
python3 .github/scripts/verify_lean_guards.py syntax
python3 .github/scripts/verify_lean_guards.py axioms

# 3. Run isolated lake check (Linux + bubblewrap required; add --paranoid for all 6 independent kernels)
python3 .github/scripts/verify_lean_guards.py lake-check

# 4. Require Go <-> Lean integration, DRT, and ArithCert E2E tests
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./internal/smt -run "TestLeanBV|TestParseAndValidateLeanAxioms|TestRenderLeanBVFile|TestFormalLeanContainsNoSorryAdmitOrAxiom"
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./internal/interval -run "TestIntervalLeanDRT"
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./internal/checker -run "TestDBMLeanDRT"
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./cmd/probatio-verify -run "TestArithCertEndToEndAndTampering"
```

PowerShell:

```powershell
# 1. Build Lean libraries and the standalone kernel binary
Push-Location formal/lean
lake build Probatio ProbatioCore probatio-lean-kernel
Pop-Location

# 2. Check forbidden syntax and standard 3-axiom confinement (bwrap sandbox for lake check is Linux-only)
python .github/scripts/verify_lean_guards.py syntax
python .github/scripts/verify_lean_guards.py axioms

# 3. Require Go <-> Lean integration, DRT, and ArithCert E2E tests
$env:PROBATIO_REQUIRE_LEAN = "1"
go test -v -count=1 ./internal/smt -run "TestLeanBV|TestParseAndValidateLeanAxioms|TestRenderLeanBVFile|TestFormalLeanContainsNoSorryAdmitOrAxiom"
go test -v -count=1 ./internal/interval -run "TestIntervalLeanDRT"
go test -v -count=1 ./internal/checker -run "TestDBMLeanDRT"
go test -v -count=1 ./cmd/probatio-verify -run "TestArithCertEndToEndAndTampering"
```

Lean-dependent Go tests skip by default when Lean is unavailable; set `PROBATIO_REQUIRE_LEAN=1` to fail instead of skipping.

## End-to-End Production Workflow

Run the full chain `emit-go` -> `manifest` / `policy` -> `probatio-verify` -> `plan` -> `trace-check` -> `probatio-apply --check-only` -> `diff --fail-on-expand --fail-on-relax` against [`examples/release_gate/`](../examples/release_gate).

bash:

```bash
# 1. Emit isolated Go module and contracts, then audit (0=PASS, 1=FAIL, 2=INCONCLUSIVE)
./probatio-ire emit-go examples/release_gate --out-dir /tmp/rg_mod
./probatio-ire manifest --format json examples/release_gate > /tmp/rg_manifest.json
./probatio-ire manifest --format policy examples/release_gate > /tmp/rg_policy.json
./probatio-verify --json /tmp/rg_mod /tmp/rg_manifest.json

# 2. Generate Plan JSON and Trace JSON without modifying target files (expected: exit 0)
(cd examples/release_gate && ../../probatio-ire plan --plan-out /tmp/plan.json --trace-lock /tmp/trace.json . -- release 1.5.0 yuzuko REL-2048)

# 3. Verify flow-level access trace (expected: exit 0)
./probatio-ire trace-check /tmp/trace.json examples/release_gate

# 4. Validate plan with policy and SHA-256 checks (drop --check-only to apply; expected: exit 0)
./probatio-apply --dir examples/release_gate --policy /tmp/rg_policy.json --check-only --json /tmp/plan.json

# 5. Diff contract manifests (no expansion: exit 0 / HIGH expansion or lock violation: exit 1)
./probatio-ire diff --fail-on-expand --fail-on-relax --json /tmp/rg_manifest.json examples/release_gate
```

PowerShell:

```powershell
# 1. Emit isolated Go module and contracts, then audit (0=PASS, 1=FAIL, 2=INCONCLUSIVE)
.\probatio-ire.exe emit-go examples/release_gate --out-dir "$env:TEMP\rg_mod"
.\probatio-ire.exe manifest --format json examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_manifest.json"
.\probatio-ire.exe manifest --format policy examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_policy.json"
.\probatio-verify.exe --json "$env:TEMP\rg_mod" "$env:TEMP\rg_manifest.json"

# 2. Generate Plan JSON and Trace JSON without modifying target files (expected: exit 0)
Push-Location examples/release_gate
..\..\probatio-ire.exe plan --plan-out "$env:TEMP\plan.json" --trace-lock "$env:TEMP\trace.json" . -- release 1.5.0 yuzuko REL-2048
Pop-Location

# 3. Verify flow-level access trace (expected: exit 0)
.\probatio-ire.exe trace-check "$env:TEMP\trace.json" examples/release_gate

# 4. Validate plan with policy and SHA-256 checks (drop --check-only to apply; expected: exit 0)
.\probatio-apply.exe --dir examples/release_gate --policy "$env:TEMP\rg_policy.json" --check-only --json "$env:TEMP\plan.json"

# 5. Diff contract manifests (no expansion: exit 0 / HIGH expansion or lock violation: exit 1)
.\probatio-ire.exe diff --fail-on-expand --fail-on-relax --json "$env:TEMP\rg_manifest.json" examples/release_gate
```

For trying individual `examples/release_gate` subcommands (`status`, `release`, `rollback`, `rollout`, `killswitch`, `freeze`, `maintenance`, `tune`, `meta`), see [`examples/release_gate/README.md`](../examples/release_gate/README.md) (Japanese).

## CI and Release Configuration

| Workflow | Environments & Triggers | Summary |
| :--- | :--- | :--- |
| [`.github/workflows/ci.yml`](../.github/workflows/ci.yml) | `push` (`banana`, `issue-*`) / `pull_request` / `workflow_dispatch`<br>`ubuntu-latest`, `windows-latest` | `go-test`: `go vet`, `go test -count=1 ./...` (Unix installs the `z3` CLI and enforces `PROBATIO_REQUIRE_Z3=1`), building all 3 binaries, cross-platform smoke checks across all 8 examples / Go lib / WASM / Playground / `release_gate` via [`.github/scripts/smoke_examples.py`](../.github/scripts/smoke_examples.py), `release-manifest.txt` and `install.sh` / `install.ps1` mock verification via [`.github/scripts/verify_installer.py`](../.github/scripts/verify_installer.py), plus Unix Z3 prove smoke checks and 10s `FuzzParseStrictJSON`.<br>`oracle-verify`: `ubuntu-latest` running `uv sync --frozen --extra verify` and `uv run pytest -v` under `tools/oracle`.<br>`lean-verify`: `ubuntu-latest` installing pinned Lean 4 (`v4.37.1`) and `bubblewrap`, running forbidden-syntax checks, standard 3-axiom checks, and isolated standard `lake check` on `ProbatioCore` via [`.github/scripts/verify_lean_guards.py`](../.github/scripts/verify_lean_guards.py), plus `PROBATIO_REQUIRE_LEAN=1` Go integration / DRT / ArithCert E2E tests. |
| [`.github/workflows/lean-paranoid.yml`](../.github/workflows/lean-paranoid.yml) | `push` (`banana`) / weekly schedule (Sunday 18:00 UTC) / `workflow_dispatch`<br>`ubuntu-latest` | `lean-paranoid`: runs multi-kernel `lake check --paranoid` (all 6 independent kernels: `nanoda`, `lean4lean`, `con-ron`, `con-leche`, `Lean paranoid`, `Lean default`) against isolated `ProbatioCore` as a scheduled and main-branch integration gate. |
| [`.github/workflows/release.yml`](../.github/workflows/release.yml) | `v*` tags / `workflow_dispatch`<br>`ubuntu-latest` | After `verify` passes, follows [`release-manifest.txt`](../release-manifest.txt) to cross-build the 3 binaries with `CGO_ENABLED=0` for 6 targets (`linux`/`darwin`/`windows` × `amd64`/`arm64`) under `bin/`, bundles `LICENSE.MIT`, `README.md`, `README.en.md`, `references/{ja,en}/`, `examples/`, `sample/`, and `stdlib/**/*.ire`, and attaches `install.ps1`, `install.sh`, and `checksums.txt` (`workflow_dispatch` uploads `dev-<sha7>` artifacts only; `v*` tags create a GitHub Release). `formal/lean/` and `probatio-lean-kernel` are excluded from release archives and built from source. |

## Repository Conventions

- **Whitelist `.gitignore`**: The root `.gitignore` ignores everything by default (`*`) and regenerates the published allow-list from `.gitignores/*.gitignore` fragments. Whenever public documentation or source files are added, split, or renamed, update the matching fragment and regenerate the root `.gitignore`.
- **`pyz3shim` is dev/CI-only**: `tools/pyz3shim` is excluded from release archives.

## Related Documentation

- `.ire` types, syntax, proof tags, and `extern`: [`references/en/LANGUAGE.md`](../references/en/LANGUAGE.md)
- Commands, flags, and exit codes: [`references/en/CLI.md`](../references/en/CLI.md)
- Internal architecture and trust boundaries: [`references/en/ARCHITECTURE.md`](../references/en/ARCHITECTURE.md)
