# CLI Reference: Checking, Proving, Building, and Independent Verification

Command syntax, flag quirks, and exit codes for `probatio-ire` analysis/build commands and `probatio-verify`.

## 1. Global Flag and Help Quirks

- **Top-level help**: `probatio-ire -h`, `--help`, and `help` exit `0`. No args or unknown subcommand exit `2`.
- **Subcommand `-h` / `--help`**: Supported ONLY by `agent-tools`, `audit-gaps`, `diagnose`, and `witness` (NOT `witness keygen`/`mint`/`verify` and NOT any other subcommand — others exit `2`).
- **`=value` restrictions**: Most long flags accept `--flag=value`, with these exact exceptions:
  - `emit-go`, `build`, `plan`: `--out=` is NOT supported (`plan` also rejects `-o=`).
  - `emit-smt`: NO `=value` syntax is supported at all.
  - `scan-purity`: ONLY `--out=` and `--pkg=` support `=value`.
  - `manifest`: `-f=` is NOT supported.
  - `synthesize`: `-g=` and `-f=` are NOT supported.
  - Safe default: always pass space-separated flags (`-o <path>`, `--out <path>`, `-f <fmt>`, `-g <goal>`).

## 2. Check, Validate, Diagnose, and Proof Commands

| Subcommand | Exact Syntax | Key Rules & Defaults | Exit Codes |
| :--- | :--- | :--- | :--- |
| `check` | `probatio-ire check [--json] [--require-proof] [--solver <bin>] <path>` | `UNVERIFIED` tag proofs warn only unless `--require-proof` is set. | `0`=OK; `1`=diagnostic, `COUNTEREXAMPLE`, or `UNVERIFIED` with `--require-proof`; `2`=usage |
| `validate` | `probatio-ire validate [--data <file>] [--json] <path>` | Validates JSON / `.env` / `.toml` / `.yaml` data. Fails if 0 schemas exist; `--data` requires exactly 1 schema. | `0`=ok; `1`=validation error; `2`=usage |
| `diagnose` | `probatio-ire diagnose [--baseline <manifest.json>] [--solver <bin>] [--timeout <dur>] [--max-steps <N>] [--max-states <N>] [--max-boundary <N>] [--no-fail-on-high] [--json] <path>` | One-pass `check` + `prove` + `audit-gaps` + monotonic baseline diff. `--baseline-manifest` aliases `--baseline`. Defaults: `--max-steps 64`, `--max-states 10000`. All numeric/duration limits must be `> 0`. Fails on high gaps unless `--no-fail-on-high`. Maps `DEADLOCK_STATE` as `contract_change` with the `terminal` declaration hint. | `0`=PASS; `1`=FAIL or error; `2`=UNVERIFIED or usage |
| `prove` | `probatio-ire prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--proof-lock-sign-key <priv.json>] [--goal <flow\|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>` | Defaults: `--max-steps 64`, `--max-states 10000`. `--forbid` cannot be empty. `--proof-lock-out` requires `--solver`; `--proof-lock-sign-key` requires `--proof-lock-out`. Declared `terminal` states count toward `terminal_states`; undeclared stuck states emit `DEADLOCK_STATE` with a `hint` field. Reports `checked` / `not-checked` (`scope` in `--json`): `PASS` verifies declared tag order/consumption/reachability and arithmetic/tag proofs, NOT whether each `flow` can succeed with `Ok` at runtime. | `0`=PASS; `1`=FAIL or fatal error; `2`=UNVERIFIED or usage |
| `synthesize` | `probatio-ire synthesize --goal <flow\|tag> [--from <t1,t2>]... [--format text\|json\|ire\|mermaid] [--json] [--max-steps <N>] [--max-states <N>] <path>` | `--goal` (or `-g`) required. Default `format=text`; `--json` forces `format=json`. | `0`=reachable; `1`=unreachable or error; `2`=search bound reached or usage |
| `audit-gaps` | `probatio-ire audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] <path>` | Audits weak/ritualized tags and boundary gaps. `--max-boundary` defaults to `4` (`> 0`). | `0`=ok; `1`=diagnostic or `--fail-on-high`; `2`=usage |
| `emit-smt` | `probatio-ire emit-smt [-o <file> \| --out-dir <dir>] [--fn <name>] [--json] <path>` | `-o`/`--out` and `--out-dir` are mutually exclusive. No `=value` flags. | `0`=success; `1`=error; `2`=usage |

## 3. Contract Manifests, Diffs, Codegen, Build, and Purity

| Subcommand | Exact Syntax | Key Rules & Defaults | Exit Codes |
| :--- | :--- | :--- | :--- |
| `manifest` | `probatio-ire manifest [--format json\|text\|mermaid\|policy\|dag\|dag-json\|tools-schema] [--baseline-manifest <manifest.json>] [--binary <bin>] [--binary-sha256 <hex>] [--require-tag <TagA,TagB>]... [--json] <path>` | Default `format=text`; `--json` forces `format=json`. `--binary`, `--binary-sha256` (64 lowercase hex), and `--require-tag` require `--format policy`. | `0`=success; `1`=hash mismatch, diagnostic, baseline relaxation, undeclared tag, or write error; `2`=usage/unknown format |
| `diff` | `probatio-ire diff [--fail-on-expand] [--fail-on-relax] [--json] <old-manifest.json> <path>` | Classifies changes `HIGH`/`MEDIUM`/`LOW`. `--fail-on-expand` gates `HIGH` expansion; `--fail-on-relax` gates monotonic lock relaxation. | `0`=ok; `1`=error or gate triggered; `2`=usage |
| `trace-check` | `probatio-ire trace-check [--quiet-unused] [--json] <trace-lock.json> <path>` | Checks ordered runtime events from `--trace-lock` against declared `flow` capabilities. | `0`=match; `1`=mismatch/error; `2`=usage |
| `emit-go` | `probatio-ire emit-go [-o <file> \| --out-dir <dir>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>` | Writes `main.go` to stdout if no output flag. `-o`/`--out` and `--out-dir` are mutually exclusive. Use `--out-dir` for `probatio-verify`. | `0`=success; `1`=error; `2`=usage |
| `build` | `probatio-ire build [-o <bin>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>` | Requires Go 1.27+. Defaults to input basename (`probatio-ire-app` for `.`, appends `.exe` on Windows). | `0`=success; `1`=error; `2`=usage |
| `scan-purity` | `probatio-ire scan-purity [-o <file>] [--pkg <import>]... [--src-dir <dir>] [--goroot <dir>] [--waivers <file>] [--go-version <ver>] [--goos <os>] [--goarch <arch>] [--impact] [--json] [pkg...]` | Requires Go 1.27+. Defaults to the 8 `std/*` packages. When `-o`/`--out` is set, writes lockfile and exits immediately (suppresses `--impact`). | `0`=success; `1`=error; `2`=usage |

## 4. Independent Module Verifier (`probatio-verify`)

Standalone binary importing zero `probatio-ire/internal/*` packages. Requires Go 1.27+ on `PATH`.

```bash
probatio-verify [--json] [--purity-lock <file>] [--waivers <file>] [-h|--help] <module-dir> <manifest.json>
```

- **Inputs**: `<module-dir>` generated by `probatio-ire emit-go --out-dir <module-dir> <path>` and `<manifest.json>` generated by `probatio-ire manifest --json <path>`.
- **`--purity-lock <file>`**: Re-analyzes `$GOROOT/src` (AST import closure) and verifies Go version, OS/ARCH, and file digests. Environment changes trigger `PURITY_LOCK_MISMATCH`; regenerate via `probatio-ire scan-purity --out purity.lock.json`.
- **`--waivers <file>`**: Requires `--purity-lock`; passing `--waivers` alone fails with `WAIVERS_WITHOUT_LOCK`.
- **Exit codes**:
  - `0`: `PASS` — all structural, template, isolation, and purity invariants hold.
  - `1`: `FAIL` — contract or isolation violation found (`FAIL` takes precedence over `INCONCLUSIVE`).
  - `2`: `INCONCLUSIVE` — no `FAIL`, but unverified `extern pure` or non-convergent loop analysis exists.
  - `3`: `USAGE` — invalid flags or unreadable paths.

## 5. Lockfile & Monotonic Baseline Recipes

### Signed `proof.lock.json` Pipeline
1. Generate keypair: `probatio-ire witness keygen --priv-out proof.priv.json --pub-out proof.pub.json --json`
2. Prove and emit signed lockfile:
   ```bash
   probatio-ire prove --solver z3 --proof-lock-out proof.lock.json --proof-lock-sign-key proof.priv.json --json <path>
   ```
3. Consume during codegen/build/plan:
   ```bash
   probatio-ire build --proof-lock proof.lock.json --proof-lock-pub proof.pub.json -o app <path>
   ```

### Monotonic Non-Relaxation Gate
Pass `--baseline-manifest <old-manifest.json>` to `diagnose`, `manifest`, `emit-go`, `build`, `run`, or `plan`, or run `probatio-ire diff --fail-on-relax --json <old-manifest.json> <path>`. If a relaxation is flagged, STOP and get user approval before updating the baseline.
