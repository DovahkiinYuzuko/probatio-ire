# CLI Reference: Plan Staging, Agent Tools, Witness Tickets, and `probatio-apply`

Operational contracts for dry-run planning, capability-projected tool calls, detached approval tickets, and policy-gated atomic plan application.

## 1. Staging Plans (`plan` / `run`) and Runtime Flags

By default (`--backend=auto`), `plan` and `run --dry-run` execute directly on the Core IR interpreter without invoking `go build` when all referenced `extern`s are supported stdlib functions. Mutating `run` (without `--dry-run`), `--backend=go`, and fallback for custom Go `extern`s require Go 1.27+ on `PATH`.

```bash
probatio-ire plan [-o|--out|--plan-out <file>] [--backend <auto|eval|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]
probatio-ire run [--dry-run] [--plan-out <file>] [--backend <auto|eval|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]
```

- `plan` is shorthand for `run --dry-run`. Omitting `-o`/`--out`/`--plan-out` prints Plan JSON to stdout.
- `--plan-out` always implies `--dry-run` (no target files are modified).
- `--backend <auto|eval|go>`: `auto` (default) uses Core IR evaluation for dry-run/plan and falls back to Go compilation only on unsupported `extern`s; `eval` forbids fallback (exit `1` on unsupported `extern`s, exit `2` on mutating `run`); `go` forces compiled Go execution.
- Do NOT use `-o=` or `--out=` on `plan`; use space-separated `-o <file>` or `--plan-out <file>`.
- **Working directory**: `schema ... @ "relative.json"` resolves relative to the current working directory. Run `plan` from the directory containing target config files (or pass `--dir <base-dir>` to `probatio-apply`).
- **Compiled executables** (from `probatio-ire build`) accept the same runtime flags: `--dry-run`, `--plan-out <file>`, `--trace-lock <file>`, and `-- <args...>` (forwarded to `envArg(i)`).
- **Exit codes**: `1`=compile/pubkey/unsupported-extern error, `2`=usage or invalid `--backend`, otherwise the runtime application exit code.

## 2. Capability-Aware Tool Projection (`agent-tools`)

Use `agent-tools` to inspect which `flow` operations are currently permitted given held tags and bindings, or to check a specific call before running it:

```bash
probatio-ire agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] <path>
```

- `--bind` syntax: `Tag(k=v,...)` (quotes supported inside values).
- With `--check-call <flow>`:
  - Exit `0`: `ALLOWED` (includes tool schema entry in `--json`).
  - Exit `1`: `BLOCKED` (includes `missing_tags`, `reachable`, and `shortest_path` next steps to satisfy preconditions) or diagnostic error.
  - Exit `2`: usage error or unknown flow name.

## 3. Detached Approval Tickets (`witness`)

Ed25519-signed `.witness.json` tickets carry external approvals and freshness digests.

| Subcommand | Syntax | Constraints & Exit Codes |
| :--- | :--- | :--- |
| `witness keygen` | `probatio-ire witness keygen --priv-out <file> --pub-out <file> [--json]` | Both `--priv-out` and `--pub-out` required. `0`=ok, `1`=error, `2`=usage. |
| `witness mint` | `probatio-ire witness mint --key <priv> --tag <Name> --issuer <who> --out <ticket.witness.json> [--bound <val>] [--ttl <dur>] [--consumes] [--dir <base>] [--file <rel>]... [--read-file <Schema=rel>]... [--read <Schema.key=json>]... [--proves <expr>] [--json]` | `--key`, `--tag`, `--out` required (exit `2` if omitted). `--issuer` is enforced at mint time (exit `1` if omitted). `--ttl` is a positive Go duration. `--dir` defaults to `.` when file flags are present. |
| `witness verify` | `probatio-ire witness verify --pub <pub> [--dir <base>] [--ledger <file>] [--consume] [--expect-tag <Name>] [--expect-bound <Key>] [--json] <ticket.witness.json>` | `--pub` and 1 ticket path required. `--consume` with `--ledger <file>` enforces single-use consumption. `0`=VALID, `1`=INVALID/error, `2`=usage. |

## 4. Independent Plan Applier (`probatio-apply`)

Standalone binary importing zero `probatio-ire/internal/*` packages. All value-taking long flags accept `=value`.

```bash
probatio-apply [--policy <policy.json> | --allow-no-policy] [--baseline-policy <old-policy.json>] \
  [--dir <base-dir>] [--rollback] [--rollback-out <inverse.json>] \
  [--rebase] [--rebase-after <prior-or-rollback.json>] \
  [--replay-bin <bin>] [--replay-sha256 <hex>] \
  [--witness-mermaid-out <file.mmd>] [--check-only] [--json] \
  <plan.json> [plan2.json ...]
```

### Policy v2 Contract
- `--policy <policy.json>` is **required by default** (omitting it without `--allow-no-policy` exits `1`).
- Generate it with `probatio-ire manifest --format policy <path> > policy.json` (optionally pinning `--binary <bin>` or `--binary-sha256 <hex>` and `--require-tag <TagA,TagB>`).
- Requires `policy_version: 2`, `allowed_files`, rejects unknown JSON keys, and requires `schemas` whenever the plan touches files.

### Mutual Exclusion and Conditional Flag Matrix

| Combination | Behavior | Exit Code |
| :--- | :--- | :---: |
| `--rollback` with `--rebase` or `--rebase-after` | Mutually exclusive | `2` |
| `--rebase` with `--rebase-after` | Mutually exclusive | `2` |
| `--rebase` with `< 2` plan files | Requires at least 2 plan arguments | `2` |
| `--rebase-after` with `!= 1` plan file | Requires exactly 1 subsequent plan argument | `2` |
| `--check-only` with `--rollback-out` | Conflict (check-only cannot emit rollback plan) | `1` |
| `--witness-mermaid-out` with `--rebase` or `--rebase-after` | Conflict | `1` |
| `--baseline-policy` without `--policy` | `--policy` is required | `1` |
| `--replay-sha256` without `--replay-bin` | `--replay-bin` is required (`--replay-sha256` must be 64 lowercase hex) | `1` |
| `policy.binary_sha256` pinned without `--replay-bin` | `--replay-bin` is required to verify pinned binary | `1` |
| `policy.deterministic == false` with `--replay-bin` | Replay rejected for non-deterministic policy | `1` |

- **Exit codes**: `0`=success or help, `1`=validation/apply/conflict failure, `2`=usage or `--rollback`/`--rebase`/`--rebase-after` misuse.

## 5. Safe Apply, Rollback, and Proof-Preserving Rebase Procedures

### Standard Apply (with Human Approval Gate)
1. Validate dry-run plan without mutating disk:
   ```bash
   probatio-apply --policy policy.json --dir <base-dir> --check-only --json plan.json
   ```
2. Report to the user: `updated_files`, `applied_ops`, witness/invariant counts, and exact key diffs from `plan.json`. Wait for explicit approval.
3. Apply atomically and record an inverse rollback plan:
   ```bash
   probatio-apply --policy policy.json --dir <base-dir> --rollback-out rollback.json --json plan.json
   ```

### Rollback
Apply a previously saved `rollback.json` (confirm with the user first):
```bash
probatio-apply --policy policy.json --dir <base-dir> --rollback --json rollback.json
```

### Proof-Preserving Rebase (Multi-Plan Composition)
Verify conflict-freedom and composed two-state invariants across multiple plans before asking to apply:
```bash
# Check two or more concurrent plans together
probatio-apply --policy policy.json --dir <base-dir> --rebase --check-only --json plan1.json plan2.json

# Check a subsequent plan against an already-applied prior/rollback plan
probatio-apply --policy policy.json --dir <base-dir> --rebase-after rollback1.json --check-only --json plan2.json
```
Only remove `--check-only` after `--check-only` exits `0` and the user approves applying the composed plans.
