# Probatio Ire Language Reference

← [README](../../README.en.md) | [日本語](../ja/LANGUAGE.md)

This document specifies the `.ire` type system, file schemas, pure functions, `flow` capabilities, proof tags, and Go standard library bindings (`extern`). All `.ire` files placed directly inside the same directory are compiled together automatically (subdirectories are not scanned recursively).

## Contents

- [Type Definitions and Constraints](#type-definitions-and-constraints)
- [Types and Data Structures](#types-and-data-structures)
- [Bindings and Control Flow](#bindings-and-control-flow)
- [File Schemas (`schema`) and Procedures (`flow`)](#file-schemas-schema-and-procedures-flow)
- [Proof Tags, Ordering, and Freshness](#proof-tags-ordering-and-freshness)
- [Structured Diagnostic Categories](#structured-diagnostic-categories)
- [Go Standard Library Interop (`extern`)](#go-standard-library-interop-extern)
- [Embedded Standard Library (`std/*`) and Boundary Verification](#embedded-standard-library-std-and-boundary-verification)
- [Related Documentation](#related-documentation)

## Type Definitions and Constraints

`type` declarations define literal unions or refined primitive types. Self-tests written with `accept(...)` and `reject(...)` run at compile time and fail with `E_ACCEPT_FAIL` or `E_REJECT_FAIL`. At runtime, calling `.parse(...)` (such as `Theme.parse(raw)`) returns `Result<Theme, Error>`.

```ire
type Theme = "light" | "dark" | "system"
  accept("light")
  reject("blue")

type Port = int where 1..65535
  accept(443, 8080)
  reject(0, 70000)

type Ratio = float64 where 0.0..1.0

type Username = string where nonempty, len(2..32), pattern("^[a-z0-9_-]+$")
```

| Base Type | Supported Constraints | Boundaries & Notes |
| :--- | :--- | :--- |
| `string` | `nonempty`, `len(min..max)`, `pattern("regex")`, `contains("s")`, `prefix("s")`, `suffix("s")` | `len` counts UTF-8 runes and accepts integer bounds only. |
| `int` | `min..max` | Signed 64-bit integer, inclusive on both ends; integer bounds only. |
| `float64` | `min..max` | Inclusive on both ends; runtime parsing rejects `NaN` and infinity (`±Inf`). |
| Literal union | `"a" \| "b"` or `1 \| 2` | String literals and integer literals cannot be mixed. |

Widening from a named refined type to its base primitive is automatic. Narrowing is automatic only for literals and constants verified at compile time.

## Types and Data Structures

| Category | Constructs | Notes |
| :--- | :--- | :--- |
| Base types | `Unit`, `string`, `int`, `float64`, `bool`, `bytes`, `uint64`, `Error`, `JsonVal`, `JsonView` | `int` is a signed 64-bit integer. |
| Optional | `T?` (`Some(x)` / `None`) | Automatically narrowed to `T` via `if x != None`, guard clauses `if x == None { return ... }`, and short-circuit conditions. |
| Errors | `Result<T, Error>` (`Ok(x)` / `Err(error(msg))`) | Postfix `?` performs early return inside `Result`-returning `fn` and `flow` bodies. |
| Collections | `List<T>` (`.len()`, `.get(i)`, `.append(x)`), `Map<string, V>` (`.len()`, `.get(k)`, `.has(k)`, `.set(k, v)`) | Empty literals require type annotations. |
| Immutable records | `struct` | `s with { field: newVal }` produces a copy with updated fields. |

## Bindings and Control Flow

- **Bindings and constants**: Supports `let x = ...` (immutable), `var x = ...` (mutable), and top-level `const NAME = ...`. String interpolation uses `"hello ${name}"` (`\$` outputs a literal dollar sign).
- **Control flow**: Supports `if` / `else if` / `else` (statement-only), `for item in list`, `while cond`, `break`, `continue`, and `match` (expression or statement with exhaustiveness and unreachable-arm checks).

## File Schemas (`schema`) and Procedures (`flow`)

Functions are split into pure `fn` and capability-bearing `flow`. Pure `fn` cannot read or write files, call `emit`, `print`, read CLI arguments, or invoke side-effecting `extern` bindings.

```ire
schema Config @ "config.json" {
  ui.theme: Theme
  ui.banner: string?
}

entry flow main() -> Result<Unit, Error>
  read Config.ui.theme, Config.ui.banner
  write Config.ui.theme
{
  let theme = Config.ui.theme.get()?
  emit Config.ui.theme.set("dark")
  return Ok(unit())
}
```

- **Supported formats**: JSON (default), `.env`, `.toml`, and `.yaml` / `.yml`. Unmanaged keys, comments, and line endings (CRLF / LF) are preserved on update.
- **Capability granularity**: `read Config` / `write Config` grants whole-schema access; dot paths (such as `Config.ui.theme`) narrow access to specific keys.
- **Dynamic keys**: Use `Config.view("ui.theme", ...)?` for dynamic reads, and `emit Config.setDynamic(keyExpr, jsonVal)` / `emit Config.deleteDynamic(keyExpr)` for dynamic writes and deletes.
- **Transaction behavior**: `emit` stages updates inside a `Plan` instead of mutating disk immediately, and commits them together when `main` returns `Ok(...)`. Subsequent reads inside the same transaction observe staged writes. Returning `Err(...)` or panicking in `main` discards the staged `Plan`.
- **Alias rejection**: Multiple `schema` declarations resolving to the same underlying file (for example, via symlinks) are rejected at startup and during `probatio-apply`. Consolidate shared targets into one `schema`.

## Proof Tags, Ordering, and Freshness

Each `flow` can declare proof tags alongside its `read` / `write` capabilities to constrain call ordering and preconditions.

```ire
tag GateChecked proves (Flags.freeze == false)
tag VersionVerified(target)
tag Ticket

flow ensureGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateChecked
{ ... }

flow ensureUpgrade(next: SemVer) -> Result<SemVer, Error>
  read Service.release.version
  produces VersionVerified(next)
{ ... }

flow commitRelease(next: SemVer)
  write Service.release.version
  requires GateChecked, VersionVerified(next)
  consumes Ticket
{ ... }
```

| Tag Kind | Syntax | Guarantee |
| :--- | :--- | :--- |
| Bare tag | `tag GateChecked` | Records that a processing stage completed. |
| Value-bound tag | `tag RolloutApproved(flag: FlagName, next: Percent)` | Binds 0 to N typed or untyped parameter values. |
| Predicate-contract tag | `tag GateChecked proves (Flags.freeze == false)` | Verifies a predicate expression when the tag is issued. |
| Affine tag | `consumes Tag` | Single-use tag; double consumption fails at compile time, and generated code zeroes or deletes the slot immediately on use. |

- **Propagation and invalidation**: `let alias = next` preserves proofs. Reassigning a `var`, merging branches with differing values, mutating inside loops, or running writes / write-capable `flow` calls overlapping a tag's read keys invalidates the proof.
- **Entrypoint rule**: `entry flow main()` has no caller to satisfy preconditions, so it cannot declare unproved `requires`.

### Scoped Dependent Tags (`scoped under`)

In multi-axis protocols, dependent tags left behind after their parent tag expires can cause false-positive `DEADLOCK_STATE` findings. Declare `scoped under` on tags whose lifetime depends on one or more parent tags (existing tags without `scoped under` retain their current semantics).

```ire
tag Awake
tag Sleeping
tag HasSnack scoped under Awake
tag SnackWarm scoped under HasSnack

flow wake() produces Awake {}
flow grabSnack() requires Awake produces HasSnack {}
flow sleep() consumes Awake produces Sleeping {}
```

- **Three cascade triggers**: All transitive dependent tags expire when a parent tag is consumed (`consumes`), invalidated by an overlapping `write`, or re-issued via `produces`. When a single flow lists both parent and child in `produces`, the newly produced child survives. For `Result`-returning producers, re-issue invalidation happens when `?` or `match Ok(...)` succeeds; the `Err` path preserves existing tags.
- **Multiple parents, nesting, and cycles**: Multiple parents (`scoped under A, B`) and multi-level nesting are allowed. Any cycle (including self-reference) fails type checking with `E_TAG_SCOPE_CYCLE`.
- **Parent liveness on produce**: Every flow that `produces` a scoped tag must keep each direct parent live via `requires` (without an overlapping `write`) or `produces`; otherwise checking fails with `E_TAG_SCOPE_PARENT_MISSING`.
- **Parameterized tags**: Cascade invalidation operates at base-tag granularity, clearing all parameterized `Child(...)` instances when a parent expires.
- **Contextual keywords**: `scoped` and `under` are recognized only inside `tag` declarations and remain valid as variable, field, or function identifiers. `scoped under` and `proves (...)` may appear in either order.

### Terminal State Declarations (`terminal`)

During global state exploration, `probatio-ire prove` reports any reachable state with no enabled outgoing `flow` transitions as `DEADLOCK_STATE` by default. When a protocol has intentional terminal states, declare them at top level with `terminal`:

```ire
tag Start
tag Done
tag Audited

// Accept the empty tag set {} as a valid terminal state (`terminal`, `terminal ()`, `terminal ();` are equivalent)
terminal;

// Accept the tag set {Audited, Done} as a valid terminal state (parentheses and trailing semicolon are optional)
terminal Done, Audited
terminal (Done, Audited);
```

- **Normalization and static checks**: Tag lists in `terminal` declarations are deduplicated and sorted into canonical sets (tag order and duplicates do not change the declared state). Referencing an undeclared tag fails type checking with `E_UNKNOWN_TAG`.
- **Model-checking behavior**: When a stuck state matches a declared `terminal` set, `prove` counts it under `terminal_states` instead of emitting `DEADLOCK_STATE`. Undeclared stuck states emit `DEADLOCK_STATE` with a `hint` showing the corresponding `terminal` declaration.
- **Contextual keyword**: `terminal` is recognized only in top-level declaration position and remains usable as a variable, parameter, struct field, or `flow` identifier.

## Structured Diagnostic Categories

Structured JSON diagnostics from `probatio-ire check --json` and `diagnose --json` (see [`references/en/CLI.md`](./CLI.md)) are classified into three categories:

- `code_fix`: violations fixable in caller or implementation code
- `contract_change`: violations requiring capability or type-boundary updates
- `internal_compiler_error` (`do_not_workaround: true`): internal compiler errors

## Go Standard Library Interop (`extern`)

Non-variadic Go standard library functions can be bound with `extern`.

```ire
extern pure fn strings.TrimSpace(s: string) -> string as trimSpace
extern fn os.Getenv(key: string) -> Result<Username, Error> as getUser
```

- **Return lifting**: Supports zero return values, single return values, `(T, error)` / `error` lifted to `-> Result<T, Error> from error`, and `(T, bool)` lifted to `-> Option<T> from bool`. `int` converts to and from Go `int` across the boundary.
- **Boundary types and widths**: Supports `bytes`, `uint64`, `List<T>`, `Map<string, V>`, `opaque type` (deep-clone-verified pointer or value types such as `*"math/big".Int`), and Go width annotations (`int64`, `int as rune`, etc.).

## Embedded Standard Library (`std/*`) and Boundary Verification

- **`std/*` wrappers**: Eight bundled wrapper modules (`bytes`, `math`, `math/big`, `math/bits`, `path`, `strconv`, `strings`, `unicode/utf8`) can be imported as `import "std/strings"`.
- **Independent verification**: `probatio-verify` audits `extern` signature fidelity, `rt.Copy*` defensive copies, and `extern pure` declarations (see [`references/en/CLI.md`](./CLI.md)). Passing `--purity-lock <file>` also verifies the Go version, OS/ARCH, and `$GOROOT/src/<pkg>` file hashes (failing with `PURITY_LOCK_MISMATCH` on mismatch).

## Related Documentation

- Commands, flags, and exit codes: [`references/en/CLI.md`](./CLI.md)
- Internal architecture and trust boundaries: [`references/en/ARCHITECTURE.md`](./ARCHITECTURE.md)
- Building, testing, and workflow walkthrough: [`docs/DEVELOPMENT.en.md`](../../docs/DEVELOPMENT.en.md)
