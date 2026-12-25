# Probatio Ire Language Reference (AI Agent Guide)

Practical specification for authoring and repairing `.ire` files. Passing a directory compiles all `.ire` files directly inside that directory together (non-recursive).

## 1. Refined Types (`type`) and Compile-Time Self-Tests

`type` declares a literal union or refined primitive. `accept(...)` and `reject(...)` self-tests execute at compile time (`E_ACCEPT_FAIL` / `E_REJECT_FAIL`). Runtime parsing uses `TypeName.parse(raw) -> Result<TypeName, Error>`.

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

| Base Type | Constraints | Rules & Traps |
| :--- | :--- | :--- |
| `string` | `nonempty`, `len(min..max)`, `pattern("regex")`, `contains("s")`, `prefix("s")`, `suffix("s")` | `len` counts UTF-8 runes; integer bounds only. |
| `int` | `min..max` | Signed 64-bit integer, inclusive on both ends. |
| `float64` | `min..max` | Inclusive on both ends; runtime `.parse()` rejects `NaN` and `±Inf`. |
| Literal union | `"a" \| "b"` or `1 \| 2` | Cannot mix string and integer literals in one union. |

- **Widening / Narrowing**: Widening from a refined type to its base primitive is automatic. Narrowing is automatic only for compile-time-verified literals/constants; otherwise use `.parse(...)`.

## 2. Data Structures, Bindings, and Control Flow

| Construct | Syntax / Methods | Notes |
| :--- | :--- | :--- |
| Primitives | `Unit`, `string`, `int`, `float64`, `bool`, `bytes`, `uint64`, `Error`, `JsonVal`, `JsonView` | Construct `Unit` with `unit()`, errors with `error(msg)`. |
| Optional | `T?` (`Some(x)`, `None`) | Auto-narrowed to `T` via `if x != None`, guard `if x == None { return ... }`, and short-circuit boolean conditions. |
| Result | `Result<T, Error>` (`Ok(x)`, `Err(error(msg))`) | Postfix `?` early-returns inside `Result`-returning `fn` or `flow`. |
| Collections | `List<T>` (`.len()`, `.get(i)`, `.append(x)`), `Map<string, V>` (`.len()`, `.get(k)`, `.has(k)`, `.set(k, v)`) | Empty collection literals require explicit type annotations. |
| Records | `struct Name { field: Type }` | Immutable; update via `s with { field: newVal }`. |

- **Bindings**: `let x = ...` (immutable), `var x = ...` (mutable), top-level `const NAME = ...`.
- **String interpolation**: `"hello ${name}"`; escape literal `$` as `\$`.
- **Control flow**:
  - `if` / `else if` / `else` is **statement-only** (not an expression).
  - `match` works as expression or statement with exhaustiveness and unreachable-arm checks.
  - Loops: `for item in list`, `while cond`, `break`, `continue`.

## 3. File Schemas (`schema`), Pure `fn`, and Capability `flow`

```ire
schema Config @ "config.json" {
  ui.theme: Theme
  ui.banner: string?
}

fn formatLabel(t: Theme) -> string {
  return match t {
    "light" => "Light",
    "dark" => "Dark",
    "system" => "System",
  }
}

entry flow main() -> Result<Unit, Error>
  read Config.ui.theme, Config.ui.banner
  write Config.ui.theme
{
  let cur = Config.ui.theme.get()?
  emit Config.ui.theme.set("dark")
  return Ok(unit())
}
```

- **Supported schema formats**: JSON (default), `.env`, `.toml`, `.yaml` / `.yml`. Format-preserving lenses retain unmanaged keys, comments, and line endings (CRLF / LF).
- **Pure `fn` restrictions**: Cannot read/write schemas, call `emit`, call `print`, read `envArg` / `envArgs`, or call side-effecting `extern fn`.
- **Capability declarations**: `read Config` / `write Config` grants whole-schema access; prefer narrow dot paths such as `read Config.ui.theme` and `write Config.ui.theme`.
- **Dynamic keys**:
  - Read via allowlisted projection: `let view = Config.view("ui.theme", "ui.accent")?` then `view.getString(keyName)`.
  - Write/delete via staged emit: `emit Config.setDynamic(keyExpr, jsonStr(val))` or `emit Config.deleteDynamic(keyExpr)`.
- **Transactions**: `emit` stages updates into a `Plan` rather than writing disk immediately. Subsequent reads inside the same transaction observe staged writes. Returning `Ok(...)` from `main` commits atomically; returning `Err(...)` or panicking discards the staged `Plan`.
- **Alias rejection**: Two `schema` declarations resolving to the same underlying file (including via symlinks) fail at startup and during `probatio-apply`. Consolidate into one `schema`.

## 4. Proof Tags, Ordering, and Affine Consumption

```ire
tag GateChecked proves (Flags.freeze == false)
tag VersionVerified(target)
tag Ticket

flow ensureGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateChecked
{ ... }

flow commitRelease(next: SemVer)
  write Service.release.version
  requires GateChecked, VersionVerified(next)
  consumes Ticket
{ ... }
```

| Tag Form | Declaration / Clause | Semantics |
| :--- | :--- | :--- |
| Bare | `tag GateChecked` | Ordering stage marker. |
| Value-bound | `tag Approved(flag: FlagName, next: Percent)` | Binds 0..N typed or untyped argument values. |
| Predicate-contract | `tag GateChecked proves (Flags.freeze == false)` | Discharged when the tag is produced (built-in or `--solver`). |
| Affine | `consumes Ticket` | Single-use; double use or loop consumption fails statically; emitted Go zeroes/deletes slot immediately. |

- **Propagation & invalidation**:
  - `let alias = next` preserves bound proofs.
  - Reassigning a `var`, diverging branch merges, loop mutations, or writes / write-capable `flow` calls overlapping a tag's read keys invalidate the proof.
- **Scoped dependent tags (`scoped under`)**: Declare `tag Child scoped under ParentA, ParentB` to cascade-invalidate dependent tags (transitively, at base-tag granularity) whenever a parent is consumed, write-invalidated, or re-issued (on `Ok`/`?` for `Result`-returning flows; same-flow `produces Parent, Child` keeps the new child). Cycles fail with `E_TAG_SCOPE_CYCLE`; producing a scoped tag without keeping direct parents live fails with `E_TAG_SCOPE_PARENT_MISSING`.
- **Entrypoint rule**: `entry flow main()` cannot declare unproved `requires`.
- **Terminal state declarations (`terminal`)**: Declare intentional stuck states at top level so `probatio-ire prove` counts them under `terminal_states` instead of failing with `DEADLOCK_STATE`:
  - Empty state `{}`: `terminal;`, `terminal`, `terminal ()`, or `terminal ();`.
  - Non-empty tag set: `terminal Done, Audited` or `terminal (Done, Audited);` (deduplicated and sorted; undeclared tags fail with `E_UNKNOWN_TAG`).
  - `terminal` is a contextual keyword (valid as variable, parameter, struct field, or `flow` identifier).

## 5. Go Stdlib Interop (`extern`) and `std/*`

Non-variadic Go standard library functions can be bound:

```ire
extern pure fn strings.TrimSpace(s: string) -> string as trimSpace
extern fn os.Getenv(key: string) -> Result<Username, Error> as getUser
```

- **Return lifting**: Supports 0 returns, 1 return, `(T, error)` / `error` lifted via `-> Result<T, Error> from error`, and `(T, bool)` lifted via `-> Option<T> from bool`.
- **Boundary types**: `bytes`, `uint64`, `List<T>`, `Map<string, V>`, `opaque type` (deep-clone-verified types such as `*"math/big".Int`), and Go width annotations (`int64`, `int as rune`).
- **Bundled `std/*` modules** (import with `import "std/<pkg>"`): `bytes`, `math`, `math/big`, `math/bits`, `path`, `strconv`, `strings`, `unicode/utf8`.
- **Purity note**: `extern pure fn` outside curated stdlib functions yields `INCONCLUSIVE` in `probatio-verify` unless backed by a verified `--purity-lock`.

## 6. Common Diagnostics and Repair Patterns

Always inspect `category` (`code_fix`, `contract_change`, `internal_compiler_error`) in `check --json` / `diagnose --json`.

| Code | Typical Cause | Standard Fix |
| :--- | :--- | :--- |
| `E_ACCEPT_FAIL` / `E_REJECT_FAIL` | `type` constraint disagrees with its own `accept`/`reject` examples | Fix the constraint or self-test (ask user if relaxing contract). |
| `E_FLOW_ORDER` | Missing `requires` tag before calling a `flow`, or proof invalidated by write/`var` mutation | Call producer `flow` earlier or re-establish proof after mutation; run `synthesize --goal <flow>` to find valid call paths. |
| `E_TAG_CONSUMED` / `E_TAG_CONSUMED_IN_LOOP` | Affine `consumes` tag used twice or inside a loop | Mint a fresh tag per consumption or move consumption outside the loop. |
| `E_TAG_SCOPE_CYCLE` | Cyclic `scoped under` tag hierarchy | Remove a `scoped under` edge to restore a DAG. |
| `E_TAG_SCOPE_PARENT_MISSING` | Flow `produces` a `scoped under` tag without keeping direct parent tags live | Ask the user before adding `requires <Parent>` / `produces <Parent>` or removing the overlapping `write`. |
| `E_OVERFLOW` / `E_DIV_ZERO` | Interval/difference analysis could not prove `int64` arithmetic or divisor non-zero | Narrow input types (`where min..max`), add explicit guard checks, or use `math/big`. |
| `E_TAG_PROOF_FAILED` | Counterexample violates `tag ... proves (...)` | Add the missing guard check before returning `Ok(...)` in the producer `flow`. |
| `E_TAG_PROOF_UNVERIFIED` | Predicate could not be discharged automatically (fails when `--require-proof` is set) | Re-run with `--solver <z3>` or simplify the predicate/guard so intervals can discharge it. |
| `DEADLOCK_STATE` (`prove`/`diagnose`) | Reachable tag set has no enabled outgoing `flow` and is not declared `terminal` | Classified as `contract_change`. Follow the `hint`: ask the user before declaring `terminal;` / `terminal <Tag...>` for an intentional end state, adding `scoped under <Parent>` for dependent tags on multi-tag states, or adding the missing outgoing `flow` transition. |
