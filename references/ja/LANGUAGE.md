# Probatio Ire 言語リファレンス

← [README](../../README.md) | [English](../en/LANGUAGE.md)

`.ire` ソースコードの型システム、ファイルスキーマ、純粋関数、`flow` 権限、証明タグ、Go 標準ライブラリ連携（`extern`）の仕様をまとめています。同じディレクトリ直下に置いた `.ire` ファイルは自動的にまとめてコンパイルされます（サブディレクトリは走査しません）。

## 目次

- [型定義と制約](#型定義と制約)
- [型とデータ構造](#型とデータ構造)
- [束縛と制御構文](#束縛と制御構文)
- [ファイルスキーマ (`schema`) と手順 (`flow`)](#ファイルスキーマ-schema-と手順-flow)
- [証明タグと処理順・鮮度管理](#証明タグと処理順鮮度管理)
- [構造化診断の分類](#構造化診断の分類)
- [Go 標準ライブラリ連携 (`extern`)](#go-標準ライブラリ連携-extern)
- [埋め込み標準ライブラリ (`std/*`) と境界監査](#埋め込み標準ライブラリ-std-と境界監査)
- [関連ドキュメント](#関連ドキュメント)

## 型定義と制約

`type` 宣言でリテラルユニオン型や制約付きプリミティブ型を定義します。`accept(...)` / `reject(...)` の自己テストはコンパイル時に評価され、通らない値があると `E_ACCEPT_FAIL` / `E_REJECT_FAIL` で失敗します。実行時には `Theme.parse(raw)` のように `.parse(...)` を呼び、`Result<Theme, Error>` を受け取ります。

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

| 対象型 | 指定できる制約 | 境界・制約の補足 |
| :--- | :--- | :--- |
| `string` | `nonempty`, `len(min..max)`, `pattern("regex")`, `contains("s")`, `prefix("s")`, `suffix("s")` | `len` の単位は UTF-8 ルーン数で、整数境界のみ指定できます。 |
| `int` | `min..max` | 符号付き 64 ビット整数、両端を含みます。整数境界のみ指定できます。 |
| `float64` | `min..max` | 両端を含みます。実行時パースでは `NaN` および無限大（`±Inf`）を拒否します。 |
| リテラルユニオン | `"a" \| "b"` または `1 \| 2` | 文字列リテラルと整数リテラルは混在できません。 |

名前付き制約型から基底プリミティブ型への拡大は自動で行われます。逆向きの縮小は、コンパイル時に制約充足を確認できたリテラルや定数のみ自動でボックス化されます。

## 型とデータ構造

| 分類 | 要素 | 補足 |
| :--- | :--- | :--- |
| 基本型 | `Unit`, `string`, `int`, `float64`, `bool`, `bytes`, `uint64`, `Error`, `JsonVal`, `JsonView` | `int` は 64 ビット符号付き整数です。 |
| 省略可能型 | `T?`（`Some(x)` / `None`） | `if x != None`、ガード節 `if x == None { return ... }`、短絡条件で自動的に `T` へ絞り込まれます。 |
| 失敗表現 | `Result<T, Error>`（`Ok(x)` / `Err(error(msg))`） | 戻り値が `Result` の `fn` / `flow` 内では後置 `?` で早期リターンできます。 |
| コレクション | `List<T>`（`.len()`, `.get(i)`, `.append(x)`）、`Map<string, V>`（`.len()`, `.get(k)`, `.has(k)`, `.set(k, v)`） | 空リテラルには型注釈が必要です。 |
| 不変レコード | `struct` | `s with { field: newVal }` で一部フィールドを差し替えた新しいコピーを作ります。 |

## 束縛と制御構文

- **束縛と定数**: `let x = ...`（不変）、`var x = ...`（可変）、トップレベル `const NAME = ...` を使えます。文字列補間は `"hello ${name}"` です（`\$` でリテラル出力）。
- **制御構文**: `if` / `else if` / `else`（文専用）、`for item in list`、`while cond`、`break`、`continue`、`match`（式・文兼用、網羅性と到達不能アームを検査）を使えます。

## ファイルスキーマ (`schema`) と手順 (`flow`)

関数は純粋関数 `fn` と、入出力権限を持つ `flow` に分かれます。純粋関数 `fn` からはファイル読み書き、`emit`、`print`、CLI 引数取得、副作用付き `extern` を呼び出せません。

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

- **対応フォーマット**: JSON（既定）、`.env`、`.toml`、`.yaml` / `.yml`。宣言外キーやコメント、改行（CRLF / LF）を保ったまま更新します。
- **権限の粒度**: `read Config` / `write Config` でスキーマ全体、ドットパス指定（例: `Config.ui.theme`）で個別キーに権限を絞ります。
- **動的キー操作**: 動的読み取りには `Config.view("ui.theme", ...)?`、動的書き込み・削除には `emit Config.setDynamic(keyExpr, jsonVal)` / `emit Config.deleteDynamic(keyExpr)` を使います。
- **トランザクション挙動**: `emit` はディスクを即座に書き換えず、`Plan` に積んで `main` が `Ok(...)` で終了したときに一括反映します。同一トランザクション内の再読み取りにはステージ済みの最新値が返ります。`main` が `Err(...)` を返すか `panic` した場合は `Plan` ごと破棄されます。
- **別名ファイルの拒否**: 複数の `schema` 宣言がシンボリックリンク等で同一の実体ファイルを指す場合、実行開始時および `probatio-apply` 実行時に拒否されます。共有する場合は 1 つの `schema` にまとめます。

## 証明タグと処理順・鮮度管理

`flow` には `read` / `write` 権限に加えて、処理の順序や前提条件を表す証明タグを宣言できます。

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

| タグ種別 | 書き方 | 保証する内容 |
| :--- | :--- | :--- |
| 裸のタグ | `tag GateChecked` | 指定した処理段階を通過した事実を表します。 |
| 値束縛タグ | `tag RolloutApproved(flag: FlagName, next: Percent)` | 0〜N 個の型付きまたは型なしパラメータ値と結びつけて検証します。 |
| 述語契約タグ | `tag GateChecked proves (Flags.freeze == false)` | 発行時点で述語式が成り立つことまで検査します。 |
| アフィンタグ | `consumes Tag` | 1 回限り消費できます。二重消費はコンパイル時に拒否し、生成コードでは消費直後にゼロ化・削除します。 |

- **証明の引き継ぎと失効**: `let alias = next` は証明を引き継ぎます。一方、`var` への再代入、異なる値を持つ分岐の合流、ループ内の再代入や書き込み、先行タグの読み取りキーと重なる書き込み・権限付き `flow` 呼び出しが起きると、その証明は無効化されます。
- **エントリポイントの制約**: `entry flow main()` は呼び出し元を持たず前提を外部から満たせないため、未証明の `requires` を宣言できません。

### 従属タグのスコープ宣言 (`scoped under`)

2 軸以上の状態を持つプロトコルでは、親タグ失効後に残った従属タグが偽陽性の `DEADLOCK_STATE` を生むことがあります。親タグの寿命に紐づくタグには `scoped under` を明示します（既存の `scoped under` を持たないタグの意味論は変わりません）。

```ire
tag Awake
tag Sleeping
tag HasSnack scoped under Awake
tag SnackWarm scoped under HasSnack

flow wake() produces Awake {}
flow grabSnack() requires Awake produces HasSnack {}
flow sleep() consumes Awake produces Sleeping {}
```

- **連動失効の 3 契機**: 親タグが `consumes` されたとき、親タグの読み取りキーと重なる `write` で失効したとき、親タグが `produces` で再発行されたときに、すべての推移的従属タグを失効させます（同一 flow が `produces` に親子両方を含む場合は再発行後の新しい子が残ります）。`Result` を返す flow による再発行では、`?` または `match` の `Ok` 確定時点で失効し、`Err` 経路では既存タグを維持します。
- **複数親・多段ネスト・循環禁止**: `scoped under A, B` の複数親や多段ネストを許可します。自己参照を含む循環依存は `E_TAG_SCOPE_CYCLE` で失敗します。
- **親保有の静的必須**: `Child` を `produces` する flow は、各直接親タグを `requires`（かつ親を失効させる `write` がない状態）または `produces` で保持する必要があります。違反は `E_TAG_SCOPE_PARENT_MISSING` です。
- **パラメータ付きタグの扱い**: 連動失効はベースタグ単位で行われ、親タグ失効時はパラメータ付き従属タグ `Child(...)` も全件クリアされます。
- **文脈キーワード**: `scoped` と `under` は `tag` 宣言内でのみキーワードとして解釈されるため、変数名・フィールド名・関数名としても使用できます。`proves (...)` とは任意の順序で併記できます。

### 正常終了状態の宣言 (`terminal`)

`probatio-ire prove` のグローバル状態探索は、後続遷移可能な `flow` が存在しない到達可能状態を見つけると既定で `DEADLOCK_STATE` として失敗します。意図した正常終了状態がある場合は、トップレベルに `terminal` 宣言を記述して受理対象を明示します。

```ire
tag Start
tag Done
tag Audited

// 空のタグ集合 {} を正常終了状態として許可する（`terminal` / `terminal ()` / `terminal ();` も可）
terminal;

// 指定したタグ集合 {Audited, Done} を正常終了状態として許可する（括弧や末尾セミコロンは省略可）
terminal Done, Audited
terminal (Done, Audited);
```

- **正規化と静的検査**: `terminal` に並べたタグ集合は重複排除のうえ辞書順で正規化されます（順序違い・重複指定は同じ状態集合として扱われます）。未宣言のタグ名を書くと型チェック時に `E_UNKNOWN_TAG` で失敗します。
- **モデル検査上の扱い**: 行き止まり状態が宣言済みの `terminal` と一致した場合、`DEADLOCK_STATE` は発生せず `terminal_states` として集計されます。未宣言の行き止まり状態では `DEADLOCK_STATE` となり、該当状態向けの `terminal` 宣言ヒントが出力されます。
- **文脈キーワード**: `terminal` はトップレベル宣言でのみキーワードとして解釈されるため、変数名・引数名・構造体フィールド名・`flow` 名としても使用できます。

## 構造化診断の分類

`probatio-ire check --json` や `diagnose --json`（詳細は [`references/ja/CLI.md`](./CLI.md)）が返す各診断は、以下の 3 分類を持ちます。

- `code_fix`: 呼び出し側や実装コードの修正で解消できる違反
- `contract_change`: 権限・型境界など契約定義の見直しを伴う違反
- `internal_compiler_error`（`do_not_workaround: true`）: コンパイラ内部エラー

## Go 標準ライブラリ連携 (`extern`)

非可変長の Go 標準ライブラリ関数を `extern` でバインドできます。

```ire
extern pure fn strings.TrimSpace(s: string) -> string as trimSpace
extern fn os.Getenv(key: string) -> Result<Username, Error> as getUser
```

- **戻り値のリフト**: 戻り値なし・単一戻り値に加え、Go の `(T, error)` / `error` を `-> Result<T, Error> from error` に、`(T, bool)` を `-> Option<T> from bool` にリフトできます。`int` 型は Go 境界で Go の `int` と相互変換されます。
- **境界型と幅指定**: `bytes`、`uint64`、`List<T>`、`Map<string, V>`、`opaque type`（`*"math/big".Int` などディープクローン検証済みのポインタ型・値型）、Go 幅指定（`int64`、`int as rune` 等）に対応しています。

## 埋め込み標準ライブラリ (`std/*`) と境界監査

- **`std/*` ラッパー**: `import "std/strings"` の形式で、組み込みの 8 パッケージ（`bytes`, `math`, `math/big`, `math/bits`, `path`, `strconv`, `strings`, `unicode/utf8`）を利用できます。
- **境界の独立監査**: `extern` のシグネチャ整合性・`rt.Copy*` による防御コピー有無・`extern pure` の純粋性は `probatio-verify` で独立監査します（[`references/ja/CLI.md`](./CLI.md)）。`--purity-lock <file>` を渡した場合は、Go バージョン・OS/ARCH・`$GOROOT/src/<pkg>` のハッシュも照合します（不一致時は `PURITY_LOCK_MISMATCH`）。

## 関連ドキュメント

- コマンド・フラグ・終了コード: [`references/ja/CLI.md`](./CLI.md)
- 内部アーキテクチャ・信頼境界: [`references/ja/ARCHITECTURE.md`](./ARCHITECTURE.md)
- ビルド・テスト・ワークフロー追試: [`docs/DEVELOPMENT.md`](../../docs/DEVELOPMENT.md)
