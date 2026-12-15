# Probatio Ire

**Go 向け 変数・関数・ファイル型定義システム**です。`.ire` ソースを型・制約・I/O 権限・処理順／値束縛タグまで静的検査し、**Go 1.27（外部依存ゼロ）の隔離モジュール構成へコンパイルしてネイティブ実行ファイルを作る**言語ツールチェーンです。

## 名前の由来

- **Probatio（プロバティオ）**: ラテン語で「検証・証明・吟味」を意味する名詞です。候補だった `Proba`（「試せ・証明せよ・承認せよ」の命令形）と `Stipulatio`（古代ローマ法の厳格な要式契約）を掛け合わせる過程で生まれました。
- **Ire（イレ）**: ラテン語で「行くこと」を意味する動詞 `eo` の不定法で、コンパイル先の **Go** になぞらえたサブネームです。将来ほかの言語へ展開する際も、`Probatio Ferrugo`（Rust＝鉄錆）や `Probatio Serpens`（Python＝蛇）のように並べるシリーズ命名を想定しています。
- **CLI / 拡張子**: 単体の `probatio` や `pire` は既存のパッケージ・ツールと重なるため、CLI 名は **`probatio-ire`**、ソース拡張子は **`.ire`** を採用しています。

## 主な仕組み

- **パッケージ隔離と非消去の制約型**: 生成 Go モジュールは `internal/sealed/internal/mint`（証人発行トークン。Go の `internal` パッケージ規則により `package main` から import 不可）、`internal/sealed`（`Probatio_*` 非公開フィールド構造体と `Tag_*` 証明証人）、`internal/sealed/caps`（`flow` ごとの狭域権限ハンドル `Cap_<flow>`）、`main.go`（`rt.Tx` に直接触れない本体）の 4 層と `rt` ランタイムに分かれます。
- **純粋関数 `fn` と権限付き `flow` の分離**: `fn` からはファイル読み書き・`emit`・`print`・CLI 引数取得・副作用付き `extern` を一切呼べません。`flow` には `read` / `write` 権限を明示します。
- **処理順タグ・複数引数型付きタグ・述語契約付きタグ (`tag ... proves (...)`)**: 引数なしの裸のタグ（`tag GateChecked`）に加え、0〜N 個の型付き／型なしパラメータを持つ値束縛タグ（例: `tag RolloutApproved(flag: FlagName, next: Percent)`。`rt.CanonicalTagKey` で正規化し、`JsonVal` は空白・キー順・エスケープを統一しつつ $2^{53}$ 超の任意精度整数を丸めずに保持します（汎用フォールバック部のみ `fmt.Sprintf` 内部で `reflect` を利用）。またタグ発行時に読み取り対象キーの書き込み世代を刻印し、実行時にも `AssertFresh` で重複書き込みによる陳腐化を検出します）と、発行時の中身まで保証する `tag Name(...) proves (<expr>)` に対応しています。通常の `probatio-ire check` は組み込みの健全な経路判定で証明・反例検出（`COUNTEREXAMPLE` は即失敗）を行い、非線形算術など未解決のものだけ `UNVERIFIED` で通します。`probatio-ire prove` や `probatio-ire check --require-proof [--solver <bin>]` では未解決も失敗扱いにできます。`let` エイリアスは証明を引き継ぎ、`var` 再代入・分岐合流・ループ内変更・`read` 重複先への `emit` は証明を無効化します。
- **Plan v2 ステージング & Read-Your-Own-Writes & 厳格 JSON**: `emit` は即座にディスクを書き換えず、`Plan` に積んで `main` 終了時に一括反映します。同一トランザクション内の `emit` 後の再読み取りにはステージ済みの最新値（Read-Your-Own-Writes）を返しつつ、元のファイル内容と SHA-256 は保持し、直接 `Commit()` でも読み取り専用ファイルを含めて外部変更の競合を検出します。全体書き込み（`write Schema`）でも未宣言キーへの `setDynamic` / `deleteDynamic` は拒否され、宣言外領域は元のバイト列のまま保たれます。組み込みの RFC 8259 厳格パーサ（`runtime/rt/jsonraw.go`）は重複キー（`\uXXXX` 経由含む）・無効 UTF-8・末尾ゴミ・512 段超のネストを拒否します。
- **独立バイナリ `probatio-apply` / `probatio-verify`**: どちらも `probatio-ire/internal/*` を一切 import しません（Go 標準ライブラリと `probatio-ire/runtime/rt` のみ）。
  - `probatio-apply`: `plan` v2 JSON を単独で厳格再検証し（正規化済み相対スラッシュパス限定・全入力ファイルの SHA-256・スキーマ宣言キーと制約・`policy.json` による `manifest_sha256` / `flow_writes` / `schemas` 固定・Go の `os.Root` によるシンボリックリンク非経由のパス固定）、1 ファイルずつ原子的（作成 → `Sync` → `Close` → `Rename` → 親ディレクトリ `Sync`）に適用します。適用前の逆計画 JSON を吐く `--rollback-out <file>` と、最小限の許可済み環境変数だけを渡して対象バイナリを再実行照合する `--replay-bin <bin>` を備えます。
  - `probatio-verify`: `emit-go --out-dir <dir>` で出力した Go モジュールを `go/parser` / `go/ast` / `go/types` で独立監査し（`Mint_<Tag>` / `AssertBound` の引数順・個数一致も含む）、`0 = PASS`、`1 = FAIL`（`INCONCLUSIVE` より優先）、`2 = INCONCLUSIVE`、`3 = USAGE` を返します。`--purity-lock <file>` 指定時は、参照される `extern pure` 関数をロックファイルの申告任せにせず `$GOROOT/src` から毎回独立再解析して改ざんを拒否します（免除済み項目は `--waivers <file>` で照合）。
- **契約マニフェスト / 依存 DAG / AI ツール用 JSON Schema / 厳格 diff / trace-check v2**: `manifest` サブコマンドで `manifest.json`・`policy.json`（`manifest_sha256` / `flow_writes` / `schemas` 固定）に加え、ファイル・`flow`・`tag` の依存関係と循環を出力する `--format dag`（Mermaid）/ `dag-json`、LLM 等のツール定義にそのまま渡せる Draft 2020-12 厳格スキーマ `--format tools-schema`（`x-probatio` 拡張付き）を出力できます。`diff` は `rt.ParseStrictJSON` で厳格読込し、`tag` の `proves` 削除／変更も `HIGH` 差分として検出します。`trace-lock.json` は `version: 2` の順序付きイベント配列で、旧 v1 形式は拒否されます。
- **検査付き `int64` 演算・2 変数差分制約付き区間解析・`proof.lock.json`**: 任意精度 `math/big.Int` 閉区間解析に加えて 2 変数間の差分制約（$x - y \le c$）を追跡し、`0 <= a && a <= b` のときの `b - a` 等を安全証明します。さらに `prove --solver z3 --proof-lock-out proof.lock.json` で Z3 の証明結果を保存し、`emit-go` / `build` に `--proof-lock proof.lock.json` を渡すと検証済み演算の冗長な実行時チェックを安全に省けます（式や前提が少しでも変われば不一致エラーとなり（ファイル名や行番号の移動・コメント追記だけでは無効化されない意味ハッシュを採用し、ソルバ版数・フラグ・シードも記録）、期待ハッシュ値は表示しません）。未証明の演算は `rt.SafeAdd` / `SafeSub` / `SafeMul` / `SafeNeg` / `SafeDiv` / `SafeMod` で保護します。
- **使い捨て（アフィン）証明タグ (`consumes`)**: 借用参照の `requires` に加え、1 回限り消費する `consumes Tag` / `consumes Tag(x)` に対応しています。エイリアス経由の二重消費（`E_TAG_CONSUMED`）、片側分岐消費後の再利用、ループ内の外側タグ消費（`E_TAG_CONSUMED_IN_LOOP`）を拒否し、生成コードは一時変数へムーブ直後に `ZeroTag_*()` / `delete(...)` でスロットを消去します（`probatio-verify` も独立検査）。
- **組み込み BFS モデル検査 (`prove`)・手順自動合成 (`synthesize`)・SMT-LIB2 (`emit-smt`)**: `match` 式・`while` / `for in`・`break` / `continue` を含むフロー制御グラフ上でタグ遷移を検査し、禁止状態（`--forbid TagA,TagB`、複数指定可）・到達目標（`--goal <flow|tag>`）・正常終了状態の明示宣言（トップレベル `terminal` または `terminal TagA, TagB`）をチェックできます。`synthesize --goal <flow|tag>` で目標に届く最短の `flow` 呼び出し手順を `text` / `json` / `ire` / `mermaid` 形式で生成できます。`--solver z3` を渡すと `tag ... proves (...)` と `QF_BV` 算術検証条件を外部 Z3 で常駐インクリメンタルかつ並列に放電し、反例値を表示します（文字列型の `nonempty` / `len` / `pattern` 制約にも対応）。
- **拡張 FFI・`opaque type`・埋め込み `stdlib`・純粋性スキャナ (`scan-purity`)**: `bytes` / `uint64` / `List<T>` / `Map<string, V>`（境界で `rt.Copy*` 防御コピーを強制）、`int64` / `rune` 等の Go 幅注釈、`Result<T, Error> from error`・`Option<T> from bool` の多値リフト、ディープクローン検証済みの不透明型 `opaque type`、`import "std/..."` を備えます。`scan-purity` は `.h` を含むファイルハッシュ・推移依存 `dep_files`・非公開 init 後不変グローバル・`read_only_params`・`PURE_ISOLATED_MUT` 分類を記録し、`--impact` で純粋化を阻むブロッカーを影響度順にランキング表示します。
- **型宣言の自己テストと 3 分類の構造化診断（`--json`）**: `type` に `accept(...)` / `reject(...)` を書くとコンパイル時に自己検査します。診断は `code_fix`、`contract_change`、`internal_compiler_error`（`do_not_workaround: true`）に分類されます。

## 同梱サンプル

- `examples/release_gate/`: 2 ファイル（`service.json` / `flags.json`）をまたぐ本番想定リリース＆フィーチャーフラグ管理 CLI（裸のタグと値束縛タグ `VersionVerified(target)` / `RollbackVerified(target)` を併用）
- `examples/dogfood_baseline/`: テスト結果 JSON（`status == "SUCCESS"`, `false_green == 0`）と `manifest diff` JSON（`high_count == 0` または承認チケット）および値束縛タグ `PolicyHashChecked(hash)` で `baseline_policy.json` の更新をゲートするドッグフーディング用 CLI
- `examples/theme_app/`: 最小構成のチュートリアル用サンプル
- `examples/formal_stdlib/`: アフィン `consumes`・区間解析安全 `int64`・`from error` リフト・不透明 `BigInt`・埋め込み `std/*` import の確認用サンプル
- `examples/bad_cases/`: 各種ルール違反と JSON 診断出力の確認用サンプル

## 動作要件

- Go 1.27 以上（標準ライブラリのみ・外部パッケージ不要。`go.mod` および生成モジュールは `go 1.27` を指定）
- 任意: Z3（`probatio-ire prove --solver z3` で `QF_BV` 算術検証条件を自動放電したい場合のみ）

## クイックスタート

```bash
go build -o probatio-ire ./cmd/probatio-ire
go build -o probatio-apply ./cmd/probatio-apply
go build -o probatio-verify ./cmd/probatio-verify

# 1. 静的チェック（正常ケース / 意図的な違反ケース）
./probatio-ire check examples/release_gate
./probatio-ire check --json examples/bad_cases

# 2. 設定 JSON だけを厳格検査（相対パスはカレントディレクトリ基準で解決）
(cd examples/release_gate && ../../probatio-ire validate .)

# 3. 隔離 Go モジュールを書き出して独立検証器で監査（0=PASS, 1=FAIL, 2=INCONCLUSIVE）
./probatio-ire emit-go examples/release_gate --out-dir /tmp/rg_mod
./probatio-ire manifest --format json examples/release_gate > /tmp/rg_manifest.json
./probatio-ire manifest --format policy examples/release_gate > /tmp/rg_policy.json
./probatio-verify --json /tmp/rg_mod /tmp/rg_manifest.json

# 4. Plan v2 JSON と Trace v2 JSON を生成（ファイルは書き換えない）
(cd examples/release_gate && ../../probatio-ire plan --plan-out /tmp/plan.json --trace-lock /tmp/trace.json . -- release 1.5.0 yuzuko REL-2048)

# 5. flow 単位のアクセスログ検証
./probatio-ire trace-check /tmp/trace.json examples/release_gate

# 6. 独立 applier でポリシー・SHA-256 検証付きチェック（実適用する場合は --check-only を外す）
./probatio-apply --dir examples/release_gate --policy /tmp/rg_policy.json --check-only --json /tmp/plan.json

# 7. 契約マニフェスト差分（HIGH 差分で終了コード 1）
./probatio-ire diff --fail-on-expand --json /tmp/rg_manifest.json examples/release_gate
```

Windows 11（PowerShell 5.1 / PowerShell 7）では `.\run.ps1` からビルド・実行・`-Verify`・`-PlanOut`・`-Apply`・`-TraceLock` をまとめて呼び出せます。

```powershell
.\run.ps1 -Verify
.\run.ps1 -PlanOut plan.json -TraceLock trace.json -QuietUnused release 1.5.0 yuzuko REL-2048
.\run.ps1 -PlanOut plan.json -Apply -PolicyOut policy.json release 1.5.0 yuzuko REL-2048
.\run.ps1 -App examples\dogfood_baseline -DryRun 1.1.0 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb yuzuko
```

## CLI コマンド一覧

### `probatio-ire`

| コマンド | 用途 |
| --- | --- |
| `probatio-ire check [--json] [--require-proof] [--solver <bin>] <path>` | 単一 `.ire` ファイルまたはディレクトリ直下の `.ire`（非再帰）を構文・型・権限・`proves (...)` 検査（`--require-proof` で未解決証明も失敗扱い） |
| `probatio-ire emit-go [-o <file> \| --out-dir <dir>] [--proof-lock <file>] [--json] <path>` | 検査済みの生成 Go ソース（`main.go` または隔離モジュール一式）を出力（`--proof-lock` で Z3 証明済みチェックを省略可） |
| `probatio-ire build [-o <bin>] [--proof-lock <file>] [--json] <path>` | 組み込みランタイムを同梱してネイティブ実行ファイルを生成 |
| `probatio-ire run [--dry-run] [--plan-out <file>] [--trace-lock <file>] [--json] <path> [-- args...]` | 一時ビルドしてカレントディレクトリで即実行 |
| `probatio-ire plan [--plan-out <file>] [--trace-lock <file>] [--json] <path> [-- args...]` | `probatio-ire run --dry-run` の短縮形（`--plan-out` 未指定時は標準出力へ Plan v2 JSON を出力） |
| `probatio-ire validate [--data <file>] [--json] <path>` | スキーマ対象の JSON / `.env` / `.toml` / `.yaml`（`.yml`）をビルドなしで厳格検証（`--data` はスキーマが 1 つのとき指定可） |
| `probatio-ire manifest [--format json\|text\|mermaid\|policy\|dag\|dag-json\|tools-schema] [--json] <path>` | 契約マニフェスト・`policy.json`・依存 DAG・AI ツール用 JSON Schema を決定論出力 |
| `probatio-ire diff [--fail-on-expand] [--json] <old-manifest.json> <path>` | 旧マニフェスト（厳格パース）との差分を `HIGH` / `MEDIUM` / `LOW` 順に表示。`--json` は `has_expansion`・`high_count`・`changes` を出力 |
| `probatio-ire trace-check [--quiet-unused] [--json] <trace-lock.json> <path>` | `version: 2` の順序付きイベント配列を厳格パースし、`flow` 単位で宣言権限と照合（旧 v1 形式は拒否） |
| `probatio-ire prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--goal <flow\|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>` | タグ遷移の BFS モデル検査・禁止状態／目標到達検証・`proves (...)` 検証・区間解析集計・任意ソルバによる `QF_BV` 放電と証明ロック出力 |
| `probatio-ire synthesize --goal <flow\|tag> [--from <t1,t2>] [--format text\|json\|ire\|mermaid] [--max-steps <N>] [--max-states <N>] <path>` | 指定タグまたは `flow` に到達する最短手順を BFS で自動合成 |
| `probatio-ire emit-smt [-o <file> \| --out-dir <dir>] [--fn <name>] [--json] <path>` | 算術オーバーフロー／ゼロ除算・戻り値制約の SMT-LIB2 (`QF_BV`) スクリプトを出力 |
| `probatio-ire scan-purity [-o\|--out <file>] [--pkg <import>]... [--src-dir <dir>] [--waivers <file>] [--impact] [--json]` | Go 標準ライブラリ（または `--src-dir`）の純粋性を静的解析し、`dep_files` 付きの `purity.lock.json` を生成（`--impact` でブロッカー影響度表示） |
| `probatio-ire agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] <path>` | 保有タグと束縛値に応じて AI へ公開するツールを動的に絞り込み、未解放ツールには最短の解放手順を案内 |
| `probatio-ire audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] <path>` | 無防備な書き込み・中身が空のゲート・常に真／偽の `proves`・満たせない型制約を点検し、境界値の具体例を表示 |
| `probatio-ire witness <keygen\|mint\|verify> ...` | オプションの Ed25519 電子署名付き承認チケット（`.witness.json`）の鍵作成・発行・検証／1 回限り消費（台帳ファイル指定） |

ビルド済みバイナリは単独実行時に `--dry-run`、`--plan-out <file>`、`--trace-lock <file>`、`-- <アプリ引数...>` を受け取れます（`--plan-out` 指定時は暗黙的に dry-run になります）。

### `probatio-apply` / `probatio-verify`

| コマンド | 用途 |
| --- | --- |
| `probatio-apply [--dir <base-dir>] [--policy <policy.json>] [--rollback-out <file>] [--witness-mermaid-out <file>] [--replay-bin <bin>] [--replay-sha256 <hex>] [--check-only] [--json] <plan.json>` | Plan v2 JSON（任意 `witnesses` 根拠メモ含む）を独立再検証して JSON / `.env` / `.toml` / `.yaml` へコメント・改行（CRLF/LF）保持で適用（クロスプロセスロック・隔離ディレクトリでの再実行照合・SHA-256 固定・Mermaid 図出力・逆計画出力） |
| `probatio-verify [--json] [--purity-lock <file>] [--waivers <file>] <module-dir> <manifest.json>` | `emit-go --out-dir` の生成モジュールを `go/parser` / `go/ast` / `go/types` で独立監査（`--purity-lock` 指定時は `$GOROOT/src` を毎回独立再解析） |

## 構文チートシート

同じディレクトリ直下の `.ire` ファイルは自動的にまとめてコンパイルされます（サブディレクトリは自動走査しません）。

### 型定義（ユニオン / 制約型 / `accept`・`reject`）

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

- 文字列 (`string`): `nonempty`, `len(min..max)`（UTF-8 ルーン数、整数境界のみ）, `pattern("regex")`, `contains("s")`, `prefix("s")`, `suffix("s")`
- 数値 (`int` = 64 ビット符号付き整数, `float64`): `min..max`（両端含む。`int` には整数境界のみ、`float64` は `NaN` を拒否）
- リテラルユニオン: 文字列リテラル同士、または整数リテラル同士の `|` 区切り（混在不可）
- 実行時パース: `Theme.parse(raw)` は `Result<Theme, Error>` を返します。名前付き制約型から基底プリミティブへの拡大は自動、逆向きはコンパイル時検証済みリテラル／定数のみ自動ボックス化されます。

### プリミティブ・コレクション・`Option` / `Result`

- 基本型: `Unit`, `string`, `int`, `float64`, `bool`, `Error`, `JsonVal`, `JsonView`
- 省略可能型: `T?`（`Some(x)` / `None`）。`if x != None`、ガード節 `if x == None { return ... }`、短絡条件で自動的に `T` に絞り込まれます。
- 失敗表現: `Result<T, Error>`（`Ok(x)` / `Err(error(msg))`）。戻り値が `Result` の関数 / `flow` では後置 `?` で早期リターンできます。
- コレクション: `List<T>`（`.len()`, `.get(i)`, `.append(x)`）、`Map<string, V>`（`.len()`, `.get(k)`, `.has(k)`, `.set(k, v)`）。空リテラルには型注釈が必要です。
- `struct`: 不変レコード。`s with { field: newVal }` で一部差し替えコピーを作成します。
- 変数と定数: `let x = ...`（不変）、`var x = ...`（可変）、トップレベル `const NAME = ...`。
- 文字列補間: `"hello ${name}"`（`\$` でリテラル出力）。
- 制御構文: `if` / `else if` / `else`（文専用）、`for item in list`、`while cond`、`break`、`continue`、`match`（式・文兼用、網羅性および到達不能アーム検査付き）。

### `schema` と `flow`（静的キー & 動的キー）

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

- `read Config` / `write Config` でスキーマ全体、ドットパス指定で個別キーを対象にします。
- 動的読み取りは `Config.view("ui.theme", ...)?`、動的書き込み／削除は `emit Config.setDynamic(keyExpr, jsonVal)` / `emit Config.deleteDynamic(keyExpr)` を使用します。
- `main` が `Err(...)` を返すか `panic` した場合、ステージ済み `Plan` は破棄されます。

### 処理順タグ・値束縛タグ (`tag` / `requires` / `produces`)

```ire
tag GateChecked
tag VersionVerified(target)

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
{ ... }
```

- 引数なしの裸のタグ、0〜N 個の型付き／型なしパラメータに束縛する値束縛タグ（例: `tag RolloutApproved(flag: FlagName, next: Percent)`）、さらに述語契約付きの `tag GateChecked proves (Flags.freeze == false)` を使えます。`entry flow main()` に未証明の `requires` は書けません。
- 値束縛タグは `verify(safe)?` のあとに未検証の `evil` を `commit(evil)` へ渡す誤用を `E_FLOW_ORDER` で拒否し、実行時も `AssertBound(...)` で照合します。
- `let alias = next` は証明を引き継ぎますが、`var` の再代入、異なる値を持つ分岐合流、ループ内再代入・書き込みでは証明が解除されます。
- タグを発行した `flow` の `read` 権限と重なるキーへ `emit`（静的／動的）または書き込み権限付き `flow` 呼び出しを行うと、対応する証明タグと未アンラップの `Result` 待機タグは無効化され、再検証が必要になります（無関係なキーへの書き込みでは維持されます）。

### Go 標準ライブラリ呼び出し (`extern`)

```ire
extern pure fn strings.TrimSpace(s: string) -> string as trimSpace
extern fn os.Getenv(key: string) -> Result<Username, Error> as getUser
```

- 単一戻り値または戻り値なしの非可変長 Go 標準ライブラリ関数をバインドします（`int` は Go 境界で `int` と相互変換）。
- `bytes` / `uint64` / `List<T>` / `Map<string, V>`、`opaque type`（`*"math/big".Int` 等ディープクローン検証済みポインタまたは値型）、Go 幅指定（`int64` / `int as rune` 等）、多値リフト（`-> Result<T, Error> from error` / `-> Option<T> from bool`）、埋め込みモジュール `import "std/strings"` 等に対応しています。
- `extern` の実シグネチャ整合性・`rt.Copy*` 防御コピー有無・`extern pure` 判定は `probatio-verify` で独立検査します。`--purity-lock <file>` を渡すと、Go バージョン・OS/ARCH・`$GOROOT/src/<pkg>` 各ファイルの SHA-256 を照合したうえでロックファイル確認済みの純粋関数を許可し、不一致時は `PURITY_LOCK_MISMATCH` で失敗します。

### Go 1.27 ローカル検証ワンライナー（Windows PowerShell / POSIX）

```powershell
go test ./... ; go run ./cmd/probatio-ire scan-purity --out purity.lock.json ; go run ./cmd/probatio-ire prove examples/release_gate
```

Go 1.27 環境では `runtime/rt/jsonraw_diff_go127_test.go`（`//go:build go1.27`）も含めて全テストが実行され、手元の Go 1.27 `$GOROOT/src` ダイジェストに紐づいた `purity.lock.json` が生成されます。

## 設計上の境界（できること・やらないこと）

- **OS サンドボックスではありません**: 型・契約境界および生成 Go モジュール構造の検査が対象であり、カーネルレベルの隔離や任意バイナリの封じ込めは対象外です。
- **複数ファイルのコミット**: 全対象スキーマをメモリ検証し、読み取り専用入力を含む SHA-256 照合を通過したあと、ファイルごとに一時ファイル作成 → `Sync` → `Close` → 原子的 `Rename` を行います。複数ファイル間にまたがる停電耐性付き分散 2 相コミット（2PC）ではありません。
- **シンボリックリンク別名**: 同一実体ファイルを指す複数 `schema` 宣言は実行開始時および `probatio-apply` 実行時に拒否します。
- **トレースの信頼境界**: `trace-lock.json` v2 は生成バイナリ内のランタイムが出力する自己申告ログであり、OS 監査（`seccomp` / `auditd` 等）の代替ではありません。
- **ロックファイルの運用境界**: `proof.lock.json` は未署名の整合性／陳腐化検出用ロックファイルのため、信頼できる CI / リポジトリ上で `prove --solver z3 --proof-lock-out` により生成・保護してください。`purity.lock.json` は利用環境の Go バージョン・OS/ARCH に紐づくため、環境を変更した際（例: Windows 環境）は `go run ./cmd/probatio-ire scan-purity --out purity.lock.json` で再生成してください。
- **テストと差分検証**: `runtime/rt/jsonraw.go` の verbatim バイト列保持パーサは、Go 1.27 標準の `encoding/json/jsontext`（`AllowDuplicateNames(false)`, `AllowInvalidUTF8(false)`）との差分テストおよび `FuzzParseStrictJSON` を備えています（ネスト上限のみ `rt.ParseStrictJSON` が意図的に 512 段へ制限）。
