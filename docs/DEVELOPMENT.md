# Probatio Ire 開発・詳細仕様ガイド

[README (日本語)](../README.md) | [README (English)](../README.en.md) | [日本語](./DEVELOPMENT.md) | [English](./DEVELOPMENT.en.md)

このドキュメントは、[`README.md`](../README.md) から分離した内部アーキテクチャ、実行時依存、設計上の境界、全 CLI リファレンス、構文チートシート、テスト・検証手順をまとめています。

## 目次

- [動作要件と実行時依存の切り分け](#動作要件と実行時依存の切り分け)
- [アーキテクチャと検証パイプライン](#アーキテクチャと検証パイプライン)
- [設計上の境界（できること・やらないこと）](#設計上の境界できることやらないこと)
- [手元でのテスト・追試](#手元でのテスト追試)
- [詳細リファレンス（全 CLI・構文・ワークフロー）](#詳細リファレンス全-cli構文ワークフロー)
- [LICENSE](#license)

## 動作要件と実行時依存の切り分け

`go.mod` のモジュール依存は Go 標準ライブラリのみですが、サブコマンドによって実行時に外部の `go` コマンドやソルバを呼び出すかどうかが異なります。

| 区分 | 対象コマンド | 実行時の外部依存 |
| :--- | :--- | :--- |
| **配布バイナリ単体で動作** | `probatio-ire` の `check`（`--solver` 未指定時）, `emit-go`, `validate`, `manifest`, `diff`, `trace-check`, `prove`（組み込み検査のみ）, `synthesize`, `emit-smt`, `agent-tools`, `audit-gaps`（`--solver` 未指定時）, `witness` / `probatio-apply`（`--replay-bin` 未指定時） | なし |
| **Go 1.27 以上が必要** | `probatio-ire build`, `run`, `plan`, `scan-purity` / `probatio-verify` | 内部で `go build` / `go list` / `go env`（および `scan-purity` / `--purity-lock` 時は `$GOROOT/src`）を参照 |
| **任意で外部 Z3 が必要** | `probatio-ire check --solver <bin>`, `prove --solver <bin>`, `audit-gaps --solver <bin>` | 指定した `z3`（または [tools/pyz3shim](../tools/pyz3shim/README.md)） |

## アーキテクチャと検証パイプライン

```mermaid
flowchart LR
  SRC[".ire + schema config"] --> IRE["probatio-ire (check / prove / emit-go / plan)"]
  IRE --> MOD["Isolated Go Module (main / sealed / caps / mint / rt)"]
  IRE --> MAN["manifest.json / policy.json"]
  IRE --> PLAN["Plan JSON"]
  MOD --> VER["probatio-verify (independent AST & purity audit)"]
  MAN --> VER
  PLAN --> APP["probatio-apply (re-verify & atomic write)"]
  MAN --> APP
```

### 型・純粋性・権限・処理順をコンパイル時に固定する

`type` 宣言はリテラルユニオンや範囲・文字列制約（`nonempty`, `len`, `pattern`, `contains`, `prefix`, `suffix`）に加え、`accept(...)` / `reject(...)` による自己テストをコンパイル時に実行します。構造化診断（`--json`）は `code_fix`、`contract_change`、`internal_compiler_error`（`do_not_workaround: true`）の 3 分類を返します。

関数は純粋関数 `fn` と権限付き `flow` に分かれ、`fn` からはファイル読み書き・`emit`・`print`・CLI 引数取得・副作用付き `extern` を一切呼べません。`flow` には `read` / `write` 権限と、以下の 4 種類の証明タグを宣言できます。

- **裸のタグ (`tag`)**: 処理段階の通過のみを表す軽量タグ
- **値束縛タグ (`tag Name(x: T)`)**: 引数値と結びつけて検証するタグ
- **述語契約タグ (`tag Name(...) proves (<expr>)`)**: 発行時の中身まで式で保証するタグ
- **アフィンタグ (`consumes`)**: 1 回限り消費し、二重消費をコンパイル時に拒否するタグ

書き込みや権限付き `flow` 呼び出しが先行タグの読み取りキーと重なると証明タグは無効化され（`AssertFresh` でも実行時検出）、消費済みのアフィンタグは生成コード側で `ZeroTag_*()` / `delete(...)` により即座にスロットから消去されます。

コンパイル先の Go モジュールは 4 層（`internal/sealed/internal/mint`・`internal/sealed`・`internal/sealed/caps`・`main.go`）と `rt` ランタイムに隔離されます。Go の `internal` パッケージ規則により、`package main` は証人発行トークン `mint` を直接 import できません。

### 変更をステージングし独立バイナリで検証・適用する

`emit` はディスクを即座に書き換えず、`Plan` に積んで `main` 終了時に一括反映します。同一トランザクション内の再読み取りにはステージ済みの最新値（Read-Your-Own-Writes）を返し、元の内容と SHA-256 を保持したまま外部変更との競合を検出します。組み込みの RFC 8259 厳格パーサ（[`runtime/rt/jsonraw.go`](../runtime/rt/jsonraw.go)）は重複キー（`\uXXXX` 経由含む）・無効 UTF-8・末尾ゴミ・512 段超のネストを拒否します。そのうえで、宣言外キーやコメント・改行（CRLF / LF）をそのまま保ったまま JSON / `.env` / `.toml` / `.yaml` を更新できます。

生成物と変更計画は、`probatio-ire/internal/*` を一切 import しない 2 つの独立バイナリで検査・適用できます。

- **`probatio-apply`**: Go 標準ライブラリと `probatio-ire/runtime/rt` のみを import します。Plan JSON（正規化済み相対スラッシュパス・SHA-256・スキーマ制約・`policy.json`・`os.Root` によるシンボリックリンク非経由のパス固定）を単独で再検証します。検証通過後、1 ファイルずつ原子的（作成 → `Sync` → `Close` → `Rename` → 親ディレクトリ `Sync`）に適用します。適用前の逆計画を出力する `--rollback-out` と、許可済み最小環境変数だけで対象バイナリを再実行照合する `--replay-bin` も備えます。
- **`probatio-verify`**: Go 標準ライブラリ（`go/parser`, `go/ast`, `go/types`）と `probatio-ire/runtime/rt`・`probatio-ire/runtime`・`probatio-ire/puritycore` を用いて、`emit-go --out-dir` の生成モジュールを独立監査します。`0 = PASS`、`1 = FAIL`、`2 = INCONCLUSIVE`、`3 = USAGE` を返し、`--purity-lock <file>` 指定時は `$GOROOT/src` から毎回独立再解析して改ざんを拒否します。

### 数値安全を証明し、モデル検査・SMT・ツール連携へ広げる

任意精度 `math/big.Int` の閉区間解析に加えて 2 変数間の差分制約（$x - y \le c$）を追跡し、`0 <= a && a <= b` のような条件で `b - a` の安全性を証明します。未証明の算術は `rt.SafeAdd` / `SafeSub` / `SafeMul` / `SafeNeg` / `SafeDiv` / `SafeMod` で保護されます。`prove --solver z3 --proof-lock-out proof.lock.json` で意味ハッシュ付きの証明ロックを保存すると、`emit-go` / `build` に `--proof-lock` を渡して検証済みチェックを安全に省略できます（式や前提が少しでも変われば不一致エラーとなります）。

- **モデル検査・合成・SMT 出力**: BFS モデル検査（`prove` の `--forbid` / `--goal` / `terminal` 宣言）、最短 `flow` 手順の自動合成（`synthesize`）、SMT-LIB2 (`QF_BV`) 出力（`emit-smt`）を備えます。
- **契約管理・ツール連携**: 契約マニフェスト出力（`manifest` の `dag` / `dag-json` / `tools-schema`）、破壊的変更検出（`diff`）、トレース照合（`trace-check`）、保有タグに応じたツール絞り込み（`agent-tools`）、ギャップ監査（`audit-gaps`）、Ed25519 電子署名チケット（`witness`）を提供します。
- **Go 標準ライブラリ連携・純粋性スキャン**: `extern`（戻り値なし・単一戻り値に加え `(T, error)` / `(T, bool)` / `error` の多値リフト）、境界防御コピー `rt.Copy*`、`opaque type`、埋め込み `std/*` モジュール、推移依存を含む純粋性スキャナ `scan-purity` を備えます。

## 設計上の境界（できること・やらないこと）

### 実行とトランザクションの境界

- **OS サンドボックスではありません**: 型・契約境界および生成 Go モジュール構造の検査が対象であり、カーネルレベルのプロセス隔離は行いません。外部システム隔離が必要な場合はコンテナや OS サンドボックス（`seccomp` 等）と併用します。
- **複数ファイル間の分散 2 相コミット（2PC）ではありません**: 全スキーマをメモリ検証し、読み取り専用入力を含む SHA-256 照合を通過したあと、ファイルごとに一時ファイル作成 → `Sync` → `Close` → 原子的 `Rename` を行います。複数ファイル更新の途中で電源断が起きた場合のロールバックには、`probatio-apply --rollback-out` で出力した逆計画ファイルを利用します。
- **シンボリックリンク別名は実行時に拒否します**: 同一実体ファイルを指す複数 `schema` 宣言は実行開始時および `probatio-apply` 実行時に拒否されます。ファイル共有が必要な場合は対象ファイルを 1 つの `schema` にまとめます。

### 監査とロックファイルの信頼境界

- **`trace-lock.json` は生成バイナリによる自己申告ログです**: 実行された `flow` とアクセス権限を照合する用途であり、OS 監査（`auditd` 等）の代替ではありません。改ざん検知や実プロセス監査が必要な場合は OS 側の監査機構と組み合わせます。
- **ロックファイルには環境固定と未署名の境界があります**: `proof.lock.json` は無署名（意味ハッシュによる陳腐化検出用）のため、信頼できる CI やリポジトリ管理下で `--solver z3 --proof-lock-out` により生成・保護します。`purity.lock.json` は生成時の Go バージョン・OS/ARCH・`$GOROOT/src` ハッシュに紐づくため、別環境へ移った場合は `probatio-ire scan-purity --out purity.lock.json` で再生成します。
- **Plan の `witnesses` 根拠メモは手動・テスト向け配線のみ有効です**: `probatio-apply` 側での検証処理は実装済みですが、コンパイラ自動生成の Plan JSON への `RecordWitness` 出力は現時点で未配線のため、自動生成 Plan には含まれません。

### 依存と実装の境界

- **Go 本体のゼロ依存と周辺ツールの依存境界**: `go.mod` のモジュール依存はゼロですが、`build` / `run` / `plan` / `scan-purity` / `probatio-verify` は実行環境に Go 1.27 以上を要求します。Python 側の独立オラクル検証は [`tools/oracle/`](../tools/oracle/README.md) に分離しています。
- **タグキー正規化における `reflect` の使用**: 生成コード本体のリフレクションは禁止されていますが、`rt.CanonicalTagKey` の汎用フォールバック部および `Option` / `Result` / `List` / `Map` の `TagKey()` では、型タグ文字列生成のために `fmt.Sprintf("%T", ...)`（内部で `reflect` を利用）を使用しています。

## 手元でのテスト・追試

Go 1.27 環境では [`runtime/rt/jsonraw_diff_go127_test.go`](../runtime/rt/jsonraw_diff_go127_test.go)（`//go:build go1.27`、標準 `encoding/json/jsontext` との差分テスト）も含めて全テストを実行できます。

bash:

```bash
go test ./...
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

PowerShell:

```powershell
go test ./...
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

Python 側（`z3-solver` + `hypothesis` + `pytest`）の独立オラクル検証手順は [`tools/oracle/README.md`](../tools/oracle/README.md) に、ネイティブ `z3` なしの検証用ラッパーは [`tools/pyz3shim/README.md`](../tools/pyz3shim/README.md) に記載しています。

---

## 詳細リファレンス（全 CLI・構文・ワークフロー）

<details>
<summary>全 CLI コマンド仕様（フラグ・デフォルト値・値域・終了コード）</summary>

### `probatio-ire`

引数なしおよび未知のサブコマンドは終了コード `2`、`-h` / `--help` / `help` は終了コード `0` を返します。

| サブコマンド | 書式とフラグ | デフォルト・値域・制約 | 終了コード |
| :--- | :--- | :--- | :--- |
| `check` | `check [--json] [--require-proof] [--solver <bin>] <path>` | `UNVERIFIED` は通常警告のみで通過、`--require-proof` 指定時は失敗。`--solver=<bin>` 可。 | `0`=OK / `1`=診断エラー・`COUNTEREXAMPLE`・(`--require-proof` 時 `UNVERIFIED`) / `2`=usage |
| `emit-go` | `emit-go [-o <file> \| --out <file> \| --out-dir <dir>] [--proof-lock <file>] [--json] <path>` | 出力先未指定時は標準出力へ `main.go`。`-o`/`--out` と `--out-dir` は排他。`-o=`, `--out-dir=`, `--proof-lock=` 可。 | `0`=成功 / `1`=診断・書込エラー / `2`=usage |
| `build` | `build [-o <bin> \| --out <bin>] [--proof-lock <file>] [--json] <path>` | 既定出力名は入力ベース名（`.` 等は `probatio-ire-app`、Windows は `.exe` 自動付与）。`-o=`, `--proof-lock=` 可。 | `0`=成功 / `1`=ビルド・診断エラー / `2`=usage |
| `run` | `run [--dry-run] [--plan-out <file>] [--trace-lock <file>] [--json] <path> [-- args...]` | `--plan-out` 指定時は暗黙に `--dry-run`。`--plan-out=`, `--trace-lock=` 可。 | `1`=コンパイルエラー / `2`=usage / 実行時はアプリ終了コード |
| `plan` | `plan [-o\|--out\|--plan-out <file>] [--trace-lock <file>] [--json] <path> [-- args...]` | `run --dry-run` の短縮形。`-o` / `--out` は `--plan-out` の別名。未指定時は標準出力へ Plan JSON。 | `1`=コンパイルエラー / `2`=usage / 実行時はアプリ終了コード |
| `validate` | `validate [--data <file>] [--json] <path>` | JSON（既定）・`.env`・`.toml`・`.yaml`/`.yml` に対応。スキーマ 0 件でエラー、`--data` はスキーマ 1 件時のみ有効。`--data=` 可。 | `0`=ok / `1`=検証エラー / `2`=usage |
| `manifest` | `manifest [--format\|-f json\|text\|mermaid\|policy\|dag\|dag-json\|tools-schema] [--json] <path>` | 既定 `format=text`。`--json` 指定時は `format=json` へ上書き。`--format=` 可。 | `0`=成功 / `1`=生成エラー / `2`=usage・未知形式 |
| `diff` | `diff [--fail-on-expand] [--json] <old-manifest.json> <path>` | 差分を `HIGH` / `MEDIUM` / `LOW` 順に表示。`--fail-on-expand` 時は `HIGH` 差分で終了コード `1`。 | `0`=差分なし（または許容） / `1`=読込エラー・`HIGH` 拡張検出 / `2`=usage |
| `trace-check` | `trace-check [--quiet-unused] [--json] <trace-lock.json> <path>` | 順序付きイベント配列を厳格パースし `flow` 権限と照合。 | `0`=一致 / `1`=不一致・読込エラー / `2`=usage |
| `prove` | `prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--goal <flow\|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>` | 既定 `--max-steps 64`, `--max-states 10000`（どちらも `> 0`）。`--forbid` 空文字不可。`--proof-lock-out` は `--solver` 必須。全値付きフラグ `=` 可。 | `0`=PASS / `1`=FAIL / `2`=UNVERIFIED または usage |
| `synthesize` | `synthesize --goal\|-g <flow\|tag> [--from <t1,t2>]... [--format\|-f text\|json\|ire\|mermaid] [--json] [--max-steps <N>] [--max-states <N>] <path>` | `--goal` 必須。既定 `format=text`, `--max-steps 64`, `--max-states 10000`（`> 0`）。`--json` は `format=json` と同義。値付きフラグ `=` 可。 | `0`=到達 / `1`=到達不能・エラー / `2`=探索上限打ち切り・usage |
| `emit-smt` | `emit-smt [-o\|--out <file> \| --out-dir <dir>] [--fn <name>] [--json] <path>` | `-o`/`--out` と `--out-dir` は排他。`=` 記法は未対応。 | `0`=成功 / `1`=エラー / `2`=usage |
| `scan-purity` | `scan-purity [-o\|--out <file>] [--pkg <import>]... [--src-dir <dir>] [--goroot <dir>] [--waivers <file>] [--go-version <ver>] [--goos <os>] [--goarch <arch>] [--impact] [--json] [pkg...]` | 未指定時は `std/*` 相当の 8 パッケージを対象。`-o`/`--out` 指定時はファイル書出後に即終了するため `--impact` は出ない。`--out=`, `--pkg=` のみ `=` 可。 | `0`=成功 / `1`=スキャン・書出エラー / `2`=usage |
| `agent-tools` | `agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] [-h\|--help] <path>` | 保有タグ・束縛値に応じて公開ツールを絞り込み、未解放ツールには最短手順を案内。値付きフラグ `=` 可。 | `0`=成功・`ALLOWED` / `1`=エラー・`BLOCKED` / `2`=usage・未知 flow |
| `audit-gaps` | `audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] [-h\|--help] <path>` | `--timeout` は Go duration（`> 0`）、`--max-boundary` 既定 `4`（`> 0`）。値付きフラグ `=` 可。 | `0`=正常 / `1`=エラー・`--fail-on-high` 該当 / `2`=usage |
| `witness keygen` | `witness keygen --priv-out <file> --pub-out <file> [--json]` | Ed25519 鍵ペア生成。`--priv-out` と `--pub-out` の両方必須（`=` 可）。 | `0`=成功 / `1`=書込エラー / `2`=usage |
| `witness mint` | `witness mint --key <priv> --tag <Name> --issuer <who> --out <file> [--bound <val>] [--ttl <dur>] [--consumes] [--dir <base>] [--file <rel>]... [--read-file <Schema=rel>]... [--read <Schema.key=json>]... [--proves <expr>] [--json]` | `--key`, `--tag`, `--out` 必須（`--issuer` も必須で未指定時は発行エラーで終了コード `1`）。`--ttl` は `> 0` の Go duration。`--dir` 省略かつファイル指定時は `.` 補完（`=` 可）。 | `0`=成功 / `1`=発行エラー / `2`=usage |
| `witness verify` | `witness verify --pub <pub> [--dir <base>] [--ledger <file>] [--consume] [--expect-tag <Name>] [--expect-bound <Key>] [--json] <ticket.witness.json>` | `--pub` 必須。`--consume` 指定時は台帳ファイルで 1 回限り消費を検証（`=` 可）。 | `0`=VALID / `1`=INVALID・読込エラー / `2`=usage |

### ビルド済みアプリのランタイムフラグ

`probatio-ire build` で生成した実行ファイルは単独実行時に以下を受け取ります（値付きフラグは `=` 記法にも対応）。

| フラグ | 挙動 |
| :--- | :--- |
| `--dry-run` | ファイルを書き換えず計画のみ検証・実行 |
| `--plan-out <file>` | Plan JSON をファイルへ出力（指定時は暗黙に `--dry-run`） |
| `--trace-lock <file>` | `flow` 実行トレース JSON を出力 |
| `-- <args...>` | 以降の引数を `envArg(i)` としてアプリ本体へ渡す |

### `probatio-apply` / `probatio-verify`

| バイナリ | 書式とフラグ | 制約・デフォルト | 終了コード |
| :--- | :--- | :--- | :--- |
| `probatio-apply` | `probatio-apply [--dir <base-dir>] [--policy <policy.json>] [--rollback-out <file>] [--replay-bin <bin>] [--replay-sha256 <hex>] [--witness-mermaid-out <file>] [--check-only] [--json] [-h\|--help\|help] <plan.json>` | `--dir` 既定 `.`。`--check-only` と `--rollback-out` は併用不可。`--replay-sha256` は 64 桁小文字 hex かつ `--replay-bin` 必須。全値付きフラグ `=` 可。 | `0`=成功・help / `1`=検証・適用失敗 / `2`=usage |
| `probatio-verify` | `probatio-verify [--json] [--purity-lock <file>] [--waivers <file>] [-h\|--help] <module-dir> <manifest.json>` | `--waivers` 指定時は `--purity-lock` 必須（未指定は `FAIL`）。`--purity-lock=`, `--waivers=` 可。 | `0`=PASS / `1`=FAIL（`INCONCLUSIVE` より優先） / `2`=INCONCLUSIVE / `3`=USAGE |

</details>

<details>
<summary>構文チートシート</summary>

同じディレクトリ直下の `.ire` ファイルは自動的にまとめてコンパイルされます（サブディレクトリは自動走査しません）。

#### 型定義（ユニオン / 制約型 / `accept`・`reject`）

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

- **文字列 (`string`)**: `nonempty`, `len(min..max)`（UTF-8 ルーン数、整数境界のみ）, `pattern("regex")`, `contains("s")`, `prefix("s")`, `suffix("s")`
- **数値 (`int` = 64 ビット符号付き整数, `float64`)**: `min..max`（両端含む。`int` には整数境界のみ、`float64` は `NaN` を拒否）
- **リテラルユニオン**: 文字列リテラル同士、または整数リテラル同士の `|` 区切り（混在不可）
- **実行時パース**: `Theme.parse(raw)` は `Result<Theme, Error>` を返します。名前付き制約型から基底プリミティブへの拡大は自動、逆向きはコンパイル時検証済みリテラル／定数のみ自動ボックス化されます。

#### プリミティブ・コレクション・`Option` / `Result`

- **基本型**: `Unit`, `string`, `int`, `float64`, `bool`, `bytes`, `uint64`, `Error`, `JsonVal`, `JsonView`
- **省略可能型**: `T?`（`Some(x)` / `None`）。`if x != None`、ガード節 `if x == None { return ... }`、短絡条件で自動的に `T` に絞り込まれます。
- **失敗表現**: `Result<T, Error>`（`Ok(x)` / `Err(error(msg))`）。戻り値が `Result` の関数 / `flow` では後置 `?` で早期リターンできます。
- **コレクション**: `List<T>`（`.len()`, `.get(i)`, `.append(x)`）、`Map<string, V>`（`.len()`, `.get(k)`, `.has(k)`, `.set(k, v)`）。空リテラルには型注釈が必要です。
- **`struct`**: 不変レコード。`s with { field: newVal }` で一部差し替えコピーを作成します。
- **変数と定数**: `let x = ...`（不変）、`var x = ...`（可変）、トップレベル `const NAME = ...`。
- **文字列補間**: `"hello ${name}"`（`\$` でリテラル出力）。
- **制御構文**: `if` / `else if` / `else`（文専用）、`for item in list`、`while cond`、`break`、`continue`、`match`（式・文兼用、網羅性および到達不能アーム検査付き）。

#### `schema` と `flow`（静的キー & 動的キー）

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

#### 処理順タグ・値束縛タグ・アフィンタグ (`tag` / `requires` / `produces` / `consumes`)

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

- 裸のタグ、0〜N 個の型付き／型なしパラメータ付きタグ（例: `tag RolloutApproved(flag: FlagName, next: Percent)`）、述語契約付き `tag GateChecked proves (Flags.freeze == false)`、1 回限り消費する `consumes Tag` を使えます（`entry flow main()` に未証明の `requires` は書けません）。
- `let alias = next` は証明を引き継ぎますが、`var` の再代入、異なる値を持つ分岐合流、ループ内再代入・書き込みでは証明が解除されます。

#### Go 標準ライブラリ呼び出し (`extern`)

```ire
extern pure fn strings.TrimSpace(s: string) -> string as trimSpace
extern fn os.Getenv(key: string) -> Result<Username, Error> as getUser
```

- 非可変長の Go 標準ライブラリ関数をバインドでき、戻り値なし・単一戻り値に加え、`(T, error)` / `error` による `-> Result<T, Error> from error` および `(T, bool)` による `-> Option<T> from bool` の多値リフトに対応します。`int` 型は Go 境界で Go の `int` と相互変換されます。
- `bytes` / `uint64` / `List<T>` / `Map<string, V>`、`opaque type`（`*"math/big".Int` 等ディープクローン検証済みポインタまたは値型）、Go 幅指定（`int64` / `int as rune` 等）、埋め込みモジュール `import "std/strings"` 等に対応しています。
- `extern` の実シグネチャ整合性・`rt.Copy*` 防御コピー有無・`extern pure` 判定は `probatio-verify` で独立検査します。`--purity-lock <file>` を渡すと、Go バージョン・OS/ARCH・`$GOROOT/src/<pkg>` 各ファイルの SHA-256 を照合し、不一致時は `PURITY_LOCK_MISMATCH` で失敗します。

</details>

<details>
<summary>本番想定ワークフロー例（examples/release_gate）</summary>

`emit-go` → `probatio-verify` → `plan` → `trace-check` → `probatio-apply --check-only` → `diff` を一連で試す例です。

bash:

```bash
# 1. 隔離 Go モジュールを書き出して独立検証器で監査（0=PASS, 1=FAIL, 2=INCONCLUSIVE）
./probatio-ire emit-go examples/release_gate --out-dir /tmp/rg_mod
./probatio-ire manifest --format json examples/release_gate > /tmp/rg_manifest.json
./probatio-ire manifest --format policy examples/release_gate > /tmp/rg_policy.json
./probatio-verify --json /tmp/rg_mod /tmp/rg_manifest.json

# 2. Plan JSON と Trace JSON を生成（ファイルは書き換えない）
(cd examples/release_gate && ../../probatio-ire plan --plan-out /tmp/plan.json --trace-lock /tmp/trace.json . -- release 1.5.0 yuzuko REL-2048)

# 3. flow 単位のアクセスログ検証
./probatio-ire trace-check /tmp/trace.json examples/release_gate

# 4. 独立 applier でポリシー・SHA-256 検証付きチェック（実適用する場合は --check-only を外す）
./probatio-apply --dir examples/release_gate --policy /tmp/rg_policy.json --check-only --json /tmp/plan.json

# 5. 契約マニフェスト差分（HIGH 差分で終了コード 1）
./probatio-ire diff --fail-on-expand --json /tmp/rg_manifest.json examples/release_gate
```

PowerShell:

```powershell
# 1. 隔離 Go モジュールを書き出して独立検証器で監査（0=PASS, 1=FAIL, 2=INCONCLUSIVE）
.\probatio-ire.exe emit-go examples/release_gate --out-dir "$env:TEMP\rg_mod"
.\probatio-ire.exe manifest --format json examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_manifest.json"
.\probatio-ire.exe manifest --format policy examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_policy.json"
.\probatio-verify.exe --json "$env:TEMP\rg_mod" "$env:TEMP\rg_manifest.json"

# 2. Plan JSON と Trace JSON を生成（ファイルは書き換えない）
Push-Location examples/release_gate
..\..\probatio-ire.exe plan --plan-out "$env:TEMP\plan.json" --trace-lock "$env:TEMP\trace.json" . -- release 1.5.0 yuzuko REL-2048
Pop-Location

# 3. flow 単位のアクセスログ検証
.\probatio-ire.exe trace-check "$env:TEMP\trace.json" examples/release_gate

# 4. 独立 applier でポリシー・SHA-256 検証付きチェック（実適用する場合は --check-only を外す）
.\probatio-apply.exe --dir examples/release_gate --policy "$env:TEMP\rg_policy.json" --check-only --json "$env:TEMP\plan.json"

# 5. 契約マニフェスト差分（HIGH 差分で終了コード 1）
.\probatio-ire.exe diff --fail-on-expand --json "$env:TEMP\rg_manifest.json" examples/release_gate
```

</details>

## LICENSE

[MIT](../LICENSE.MIT)
