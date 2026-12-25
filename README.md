# Probatio Ire

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](./LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md) | [WASM Playground（ブラウザで試す）](https://dovahkiinyuzuko.github.io/probatio-ire/?lang=ja)

変数だけでなく、**関数とファイル I/O にも型定義があったら面白そう**という発想から作った、外部モジュール依存ゼロ（Go 標準ライブラリのみ）の Go / WebAssembly ドメインコア言語・ツールチェーンです。`.ire` ソースを受け取り、値域制約・純粋性・I/O 権限・処理順タグ・算術安全性をコンパイル時に静的検査します。検査を通過すると、組み込み Go ライブラリ、ブラウザや Node.js で動く WebAssembly モジュール、独立実行ファイル、または変更計画 JSON を出力します。

値域チェックや手順の抜け漏れ、AI エージェントや自動化スクリプトによる権限逸脱を防ぎたいドメインロジックの中核に向きます。設定ファイルの安全な更新も、その I/O 権限型を使った応用例の 1 つです。変数・関数・ファイル I/O に厳格な型を持たせる設計は形式検証とも相性がよさそうだと思い、区間解析や状態空間のモデル検査、SMT ソルバ連携といった機能もサブ要素として組み込んでいます。

## 目次

- [設定ファイルゼロの純粋ドメインコア](#設定ファイルゼロの純粋ドメインコア)
- [同じ仕組みで解く「状態遷移」と「AI エージェント制御」](#同じ仕組みで解く状態遷移とai-エージェント制御)
- [使い方](#使い方)
- [エージェントスキル](#エージェントスキル)
- [名前の由来](#名前の由来)
- [同梱サンプルと出力見本](#同梱サンプルと出力見本)
- [詳細ドキュメント](#詳細ドキュメント)
- [LICENSE](#license)

## 設定ファイルゼロの純粋ドメインコア

外部ファイル（`schema`）を一切持たず、値域付きの型（`type`）と純粋関数（`fn`）だけでドメインの計算ルールを書けます。以下は [`examples/pure_ledger/main.ire`](./examples/pure_ledger/main.ire) の型定義と全 4 関数です。

```ire
type Balance = int where 0..10000000
  accept(0, 25000, 10000000)
  reject(-1, 10000001)

type Amount = int where 1..1000000
  accept(1, 15000, 1000000)
  reject(0, -10, 1000001)

type Parts = int where 1..100
  accept(1, 4, 100)
  reject(0, 101)

fn calcRemaining(bal: Balance, amt: Amount) -> int {
  return bal - amt
}

fn calcReceived(bal: Balance, amt: Amount) -> int {
  return bal + amt
}

fn calcPerShare(amt: Amount, parts: Parts) -> int {
  return amt / parts
}

fn checkConservation(beforeA: Balance, beforeB: Balance, afterA: Balance, afterB: Balance) -> bool {
  return (beforeA + beforeB) == (afterA + afterB)
}
```

- `Parts` が `1..100` に絞られているため `calcPerShare` でゼロ除算が起きないこと、`Balance`・`Amount`・`Parts` の各値域により全 4 関数・5 箇所の整数演算で 64 ビット整数のオーバーフローが起きないことを、コンパイル時に証明できます。
- 範囲外の値（たとえば `parts = 0` や `amount = 1000001`）を外部の Go コードや JavaScript から渡した場合は、計算本体に入る前の生成ラッパ境界で拒否されます。

以下のコマンドはリポジトリ直下でビルドした `./probatio-ire`（[インストール](#インストール) で `PATH` へ導入済みの場合は `probatio-ire`）を使った実行と SMT ソルバ（Z3）による証明例です。Z3 を導入していない環境では `--solver z3` を省くと、区間解析とモデル検査のみ実行されます。

bash:

```bash
./probatio-ire run examples/pure_ledger
./probatio-ire prove --solver z3 examples/pure_ledger
```

PowerShell:

```powershell
.\probatio-ire.exe run examples/pure_ledger
.\probatio-ire.exe prove --solver z3 examples/pure_ledger
```

`run` と `prove --solver z3` の実出力（JSON 全文見本: [`sample/pure_ledger_prove.json`](./sample/pure_ledger_prove.json)）:

```text
remaining=35000 received=40000 perShare=3750 (4 parts)

probatio-ire prove: PASS (examples/pure_ledger)
  model-check: states=1 max_depth=0 bounded=false reachable_tags=0 unreachable_tags=0 reachable_flows=0 unreachable_flows=0 deadlocks=0
  interval int64: proved=5 runtime_checked=0 failed=0
  smt (z3): proved=4 counterexample=0 unverified=0
  checked: declared tag order, affine consumption, and reachability (model-check); int64 interval arithmetic; SMT pure-function VCs (z3)
  not-checked: whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok)
```

同じ `.ire` ソースから、外部モジュール依存ゼロの組み込み Go ライブラリや WebAssembly モジュールを生成できます（`build --target wasm` は `--no-wasm-exec` を付けない限り出力先フォルダへ `wasm_exec.js` もコピーします）。

bash:

```bash
./probatio-ire emit-go --target lib --package pureledger --module example.com/pureledger --out-dir /tmp/pure_lib examples/pure_ledger
./probatio-ire build --target wasm --js-namespace ProbatioLedger -o /tmp/pure_ledger.wasm examples/pure_ledger
```

PowerShell:

```powershell
.\probatio-ire.exe emit-go --target lib --package pureledger --module example.com/pureledger --out-dir "$env:TEMP\pure_lib" examples/pure_ledger
.\probatio-ire.exe build --target wasm --js-namespace ProbatioLedger -o "$env:TEMP\pure_ledger.wasm" examples/pure_ledger
```

環境構築なしで試したい場合は、[WASM Playground](https://dovahkiinyuzuko.github.io/probatio-ire/?lang=ja) で `calcPerShare(15000, 0)` の入口拒否と、次の 2 つの実例をブラウザ上でそのまま動かせます。

## 同じ仕組みで解く「状態遷移」と「AI エージェント制御」

Probatio Ire のタグ機構（`requires`・`produces`・`consumes`・`scoped under`・`terminal`）は、一見まったく別の分野に見える「ゲームの進行ルール」と「AI エージェントへの段階的な権限付与」を、同一の型検査とモデル検査で扱えます。

### 1. デッドロックのない脱出ゲーム（[`examples/dungeon_escape/`](./examples/dungeon_escape)）

松明（`TorchLit`）に火をつけて隠し通路（`SecretFound scoped under TorchLit`）を見つけ、真鍮の鍵（`BrassKey`）を 1 回限り消費して扉を開け、宝を取って脱出するモデルです。松明が消えると従属タグ `SecretFound` も自動で連動失効するため、暗闇で鍵を拾う経路は成立しません。`terminal Escaped` を宣言して `prove` と `synthesize` を実行すると、プロトコル上のデッドロックが 0 件であることの証明と最短クリア手順の自動合成を得られます（実出力見本: [`sample/dungeon_escape_synthesize.mmd`](./sample/dungeon_escape_synthesize.mmd)）。

```mermaid
flowchart LR
  S0["{}"]
  S1["{TorchLit}"]
  S0 -->|"lightTorch()"| S1
  S2["{SecretFound, TorchLit}"]
  S1 -->|"inspectSecretWall()"| S2
  S3["{BrassKey, SecretFound, TorchLit}"]
  S2 -->|"pickupBrassKey()"| S3
  S4["{DoorUnlocked, TorchLit}"]
  S3 -->|"unlockVaultDoor()"| S4
  S5["{TorchLit, TreasureTaken}"]
  S4 -->|"takeTreasure()"| S5
  S6["{Escaped}"]
  S5 -->|"escapeDungeon()"| S6
```

上の図は次の `synthesize` コマンドの実出力です。

bash:

```bash
./probatio-ire prove examples/dungeon_escape
./probatio-ire synthesize --goal Escaped --format mermaid examples/dungeon_escape
```

PowerShell:

```powershell
.\probatio-ire.exe prove examples/dungeon_escape
.\probatio-ire.exe synthesize --goal Escaped --format mermaid examples/dungeon_escape
```

### 2. AI エージェントへの段階的ツール公開（[`examples/agent_gate/`](./examples/agent_gate)）

ダンジョンの鍵とまったく同じ仕組みを記事公開パイプラインへ適用した例です。`agent-tools` サブコマンドに現在の保有タグを渡すと、前提を満たしたツールだけを AI エージェント向けの JSON Schema として公開し、未達成のツールは不足タグと最短達成手順付きで遮断します。

| 保有タグ（`--held`） | AI へ公開されるツール | 遮断されるツール | 実出力見本 |
| :--- | :--- | :--- | :--- |
| なし（初期状態） | `inspectDraft` のみ | `checkEditorialPolicy`, `acceptHumanApproval`, `publishArticle` | [`sample/agent_gate_tools_before.json`](./sample/agent_gate_tools_before.json) |
| `DraftInspected,PolicyPassed,HumanApproved` | 全 4 ツール（`publishArticle` 解禁） | なし | [`sample/agent_gate_tools_after.json`](./sample/agent_gate_tools_after.json) |
| `Published`（公開実行後） | `inspectDraft` のみ（前提 3 タグ消費済み） | `checkEditorialPolicy`, `acceptHumanApproval`, `publishArticle` | — |

保有タグによる公開・遮断の差分は次のコマンドで確認できます。

bash:

```bash
./probatio-ire agent-tools --json examples/agent_gate
./probatio-ire agent-tools --held DraftInspected,PolicyPassed,HumanApproved --json examples/agent_gate
```

PowerShell:

```powershell
.\probatio-ire.exe agent-tools --json examples/agent_gate
.\probatio-ire.exe agent-tools --held DraftInspected,PolicyPassed,HumanApproved --json examples/agent_gate
```

## 使い方

### インストール

GitHub Releases の最新アーカイブ（`probatio-ire`・`probatio-apply`・`probatio-verify`）を `checksums.txt` で SHA-256 検証し、`$HOME/.probatio/probatio-ire/bin/` へ配置して `PATH` へ重複なしで追加します。親ディレクトリには `LICENSE.MIT`・`README*`・`references/`・`examples/`・`sample/`・`stdlib/` が同梱されます。

bash:

```bash
curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh | sh
```

PowerShell:

```powershell
irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1 | iex
```

<details>
<summary>インストールオプション・アンインストール・ソースからのビルド手順</summary>

| 目的 | macOS / Linux (`sh`) | Windows (`pwsh` / PowerShell) |
| :--- | :--- | :--- |
| バージョン指定 | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --version v0.1.0` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -Version v0.1.0` |
| `PATH` を変更しない | `--no-modify-path`（または `PROBATIO_IRE_NO_MODIFY_PATH=1`） | `-NoModifyPath`（または `$env:PROBATIO_IRE_NO_MODIFY_PATH='1'`） |
| インストール先変更 | `PROBATIO_IRE_HOME=/path/to/dir` | `$env:PROBATIO_IRE_HOME='C:\path\to\dir'` |
| アンインストール | `--uninstall` | `-Uninstall` |

- `PROBATIO_IRE_VERSION` で環境変数からバージョンを指定することもできます。
- GitHub Releases アセット（`https://github.com/DovahkiinYuzuko/probatio-ire/releases/latest/download/install.sh` および `install.ps1`）からも取得できます。
- ソースからビルドする場合は Go 1.27 以上を用意し、リポジトリ直下で以下を実行します（補助バイナリ `probatio-apply`・`probatio-verify` とテスト手順は [`docs/DEVELOPMENT.md`](./docs/DEVELOPMENT.md) を参照）。

bash:

```bash
go build -o probatio-ire ./cmd/probatio-ire
```

PowerShell:

```powershell
go build -o probatio-ire.exe ./cmd/probatio-ire
```

</details>

### 生成された Go コードを確認する

以下の各コマンドはリポジトリを clone したディレクトリ直下での実行例です（インストーラで `PATH` へ導入済みの場合は `./probatio-ire` を `probatio-ire` に置き換えられます）。設定ファイルなしの [`examples/formal_stdlib/main.ire`](./examples/formal_stdlib/main.ire) を `run` で実行し、`emit-go` で生成される Go ソースを確認できます（出力先を省略すると標準出力へ全文を出すため、ファイル保存時は `-o` または `--out-dir` を付けます）。

bash:

```bash
./probatio-ire run examples/formal_stdlib
./probatio-ire emit-go -o /tmp/formal_stdlib.go examples/formal_stdlib
```

PowerShell:

```powershell
.\probatio-ire.exe run examples/formal_stdlib
.\probatio-ire.exe emit-go -o "$env:TEMP\formal_stdlib.go" examples/formal_stdlib
```

`run` の出力:

```text
deploying on port 8080
total=100 bigSq=81000000000000000000000000000000000000 fmt=100
```

`emit-go` は各制約型を非公開フィールド構造体（`sealed.Probatio_Percent` 等）に、1 回限り消費（アフィン消費）タグを消費直後にゼロ化される型へ展開した外部モジュール依存ゼロの Go ソースを出力します（全文見本: [`sample/formal_stdlib.go`](./sample/formal_stdlib.go)）。

### 応用：ファイル I/O スキーマの検査と安全な変更計画（`plan` / `probatio-apply`）

`schema` 宣言を加えると、未管理キーやコメントを保持するレンズ経由で JSON / TOML / YAML / `.env` ファイルの特定キーだけを読み書き許可し、変更計画 JSON を生成できます。3 ファイル構成の [`examples/theme_app/`](./examples/theme_app) と、12 種の契約違反を集めた [`examples/bad_cases/`](./examples/bad_cases) で挙動を確認できます。

bash:

```bash
./probatio-ire check examples/theme_app
(cd examples/theme_app && ../../probatio-ire plan . -- dark)
./probatio-ire check --json examples/bad_cases
```

PowerShell:

```powershell
.\probatio-ire.exe check examples/theme_app
Push-Location examples/theme_app
..\..\probatio-ire.exe plan . -- dark
Pop-Location
.\probatio-ire.exe check --json examples/bad_cases
```

- `check examples/theme_app` は `ok` を返して終了コード `0` で終了します。
- `plan` は対象ファイルを書き換えず、変更差分・検証用スキーマ・証人記録（各タグや操作の裏付けとなる読み取り値とファイルハッシュの記録）を含む JSON を出力します（実出力見本: [`sample/theme_app_plan.json`](./sample/theme_app_plan.json)）。実ファイルへの反映は独立バイナリ `probatio-apply` がポリシーとハッシュを検証したうえで行います。
- `check --json examples/bad_cases` は 12 件の構造化診断 JSON を返して終了コード `1` で終了します（全文見本: [`sample/bad_cases_diag.json`](./sample/bad_cases_diag.json)）。

```json
{
  "ok": false,
  "count": 12,
  "diagnostics": [
    { "code": "E_ACCEPT_FAIL", "category": "code_fix", "symbol": "Mode", ... }
  ]
}
```

### 検証範囲と前提の境界

- **`prove` が検証する範囲**: 宣言されたタグ順序・1 回限り消費（アフィン消費）・到達性のモデル検査、64 ビット整数区間解析、および組み込み経路検査による `tag ... proves` 述語検査を実行します。`--solver z3` を指定すると、純粋関数の算術検証条件と組み込み検査で閉じない述語を Z3 で追加検証します。
- **有界検査と実行時検証の分離**: モデル検査の既定上限は `--max-steps 64`・`--max-states 10000` で、上限超過時は `UNVERIFIED`（終了コード `2`）で終了します。また、静的検査を副作用なしで決定的に保つため、外部ファイルの実データ妥当性や各 `flow` が実行時に `Ok` を返すかどうかは `prove` の対象外とし、`validate`・実行時チェック・`probatio-apply` 側で検証します。
- **実行時依存の切り分け**: `check`・`prove`（`--solver` なし）・`emit-go`・`plan`（既定バックエンド）・`agent-tools`・`synthesize` は単体バイナリのみで動作します。`build`・実ファイル書き込みを伴う `run`・`scan-purity`・`probatio-verify` は `PATH` 上の Go 1.27 以上を使用し、`prove --solver z3` のみ外部の `z3` バイナリが必要です。生成される Go ライブラリと WebAssembly モジュール自体は外部依存ゼロで動作します。
- **不向きな領域**: 任意のネットワーク通信やデータベース I/O を自由に行う処理、または動的スキーマを多用するスクリプトでは、通常の Go で直接書く方が簡潔です。Probatio Ire は、境界条件・権限・手順順を厳格に縛りたい中核ロジックを切り出して組み込む用途に適しています。

## エージェントスキル

**Agent Skills 対応環境**では、以下のコマンドで `probatio-ire` ツールチェーンを AI エージェントから扱うためのスキル（[`skills/probatio-ire/`](./skills/probatio-ire)）をインストールできます。事前に `probatio-ire`・`probatio-verify`・`probatio-apply` の 3 バイナリが `PATH` に導入されていることが前提です。

```bash
npx skills add DovahkiinYuzuko/probatio-ire
```

このスキルを導入すると、AI エージェントが安全契約に沿って次の 3 工程を実行できるようになります。

- `.ire` の作成・静的検査・証明（`check` / `diagnose` / `prove`）
- 生成コードの独立検証（`emit-go` + `probatio-verify`）
- 変更計画の作成・適用（`plan` + `probatio-apply`）

実ファイルを書き換える `probatio-apply` の実行前や、I/O 権限・型境界の緩和を伴う `contract_change` の発生時は、エージェントが処理を止めて人間の確認を求めます。

## 名前の由来

- **Probatio（プロバティオ）**: ラテン語で「検証・証明・吟味」を意味する名詞です。`Proba`（「試せ・証明せよ・承認せよ」の命令形）と `Stipulatio`（古代ローマ法の厳格な要式契約）を掛け合わせる過程で生まれました。
- **Ire（イレ）**: ラテン語で「行くこと」を意味する動詞 `eo` の不定法で、コンパイル先の **Go** になぞらえたサブネームです。将来ほかの言語へ展開する際も、`Probatio Rubigo`（Rust＝錆）や `Probatio Anguis`（Python＝蛇）のように並べるシリーズ命名を想定しています。

## 同梱サンプルと出力見本

| サンプル | ファイル数 | 内容 | 出力見本（[`sample/`](./sample)） |
| :--- | ---: | :--- | :--- |
| [`examples/pure_ledger/`](./examples/pure_ledger) | 1 | 外部ファイル I/O ゼロの純粋計算コア（区間解析・Z3 完全証明・Go ライブラリ / WASM 出力） | [`pure_ledger_prove.json`](./sample/pure_ledger_prove.json) |
| [`examples/dungeon_escape/`](./examples/dungeon_escape) | 4 | `scoped under` 連動失効・`consumes`・`terminal`・`synthesize` 自動合成・TOML / YAML / JSON レンズ | [`dungeon_escape_synthesize.mmd`](./sample/dungeon_escape_synthesize.mmd) / [`dungeon_escape_witness.mmd`](./sample/dungeon_escape_witness.mmd) |
| [`examples/agent_gate/`](./examples/agent_gate) | 3 | `agent-tools` による保有タグ連動ツール絞り込み・`proves`・1 回限り承認消費・`.env` + JSON レンズ | [`agent_gate_tools_before.json`](./sample/agent_gate_tools_before.json) / [`agent_gate_tools_after.json`](./sample/agent_gate_tools_after.json) |
| [`examples/formal_stdlib/`](./examples/formal_stdlib) | 1 | `consumes`・区間解析安全 `int64`・`from error`・`BigInt`・`std/*` 確認用 | [`formal_stdlib.go`](./sample/formal_stdlib.go) |
| [`examples/theme_app/`](./examples/theme_app) | 3 | ファイル I/O スキーマの最小チュートリアルアプリ | [`theme_app_plan.json`](./sample/theme_app_plan.json) |
| [`examples/release_gate/`](./examples/release_gate) | 7 | 2 ファイルをまたぐリリース＆フィーチャーフラグ管理 CLI（手順: [`examples/release_gate/README.md`](./examples/release_gate/README.md)） | — |
| [`examples/dogfood_baseline/`](./examples/dogfood_baseline) | 5 | テスト結果とマニフェスト差分で更新をゲートする CLI | — |
| [`examples/bad_cases/`](./examples/bad_cases) | 1 | 12 種の契約違反と JSON 診断出力の確認用 | [`bad_cases_diag.json`](./sample/bad_cases_diag.json) |

ブラウザ用 Playground のソースとローカルビルドスクリプトは [`playground/`](./playground) に置いています。

## 詳細ドキュメント

目的に応じて以下のドキュメントに分けています。

| ドキュメント | 内容 | 対象読者 |
| :--- | :--- | :--- |
| [`references/ja/LANGUAGE.md`](./references/ja/LANGUAGE.md) | `.ire` の型・制約・`schema`・`flow`・証明タグ・`extern` の仕様 | `.ire` を書く人 |
| [`references/ja/CLI.md`](./references/ja/CLI.md) | 実行時依存の切り分け、`probatio-ire` 全 17 サブコマンド、`probatio-apply`・`probatio-verify` のフラグと終了コード | ツール・CI で実行する人 |
| [`references/ja/ARCHITECTURE.md`](./references/ja/ARCHITECTURE.md) | 全体パイプライン、`CoreProgram`、4 層隔離モジュール、`puritycore`、レンズ・トランザクション、信頼境界とディレクトリ構成 | 設計・監査・保守する人 |
| [`docs/DEVELOPMENT.md`](./docs/DEVELOPMENT.md) | リポジトリを clone して全バイナリのビルド・テスト・ワークフロー追試・CI / リリース構成を確認する手順 | 開発・検証に参加する人 |

## LICENSE

[MIT](./LICENSE.MIT)
