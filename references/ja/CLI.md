# Probatio Ire CLI リファレンス

← [README](../../README.md) | [English](../en/CLI.md)

配布バイナリ（`probatio-ire`・`probatio-apply`・`probatio-verify`）およびビルド済みアプリの実行時依存、全サブコマンド、フラグ制約、デフォルト値、終了コードをまとめています。

## 目次

- [実行時依存の切り分け](#実行時依存の切り分け)
- [`probatio-ire` サブコマンド一覧](#probatio-ire-サブコマンド一覧)
- [ビルド済みアプリのランタイムフラグ](#ビルド済みアプリのランタイムフラグ)
- [`probatio-apply`](#probatio-apply)
- [`probatio-verify`](#probatio-verify)
- [入出力・終了コードの具体例](#入出力終了コードの具体例)
- [関連ドキュメント](#関連ドキュメント)

## 実行時依存の切り分け

ルート `go.mod` の外部モジュール依存は Go 標準ライブラリのみですが、サブコマンドによって実行時に外部の `go` コマンドやソルバを呼び出すかどうかが異なります。

| 区分 | 対象コマンド | 実行時の外部依存 |
| :--- | :--- | :--- |
| **配布バイナリ単体で動作** | `probatio-ire`: `check`（`--solver` 未指定時）, `emit-go`, `plan` / `run --dry-run`（既定 `--backend=auto` かつ対応済み標準 `extern` のみ使用時）, `validate`, `manifest`, `diff`, `trace-check`, `prove`（組み込み検査のみ）, `synthesize`, `emit-smt`, `agent-tools`, `audit-gaps`（`--solver` 未指定時）, `diagnose`（`--solver` 未指定時）, `witness`<br>`probatio-apply`（`--replay-bin` 未指定時） | なし |
| **Go 1.27 以上が必要** | `probatio-ire`: `build`, `run`（本番書込み実行時、または `--backend=go` / 未対応 `extern` フォールバック時）, `plan`（`--backend=go` または未対応 `extern` フォールバック時）, `scan-purity`<br>`probatio-verify` | 内部で `go build` / `go list` / `go env`（`scan-purity` と `--purity-lock` 時は `$GOROOT/src`）を参照 |
| **任意で外部 Z3 が必要** | `probatio-ire`: `check --solver <bin>`, `prove --solver <bin>`, `audit-gaps --solver <bin>`, `diagnose --solver <bin>` | 指定した `z3` バイナリ（または [tools/pyz3shim](../../tools/pyz3shim/README.md)） |
| **任意で Lean 4 (`v4.37.1`)＋ソースビルドが必要** | `probatio-ire`: `prove --solver lean_bv`<br>`probatio-verify`: `--arith-cert <file> [--lean-kernel <file>]` | ピン止め Lean 4 (`formal/lean/lean-toolchain`) と `lake build` で生成した `formal/lean/`・`probatio-lean-kernel`（リリースアーカイブ非同梱） |

## `probatio-ire` サブコマンド一覧

- 引数なし・未知のサブコマンドは終了コード `2`、トップレベルの `-h` / `--help` / `help` は終了コード `0` を返します。
- サブコマンド個別の `-h` / `--help` に対応しているのは `agent-tools`・`audit-gaps`・`diagnose`・`witness` のみです（`witness` 配下の `keygen` / `mint` / `verify` 個別、およびその他のサブコマンドでは未知フラグ扱いとなり終了コード `2`）。
- 値付きロングフラグは原則 `--flag=value` 記法に対応しています。例外（非対応・一部対応）のみ各行に記載します。
- `check --json` や `diagnose --json` の診断分類（`code_fix` / `contract_change` / `internal_compiler_error`）は [`references/ja/LANGUAGE.md`](./LANGUAGE.md#構造化診断の分類) を参照してください。

### ビルド・検査・実行

| サブコマンド | 書式とフラグ | デフォルト・値域・例外 | 終了コード |
| :--- | :--- | :--- | :--- |
| `check` | `check [--json] [--require-proof] [--solver <bin>] <path>` | `--require-proof` 既定 `false`。`UNVERIFIED` は通常警告のみで通過し、`--require-proof` 指定時は失敗。 | `0`=OK<br>`1`=診断・`COUNTEREXAMPLE`・(`--require-proof` 時 `UNVERIFIED`)<br>`2`=usage |
| `emit-go` | `emit-go [-o\|--out <file> \| --out-dir <dir>] [--package <name>] [--module <path>] [--target <cli\|lib\|wasm>] [--js-namespace <name>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--arith-cert-out <file>] [--json] <path>` | `--target` 既定 `cli`（`lib`=組み込み Go ライブラリ、`wasm`=WASM ブリッジ）。`--target lib` では `--package <name>`（`main` 以外）が必須。`--module` は生成 `go.mod` のモジュールパス、`--js-namespace` は `wasm` 時の JS グローバル名。`--arith-cert-out` は数値区間・DBM の算術証明書 JSON を書き出す。出力先未指定時は標準出力へ `main.go`（`--target lib` 時は `<package>.go` 単体；完全なモジュール構成には `--out-dir` を使用）。`-o`/`--out` と `--out-dir` は排他。`--out=` は未対応。 | `0`=成功<br>`1`=公開鍵読込・診断・書込エラー<br>`2`=usage |
| `build` | `build [-o\|--out <bin>] [--target <cli\|wasm>] [--module <path>] [--js-namespace <name>] [--no-wasm-exec] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path>` | `--target` 既定 `cli`（`wasm` 時は `GOOS=js GOARCH=wasm` で `.wasm` を生成し、`--no-wasm-exec` 未指定時は隣へ `wasm_exec.js` もコピー）。既定出力名は入力ベース名（`.` 等は `probatio-ire-app`、`wasm` 時は `.wasm`、Windows の `cli` 時は `.exe` 自動付与）。`--out=` は未対応。 | `0`=成功<br>`1`=公開鍵読込・ビルド・診断エラー<br>`2`=usage |
| `run` | `run [--dry-run] [--plan-out <file>] [--backend <auto\|eval\|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]` | `--plan-out` 指定時は暗黙に `--dry-run`。`--backend` 既定 `auto`（`--dry-run` / `--plan-out` 時は Core IR 直接実行を優先し、未対応 `extern` がある場合のみ Go ビルドへ自動切替。本番書込み `run` は常に Go ビルド実行で `--backend=eval` は終了コード `2`、`eval` 指定時の未対応 `extern` は終了コード `1`）。`--trace-lock` は `trace-check` の入力となる実行トレース JSON を出力。 | `1`=公開鍵読込・コンパイル・未対応 `extern` エラー<br>`2`=usage・不正 `--backend`<br>実行時はアプリ終了コード |
| `plan` | `plan [-o\|--out\|--plan-out <file>] [--backend <auto\|eval\|go>] [--trace-lock <file>] [--proof-lock <file>] [--proof-lock-pub <pub.json>] [--baseline-manifest <manifest.json>] [--json] <path> [-- args...]` | `run --dry-run` の短縮形。既定 `--backend=auto` で `go build` なしの Core IR 直接実行を優先（未対応 `extern` 時は Go ビルドへ自動切替）。`-o`/`--out` は `--plan-out` の別名（`-o=`/`--out=` は未対応）。未指定時は標準出力へ Plan JSON。 | `1`=エラー<br>`2`=usage・不正 `--backend`<br>実行時はアプリ終了コード |
| `validate` | `validate [--data <file>] [--json] <path>` | JSON（既定）・`.env`・`.toml`・`.yaml`/`.yml` に対応。スキーマ 0 件でエラー、`--data` はスキーマ 1 件時のみ有効。 | `0`=ok<br>`1`=検証エラー<br>`2`=usage |

### 契約・差分・統合診断

| サブコマンド | 書式とフラグ | デフォルト・値域・例外 | 終了コード |
| :--- | :--- | :--- | :--- |
| `manifest` | `manifest [--format\|-f json\|text\|mermaid\|policy\|dag\|dag-json\|tools-schema] [--baseline-manifest <manifest.json>] [--binary <bin>] [--binary-sha256 <hex>] [--require-tag <TagA,TagB>]... [--json] <path>` | 既定 `format=text`。`--json` は `format=json` に上書き。用途: `policy`（`probatio-apply` 用契約）、`dag`/`dag-json`（タグ依存グラフ）、`tools-schema`（エージェント向けツール定義）。`--binary`・`--binary-sha256`・`--require-tag` は `--format policy` 時のみ可。`--binary-sha256` は 64 桁小文字 hex 必須。`-f=` は未対応。 | `0`=成功<br>`1`=ハッシュ計算/不一致・診断・ベースライン緩和・未宣言 tag・出力エラー<br>`2`=usage・未知形式 |
| `diff` | `diff [--fail-on-expand] [--fail-on-relax] [--json] <old-manifest.json> <path>` | 差分を `HIGH` / `MEDIUM` / `LOW` 順に表示。`--fail-on-expand` は `HIGH` 拡張、`--fail-on-relax` は契約緩和（非緩和ロック違反）で失敗。 | `0`=問題なし<br>`1`=読込/診断エラー・各ゲート該当<br>`2`=usage |
| `trace-check` | `trace-check [--quiet-unused] [--json] <trace-lock.json> <path>` | `--trace-lock` で出力した順序付きイベント配列を厳格パースし `flow` 権限と照合。 | `0`=一致<br>`1`=不一致・読込/診断エラー<br>`2`=usage |
| `audit-gaps` | `audit-gaps [--solver <bin>] [--timeout <dur>] [--max-boundary <N>] [--fail-on-high] [--json] [-h\|--help] <path>` | `--timeout` は `> 0` の Go duration、`--max-boundary` 既定 `4`（`> 0`）。`<= 0` は終了コード `2`。 | `0`=正常<br>`1`=診断エラー・`--fail-on-high` 該当<br>`2`=usage |
| `diagnose` | `diagnose [--baseline\|--baseline-manifest <manifest.json>] [--solver <bin>] [--timeout <dur>] [--max-steps <N>] [--max-states <N>] [--max-boundary <N>] [--no-fail-on-high] [--json] [-h\|--help] <path>` | `check`・`prove`・`audit-gaps`・`manifest diff`（非緩和ロック）の 1 パス統合診断。既定 `--max-steps 64`, `--max-states 10000`（ともに `> 0`）。`--timeout`（Go duration）と `--max-boundary`（`audit-gaps` 準拠）も `> 0`（`<= 0` は終了コード `2`）。既定で高リスクギャップ検出時に失敗し、`--no-fail-on-high` で無効化。 | `0`=PASS<br>`1`=FAIL・エラー<br>`2`=UNVERIFIED・usage |

### 証明・合成・外部境界

| サブコマンド | 書式とフラグ | デフォルト・値域・例外 | 終了コード |
| :--- | :--- | :--- | :--- |
| `prove` | `prove [--json] [--solver <bin>] [--proof-lock-out <file>] [--proof-lock-sign-key <priv.json>] [--goal <flow\|tag>] [--forbid <TagA,TagB>]... [--max-steps <N>] [--max-states <N>] <path>` | 既定 `--max-steps 64`, `--max-states 10000`（ともに `> 0`）。`--solver lean_bv` 指定時は Lean 4 (`bv_decide`) で `QF_BV` 証明を検算する（ソースビルド環境・Lean 4 必須）。`--forbid` 空文字不可。`--proof-lock-out` は `--solver` 必須、`--proof-lock-sign-key` は `--proof-lock-out` 必須。出力には確認済み範囲（`checked`: 宣言タグ順序・アフィン消費・到達可能性・int64 区間解析・該当時の `tag ... proves` / SMT）と未確認範囲（`not-checked`: 各 `flow` が実行時に `Ok` で成功できるか、`--solver` 未指定時の外部 SMT チェック）を明記（`--json` では `scope.checked` / `scope.not_checked`）。 | `0`=PASS<br>`1`=FAIL・致命エラー<br>`2`=UNVERIFIED・usage |
| `synthesize` | `synthesize --goal\|-g <flow\|tag> [--from <t1,t2>]... [--format\|-f text\|json\|ire\|mermaid] [--json] [--max-steps <N>] [--max-states <N>] <path>` | `--goal` 必須。既定 `format=text`, `--max-steps 64`, `--max-states 10000`（ともに `> 0`）。`--json` は `format=json` と同義。`-g=` と `-f=` は未対応。 | `0`=到達<br>`1`=到達不能・エラー<br>`2`=探索上限打ち切り・usage |
| `emit-smt` | `emit-smt [-o\|--out <file> \| --out-dir <dir>] [--fn <name>] [--json] <path>` | `-o`/`--out` と `--out-dir` は排他。`=` 記法は全面未対応。 | `0`=成功<br>`1`=エラー<br>`2`=usage |
| `scan-purity` | `scan-purity [-o\|--out <file>] [--pkg <import>]... [--src-dir <dir>] [--goroot <dir>] [--waivers <file>] [--go-version <ver>] [--goos <os>] [--goarch <arch>] [--impact] [--json] [pkg...]` | 未指定時は `std/*` 相当の 8 パッケージ（`bytes`, `math`, `math/big`, `math/bits`, `path`, `strconv`, `strings`, `unicode/utf8`）。`-o`/`--out` 指定時はファイル書出後に即終了し `--impact` を出さない。`--out=` と `--pkg=` のみ `=` 可。 | `0`=成功<br>`1`=スキャン/書出エラー<br>`2`=usage |
| `agent-tools` | `agent-tools [--held <TagA,TagB>]... [--bind <Tag(k=v,...)>]... [--check-call <flow>] [--json] [-h\|--help] <path>` | 保有タグ・束縛値に応じて公開ツールを絞り込み、`--check-call` 指定時は `ALLOWED` / `BLOCKED` を判定。 | `0`=成功・`ALLOWED`<br>`1`=診断エラー・`BLOCKED`<br>`2`=usage・未知 flow |

### 分離チケット (`witness`)

| サブコマンド | 書式とフラグ | デフォルト・値域・制約 | 終了コード |
| :--- | :--- | :--- | :--- |
| `witness keygen` | `witness keygen --priv-out <file> --pub-out <file> [--json]` | Ed25519 鍵ペア（`key_id` 含む）を生成。`--priv-out` と `--pub-out` の両方必須。 | `0`=成功<br>`1`=生成/書込エラー<br>`2`=usage |
| `witness mint` | `witness mint --key <priv> --tag <Name> --issuer <who> --out <ticket.witness.json> [--bound <val>] [--ttl <dur>] [--consumes] [--dir <base>] [--file <rel>]... [--read-file <Schema=rel>]... [--read <Schema.key=json>]... [--proves <expr>] [--json]` | `--key`, `--tag`, `--out` 必須（未指定は終了コード `2`）。`--issuer` は内部発行処理で必須（未指定は終了コード `1`）。`--ttl` は `> 0` の Go duration。`--dir` 省略かつファイル系指定時は `.` 補完。 | `0`=成功<br>`1`=鍵読込/発行/保存エラー<br>`2`=usage |
| `witness verify` | `witness verify --pub <pub> [--dir <base>] [--ledger <file>] [--consume] [--expect-tag <Name>] [--expect-bound <Key>] [--json] <ticket.witness.json>` | `--pub` とチケット 1 件必須。`--dir` 省略かつチケットに `Files`/`ReadFiles` がある場合は `.` 補完。`--consume` 指定時は台帳ファイルで 1 回限り消費を検証。 | `0`=VALID<br>`1`=INVALID・読込エラー<br>`2`=usage |

## ビルド済みアプリのランタイムフラグ

`probatio-ire build` で生成した実行ファイルは単独実行時に以下を受け取ります（値付きフラグは `=` 記法に対応）。

| フラグ | 挙動 |
| :--- | :--- |
| `--dry-run` | ファイルを書き換えず計画のみ検証・実行 |
| `--plan-out <file>` | Plan JSON をファイルへ出力（指定時は暗黙に `--dry-run`） |
| `--trace-lock <file>` | `probatio-ire trace-check` で照合できる `flow` 実行トレース JSON を出力 |
| `-- <args...>` | 以降の引数を `envArg(i)` としてアプリ本体へ渡す |

## `probatio-apply`

`probatio-ire/internal/*` を一切 import しない独立バイナリです。全値付きロングフラグが `=` 記法に対応しています。

```text
probatio-apply [--policy <policy.json> | --allow-no-policy] [--baseline-policy <old-policy.json>]
  [--dir <base-dir>] [--rollback] [--rollback-out <inverse.json>]
  [--rebase] [--rebase-after <prior-or-rollback.json>]
  [--replay-bin <bin>] [--replay-sha256 <hex>]
  [--witness-mermaid-out <file.mmd>] [--check-only] [--json] [-h|--help|help]
  <plan.json> [plan2.json ...]
```

| フラグ | 必須 / 既定値 | 役割 |
| :--- | :--- | :--- |
| `--policy <policy.json>` | **既定で必須** | 検証ポリシー（`policy_version: 2`・`allowed_files` 必須、未知キー拒否。`schemas` はプランに対象ファイルがある場合に必須）。 |
| `--allow-no-policy` | 既定 `false` | `--policy` の省略を明示的に許可（ローカル開発向け）。 |
| `--baseline-policy <file>` | 任意 | 旧ポリシーに対する単調非緩和ロックを検査。 |
| `--dir <base-dir>` | 既定 `.` | 適用対象ベースディレクトリ。 |
| `--rollback` / `--rollback-out <file>` | 既定 `false` / 任意 | 逆計画の適用 / 適用前の逆計画 JSON 出力。 |
| `--rebase` / `--rebase-after <file>` | 既定 `false` / 任意 | 複数 Plan の競合判定・2 状態不変条件合成チェック（Proof-Preserving Rebase）。 |
| `--replay-bin <bin>` / `--replay-sha256 <hex>` | 任意 | 最小環境変数で対象バイナリを再実行照合。`--replay-sha256` は 64 桁小文字 hex。 |
| `--witness-mermaid-out <file.mmd>` | 任意 | 証人グラフを Mermaid 形式で出力。 |
| `--check-only` / `--json` | 既定 `false` | 適用せず検証のみ / 結果を JSON 出力。 |

- **排他・条件付き必須ルール**:
  - `--rollback`・`--rebase`・`--rebase-after` は互いに排他です（違反時は終了コード **`2`**）。`--rebase` は位置引数 2 件以上、`--rebase-after` は 1 件が必須です（違反時は終了コード **`2`**）。
  - `--check-only` と `--rollback-out`、`--witness-mermaid-out` と `--rebase`/`--rebase-after` は併用不可です（違反時は終了コード **`1`**）。
  - `--baseline-policy` には `--policy` が必須です。`--replay-sha256` には `--replay-bin` が必須です。`policy.binary_sha256` 固定時は `--replay-bin` が必須で、`policy.deterministic == false` 時は `--replay-bin` が拒否されます（いずれも違反時は終了コード **`1`**）。
- **終了コード**: `0`=成功・help、`1`=検証・適用失敗（上記の `--policy` 欠落および併用不可/条件付き必須違反を含む）、`2`=usage・`--rollback`/`--rebase`/`--rebase-after` 排他違反。

## `probatio-verify`

`probatio-ire/internal/*` を一切 import しない独立バイナリです。

```text
probatio-verify [--json] [--purity-lock <file>] [--waivers <file>] [--arith-cert <file> [--lean-kernel <file>]] [-h|--help] <module-dir> <manifest.json>
```

| フラグ・引数 | 制約 | 役割 |
| :--- | :--- | :--- |
| `<module-dir> <manifest.json>` | 位置引数 2 件必須 | `emit-go --out-dir` の生成モジュールと対応するマニフェスト。 |
| `--purity-lock <file>` | 任意（`=` 可） | `$GOROOT/src`（AST import 閉包）から独立再解析して照合。 |
| `--waivers <file>` | 任意（`=` 可） | `--purity-lock` 必須（未指定は `WAIVERS_WITHOUT_LOCK` で `FAIL`）。 |
| `--arith-cert <file>` | 任意（`=` 可） | `emit-go --arith-cert-out` で出力した算術証明書 JSON を独立検算。 |
| `--lean-kernel <file>` | 任意（`=` 可） | `--arith-cert` 必須。`probatio-lean-kernel` バイナリパスを明示指定（ソースビルド前提）。 |
| `--json` | 既定 `false` | 監査レポートを構造化 JSON で出力。 |

- **終了コード**: `0`=PASS、`1`=FAIL（`INCONCLUSIVE` より優先）、`2`=INCONCLUSIVE、`3`=USAGE。

## 入出力・終了コードの具体例

正常系（静的検査・契約違反なし）:

```text
入力: probatio-ire check examples/theme_app
出力: ok
終了コード: 0
```

契約違反（12 件の構造化診断）:

```text
入力: probatio-ire check --json examples/bad_cases
出力: {"ok": false, "count": 12, "diagnostics": [ ... ]}  （全文見本: sample/bad_cases_diag.json）
終了コード: 1
```

必須ポリシー欠落:

```text
入力: probatio-apply plan.json  （--policy も --allow-no-policy も未指定）
結果: policy 必須エラーで適用を行わずに終了
終了コード: 1（引数形式不正・--rollback/--rebase/--rebase-after 排他違反は 2）
```

## 関連ドキュメント

- `.ire` の型・構文・証明タグ・`extern`: [`references/ja/LANGUAGE.md`](./LANGUAGE.md)
- 内部アーキテクチャ・信頼境界: [`references/ja/ARCHITECTURE.md`](./ARCHITECTURE.md)
- ビルド・テスト・ワークフロー追試: [`docs/DEVELOPMENT.md`](../../docs/DEVELOPMENT.md)
