# Probatio Ire アーキテクチャと設計境界

← [README](../../README.md) | [English](../en/ARCHITECTURE.md)

コンパイラ内部パイプライン、独立監査・適用器の構成、ランタイムのトランザクション設計、リポジトリ構成、および設計上の境界をまとめています。

## 目次

- [全体パイプライン](#全体パイプライン)
- [静的検証と Core IR 一本化](#静的検証と-core-ir-一本化)
- [4 層隔離モジュールと共有 TCB 層](#4-層隔離モジュールと共有-tcb-層)
- [トランザクション・レンズ・Rebase・証人記録](#トランザクションレンズrebase証人記録)
- [数値安全・証明ロック・契約改ざん防止](#数値安全証明ロック契約改ざん防止)
- [性能設計](#性能設計)
- [リポジトリ構成](#リポジトリ構成)
- [設計上の境界と信頼境界](#設計上の境界と信頼境界)
- [関連ドキュメント](#関連ドキュメント)

## 全体パイプライン

```mermaid
flowchart LR
  SRC[".ire + schema config"] --> CHK["parser / checker / query -> CoreProgram (ANF Core IR)"]
  CHK --> SMT["interval / prove / smt / diagnose"]
  CHK --> EVAL["eval (Core IR interpreter -> Plan JSON)"]
  CHK --> GEN["codegen (4-layer isolated Go module)"]
  CHK --> MAN["manifest.json / policy.json (v2)"]
  EVAL --> APP
  GEN --> BIN["compiled app -> Plan JSON"]
  GEN --> VER["probatio-verify (AST / template / puritycore)"]
  MAN --> VER
  BIN --> APP["probatio-apply (policy v2 / invariants / rebase / atomic write)"]
  MAN --> APP
```

以下では、静的検証と中間表現、隔離モジュールと独立バイナリ、ランタイム更新機構、数値安全と性能設計の順に各層の役割を説明します。

## 静的検証と Core IR 一本化

`internal/checker` が型・制約・純粋性・I/O 権限・証明タグを検査し、ANF 形式の中間表現 `CoreProgram`（`core_ir.go` / `core_lower.go` / `core_validate.go`）へ降下・構造検証します。後段の Core IR 直接インタプリタ（`internal/eval`）、コード生成（`internal/codegen`）、モデル検査（`internal/prove`）、SMT 変換・証人述語放電（`internal/smt`）はいずれもこの `CoreProgram` を共通入力として消費します。

単一関数のローカル再検査（`recheck_func.go`）と Salsa 式の関数単位増分クエリ基盤（`internal/query`）を備えており、宣言テーブルが未変更の編集では変更影響関数のみを再検査・再証明してやり直し範囲を抑えています。

## 4 層隔離モジュールと共有 TCB 層

コンパイル先の Go モジュールは、Go の `internal` パッケージ可視性ルールを利用して 4 層と `rt` ランタイムに隔離されます。

```mermaid
flowchart TD
  MAIN["main.go"] --> CAPS["internal/sealed/caps"]
  MAIN --> SEALED["internal/sealed"]
  MAIN --> RT["runtime/rt"]
  CAPS --> SEALED
  CAPS --> MINT["internal/sealed/internal/mint"]
  CAPS --> RT
  SEALED --> MINT
```

- `internal/sealed/internal/mint`: 証人発行トークンを保持する層です。Go の可視性規則により、`package main` から直接 import できません。
- `internal/sealed`: 制約型（非公開フィールド構造体）とアフィンタグ型を保持する層です。
- `internal/sealed/caps`: スキーマ操作・トランザクション・証人記録を仲介する権限層です。
- `main.go`: 生成アプリのエントリポイントと各 `flow` の本体です。
- `runtime/rt`: 厳格 JSON パーサ、各形式レンズ、トランザクション、ロック、witness / 2 状態不変条件評価、`rebase` 競合判定を提供する共有ランタイムです（`runtime/embed.go` に埋め込み対象 18 ファイルを列挙）。

独立バイナリ側は以下の通り、`probatio-ire/internal/*` を一切 import せずに検証・適用を担います。

- **`puritycore` 共有層**: Go パッケージの純粋性スキャン・再解析エンジンを `probatio-ire/internal/*` の外へ切り出した共有 TCB 層です。`internal/purity`（薄い型エイリアス・ラッパー）と `probatio-verify` の両方が同一ロジックを参照します。
- **`probatio-verify`**: `go/parser`・`go/ast`・`go/types` と `puritycore` / `runtime/rt` を用いて、`emit-go --out-dir` の生成モジュールを独立監査します。`--purity-lock <file>` 指定時は `$GOROOT/src`（AST の import 閉包）から毎回独立再解析して改ざんを拒否します。
  - 実装参照: テンプレート照合（`verify_sealed_templates.go` / `verify_schema_templates.go`）、基準 `rt` の SHA-256 と `*types.Package` キャッシュ（`verify_rt_mint.go` / `export_cache.go`）、FFI 禁止パッケージ判定同期、ループ不動点未収束時の `INCONCLUSIVE` 劣化。
- **`probatio-apply`**: Go 標準ライブラリと `probatio-ire/runtime/rt` のみで Plan JSON を独立再検証します。検証ゲート（正規化済み相対スラッシュパス、`os.Root` によるシンボリックリンク非経由のパス固定、SHA-256、`policy.json` の厳格検証、2 状態不変条件 `invariants`）を通過したあとに、1 ファイルずつ原子的（作成 → `Sync` → `Close` → `Rename` → 親ディレクトリ `Sync`）に適用します。
  - `policy.json` は `policy_version: 2` と `allowed_files` が必須で、未知キーを拒否します（`schemas` はプランに対象ファイルがある場合に必須）。

## トランザクション・レンズ・Rebase・証人記録

- **厳格 JSON パーサと形式保持レンズ**: 組み込みの RFC 8259 厳格パーサ（[`runtime/rt/jsonraw.go`](../../runtime/rt/jsonraw.go)）は、重複キー（`\uXXXX` 経由含む）・無効 UTF-8・末尾ゴミ・512 段超のネストを拒否します。byte-span 保持レンズ（`lens_span.go` / `lens_env.go` / `lens_toml.go` / `lens_yaml.go`）により、宣言外キー・コメント・改行（CRLF / LF）を保ったまま JSON / `.env` / `.toml` / `.yaml` を更新できます。
- **証人記録（`RecordWitness`）の配線**: コンパイラ生成コード（`internal/codegen/emit_caps.go`）では、`Mint_*` が `c.tx.RecordMintWitness(...)`（内部で `tx.RecordWitness` を呼び出し）を記録します。アフィン消費時は `c.tx.MarkWitnessConsumed(id)` を呼び、書き込み時は `Stage*WithWitnesses(..., wrefs)` 経由で Plan JSON へ証人記録を出力します。
- **電子署名チケット**: `witness keygen` / `mint` / `verify` により、Ed25519 署名付きの分離チケット（`.witness.json`）を外部承認プロセス向けに発行・台帳消費できます（`internal/witness`）。
- **Proof-Preserving Rebase とロールバック**: `probatio-apply` は適用前の逆計画を出力する `--rollback-out` と逆計画を適用する `--rollback` に加え、複数 Plan の競合判定・2 状態不変条件合成チェックを行う `--rebase` / `--rebase-after` を備えます。許可済み最小環境変数で対象バイナリを再実行照合する `--replay-bin` も利用できます。

## 数値安全・証明ロック・契約改ざん防止

- **区間解析と差分制約**: 任意精度 `math/big.Int` 閉区間解析と 2 変数差分制約（$x - y \le c$）で符号付き `int64` オーバーフローとゼロ除算の安全性を検査します。未証明の算術には `rt.SafeAdd` / `SafeSub` / `SafeMul` / `SafeNeg` / `SafeDiv` / `SafeMod` が残ります。
- **Lean 4 形式証明基盤と Proof-Carrying Arithmetic（任意・ソースビルド前提）**: [`formal/lean/`](../../formal/lean) に数値区間・DBM・`QF_BV` の健全性定理を収めた `ProbatioCore`（標準 3 公理 `propext` / `Classical.choice` / `Quot.sound` のみ）と独立カーネル `probatio-lean-kernel` を備えています。Go 実装とは差分ランダムテスト（DRT）で突き合わせ、`emit-go --arith-cert-out` で出力した算術証明書を `probatio-verify --arith-cert --lean-kernel` から独立検算できます。`prove --solver lean_bv` による `QF_BV` の `bv_decide` 検算にも対応します。
- **Ed25519 署名付き `proof.lock.json`**: `prove --solver <bin> --proof-lock-out proof.lock.json` に `--proof-lock-sign-key <priv.json>` を併用すると、意味ハッシュ付きの証明ロックに Ed25519 署名を付与できます（`internal/smt/proof_lock.go`）。`emit-go` / `build` / `run` / `plan` 側で `--proof-lock` と `--proof-lock-pub <pub.json>` を渡すと、署名と意味ハッシュの一致を確認したうえで検証済みチェックを安全に省略できます。
- **AI 仕様改ざん防止と統合診断**: 契約の抜け穴や儀式化タグを検査する契約ミューテーション検査（`internal/prove/audit_mutation.go`）と、旧マニフェスト／旧ポリシーに対する単調非緩和ロック（`manifest.CheckMonotonicLock` / `diff --fail-on-relax` / `probatio-apply --baseline-policy`）を備えます。`diagnose`（`internal/diagnose`）は `check`・`prove`・`audit-gaps`・`manifest diff` を 1 パスに統合し、修正ヒント種別を返します。

## 性能設計

- **Core IR 直接インタプリタ**（`internal/eval/`）: `plan` / `run --dry-run` 時に `go build` を挟まず `CoreProgram` を直接実行し、`runtime/rt` の `Tx` / Witness / 2 状態不変条件と共通経路で Go コンパイル実行と同一の Plan JSON・Witness・Trace を生成します（未対応の外部 Go `extern` がある場合のみ `--backend=auto` で Go ビルドへ自動フォールバック）。
- **Salsa 式関数単位増分クエリ基盤**（`internal/query/`）: 宣言テーブルハッシュと関数本体 AST 構造ハッシュ・逆依存グラフにより、未変更関数の再検査・タグ証明・契約ミューテーション検査を L1 メモリキャッシュおよび L2 ディスクキャッシュ（`os.UserCacheDir()/probatio-ire/query-cache/v1`、`PROBATIO_IRE_NO_CACHE` / `PROBATIO_IRE_CACHE_DIR` で制御可能）から再利用します。
- **`SolverPool`**（`internal/smt/solver_pool.go`）: コマンド／コンテキスト単位でソルバセッションを再利用し、プロセス起動オーバーヘッドを抑えます（Windows Job Object による子プロセス管理を含む）。
- **Tarjan SCC ベース BFS**（`internal/prove/bfs_global.go`）: 強連結成分単位で状態をまとめ、モデル検査の重複探索を削減します。
- **`tagCodec` の bitset 化**（`internal/prove/synth.go`）: タグ集合の表現を密なビット列にして、探索時のメモリ消費と比較コストを抑えます。
- **Content-Addressed バイナリキャッシュ**（`internal/driver/bincache.go`）: 入力内容ハッシュが一致するビルド済みバイナリを再利用し、再ビルドを回避します。

## リポジトリ構成

| 区分 | パス | 役割 |
| :--- | :--- | :--- |
| CLI | `cmd/probatio-ire` | コンパイラ・検査・証明・計画生成・契約管理・診断・チケット管理 CLI |
| CLI | `cmd/probatio-apply` | 独立 Plan 検証・適用・ロールバック・リプレイ・Rebase CLI |
| CLI | `cmd/probatio-verify` | 独立 Go モジュール AST・テンプレート・純粋性監査 CLI |
| コンパイラ・解析コア | `internal/lexer`, `internal/parser`, `internal/ast` | 字句解析、構文解析、AST と決定的式フォーマット |
| コンパイラ・解析コア | `internal/types`, `internal/interval`, `internal/checker`, `internal/query` | 型システム、区間解析、静的検査と `CoreProgram`（ANF Core IR）、Salsa 式関数単位増分クエリ・L1/L2 キャッシュ |
| コンパイラ・解析コア | `internal/eval`, `internal/codegen`, `internal/driver`, `internal/diag` | Core IR 直接インタプリタ、4 層隔離モジュール生成、バイナリキャッシュ・全体統括、構造化診断 |
| コンパイラ・解析コア | `internal/manifest`, `internal/diagnose` | `manifest` / `policy` (v2) / DAG / `tools-schema`、非緩和ロック、CEGIS 統合診断 |
| コンパイラ・解析コア | `internal/prove`, `internal/smt`, `internal/witness` | BFS モデル検査・合成・ギャップ/ミューテーション監査、`QF_BV`・`SolverPool`・`proof.lock.json`、分離チケット |
| コンパイラ・解析コア | `internal/purity`, `puritycore` | 純粋性スキャナの薄いラッパー層と独立共有 TCB エンジン |
| ランタイム・標準ライブラリ | `runtime`, `runtime/rt`, `stdlib` | 埋め込み対象ランタイム（厳格 JSON パーサ、4 形式レンズ、トランザクション、`rebase`、witness 評価）と `std/*` 8 モジュール |
| 形式証明基盤（任意） | `formal/lean/` | Lean 4 形式証明 `ProbatioCore`（数値区間・DBM・`QF_BV`）と独立算術証明書チェッカー `probatio-lean-kernel` |
| サンプル・補助ツール | `examples/`, `sample/`, `tools/oracle`, `tools/pyz3shim` | 同梱サンプル 5 種と出力スナップショット、Python 独立 Z3 オラクル検証スイート、開発・CI 向け Z3 互換ラッパー |
| ドキュメント | `references/ja/`, `references/en/`, `docs/` | 配布同梱の利用者向けリファレンス（日英）と、リポジトリ開発者向けガイド（`DEVELOPMENT*.md`） |

## 設計上の境界と信頼境界

### 実行とトランザクション

- **OS サンドボックスではありません**: 型・契約境界と生成 Go モジュール構造の検査が対象であり、カーネルレベルのプロセス隔離は行いません。信頼できないバイナリのシステム隔離が必要な場合は、コンテナや OS サンドボックス（`seccomp` 等）と併用します。
- **複数ファイル間の分散 2 相コミット（2PC）ではありません**: 全スキーマをメモリ検証し、読み取り専用入力を含む SHA-256 照合を通過したあと、ファイルごとに一時ファイル作成 → `Sync` → `Close` → 原子的 `Rename` → 親ディレクトリ `Sync` を行います。複数ファイル更新途中の電源断などからの復旧には、`probatio-apply --rollback-out` で保存した逆計画を利用します。
- **シンボリックリンク別名は拒否します**: 複数 `schema` 宣言が同一実体ファイルを指す場合は起動時および `probatio-apply` 実行時に拒否されます。対象ファイルを共有する場合は 1 つの `schema` 宣言にまとめます。

### 監査とロックファイル

- **`trace-lock.json` は生成バイナリによる自己申告ログです**: 実行された `flow` とアクセス権限を照合する用途であり、OS 監査（`auditd` 等）の代替ではありません。改ざん不能な実プロセス監査が必要な場合は OS 側の監査機構と組み合わせます。
- **`proof.lock.json` の署名鍵管理**: `--proof-lock-sign-key` による Ed25519 署名に対応していますが、未署名で運用する場合は意味ハッシュによる陳腐化検出のみとなります。署名検証を有効にする場合は、信頼できる CI 等で秘密鍵を保護し、消費側に `--proof-lock-pub` を指定します。
- **`purity.lock.json` の環境固定**: 生成時の Go バージョン・OS/ARCH・`$GOROOT/src` ハッシュに紐づくため、別環境へ移った場合は `probatio-ire scan-purity --out purity.lock.json` で再生成します。

### 依存とリフレクション

- **コアのゼロ依存と周辺ツール**: ルート `go.mod` の外部依存はゼロですが、`build` / 本番 `run` / `scan-purity` / `probatio-verify`（および未対応 `extern` や `--backend=go` 時の `plan`）は実行環境に Go 1.27 以上を要求します。Python 側の独立オラクル検証は [`tools/oracle/`](../../tools/oracle/README.md) に、ネイティブ `z3` なしの検証シムは [`tools/pyz3shim/`](../../tools/pyz3shim/README.md) に分離しています。
- **タグキー正規化での `reflect` 利用**: 生成アプリ本体のリフレクションは禁止していますが、`rt.CanonicalTagKey` の汎用フォールバック部および `Option` / `Result` / `List` / `Map` の `TagKey()` では、型タグ文字列生成のために `fmt.Sprintf("%T", ...)`（内部で `reflect` を利用）を使用しています。

## 関連ドキュメント

- `.ire` の型・構文・証明タグ・`extern`: [`references/ja/LANGUAGE.md`](./LANGUAGE.md)
- コマンド・フラグ・終了コード: [`references/ja/CLI.md`](./CLI.md)
- ビルド・テスト・ワークフロー追試: [`docs/DEVELOPMENT.md`](../../docs/DEVELOPMENT.md)
