# Probatio Ire 開発・検証ガイド

← [README](../README.md) | [English](./DEVELOPMENT.en.md)

このリポジトリを clone してビルド・テスト・検証・コントリビューションを行う人向けの手順をまとめています。

## 目次

- [開発環境の前提と 3 バイナリのビルド](#開発環境の前提と-3-バイナリのビルド)
- [ローカルテストと追試](#ローカルテストと追試)
- [Lean 4 形式検証と独立カーネルのビルド・テスト](#lean-4-形式検証と独立カーネルのビルドテスト)
- [本番想定エンドツーエンド・ワークフロー](#本番想定エンドツーエンドワークフロー)
- [CI・リリースの構成](#ciリリースの構成)
- [リポジトリ運用上の注意](#リポジトリ運用上の注意)
- [関連ドキュメント](#関連ドキュメント)

## 開発環境の前提と 3 バイナリのビルド

- **Go 1.27 以上**（ルート `go.mod` の外部 Go 依存はゼロ）
- **任意: Python 3.11 以上**（独立オラクル検証スイート [`tools/oracle/`](../tools/oracle/README.md) またはネイティブ `z3` なしの検証シム [`tools/pyz3shim/`](../tools/pyz3shim/README.md) を利用する場合）
- **任意: Lean 4（`leanprover/lean4:v4.37.1`、`elan` 管理）**（[`formal/lean/`](../formal/lean) の形式証明・`probatio-lean-kernel` 独立検算器・`--solver lean_bv`・DRT テスト・`lake check` を実行する場合）

bash:

```bash
go build -o probatio-ire ./cmd/probatio-ire
go build -o probatio-apply ./cmd/probatio-apply
go build -o probatio-verify ./cmd/probatio-verify
```

PowerShell:

```powershell
go build -o probatio-ire.exe ./cmd/probatio-ire
go build -o probatio-apply.exe ./cmd/probatio-apply
go build -o probatio-verify.exe ./cmd/probatio-verify
```

## ローカルテストと追試

Go 1.27 環境では、標準 `encoding/json/jsontext` との差分テスト [`runtime/rt/jsonraw_diff_go127_test.go`](../runtime/rt/jsonraw_diff_go127_test.go)（`//go:build go1.27`）も含めて全テストが実行されます。

bash:

```bash
go vet ./...
go test -count=1 ./...
go test -fuzz=FuzzParseStrictJSON -fuzztime=10s ./runtime/rt
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

PowerShell:

```powershell
go vet ./...
go test -count=1 ./...
# Windows で仮想メモリ上限に当たる場合は並列度を抑えて実行
# go test -count=1 -p 4 ./...
go run ./cmd/probatio-ire scan-purity --out purity.lock.json
go run ./cmd/probatio-ire prove examples/release_gate
```

Python 側（`z3-solver` + `hypothesis` + `pytest`）の独立オラクル検証手順は [`tools/oracle/README.md`](../tools/oracle/README.md) に、ネイティブ `z3` なしの検証ラッパーは [`tools/pyz3shim/README.md`](../tools/pyz3shim/README.md) に記載しています。なお、Z3 依存の Go テストは `z3` CLI が未導入の環境では既定でスキップされますが、`PROBATIO_REQUIRE_Z3=1` を指定すると未導入時にスキップせず失敗します。

## Lean 4 形式検証と独立カーネルのビルド・テスト

[`formal/lean/`](../formal/lean) には、数値区間解析・DBM・`QF_BV` の健全性定理を収めた純粋カーネル対象 `ProbatioCore`（`PreludeCore` / `CoreBVSoundness` / `IntervalSoundness` / `DBMSoundness`）と、独立算術証明書チェッカー `probatio-lean-kernel` が含まれています。ツールチェーンは [`formal/lean/lean-toolchain`](../formal/lean/lean-toolchain)（`leanprover/lean4:v4.37.1`）に固定しています。

bash:

```bash
# 1. Lean ライブラリと独立カーネルバイナリ（formal/lean/.lake/build/bin/probatio-lean-kernel）をビルド
(cd formal/lean && lake build Probatio ProbatioCore probatio-lean-kernel)

# 2. 禁止構文（sorry / admit / native_decide / axiom 等）と標準 3 公理のみの依存を検査
python3 .github/scripts/verify_lean_guards.py syntax
python3 .github/scripts/verify_lean_guards.py axioms

# 3. 隔離ディレクトリでの lake check（Linux + bubblewrap 必須。6 カーネル全回しは --paranoid を追加）
python3 .github/scripts/verify_lean_guards.py lake-check

# 4. Go 実装と Lean 証明・独立カーネルの統合 / DRT / ArithCert E2E テストを必須実行
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./internal/smt -run "TestLeanBV|TestParseAndValidateLeanAxioms|TestRenderLeanBVFile|TestFormalLeanContainsNoSorryAdmitOrAxiom"
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./internal/interval -run "TestIntervalLeanDRT"
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./internal/checker -run "TestDBMLeanDRT"
PROBATIO_REQUIRE_LEAN=1 go test -v -count=1 ./cmd/probatio-verify -run "TestArithCertEndToEndAndTampering"
```

PowerShell:

```powershell
# 1. Lean ライブラリと独立カーネルバイナリをビルド
Push-Location formal/lean
lake build Probatio ProbatioCore probatio-lean-kernel
Pop-Location

# 2. 禁止構文と標準 3 公理のみの依存を検査（lake check の bwrap サンドボックスは Linux 向け）
python .github/scripts/verify_lean_guards.py syntax
python .github/scripts/verify_lean_guards.py axioms

# 3. Go 実装と Lean の統合 / DRT / ArithCert E2E テストを必須実行
$env:PROBATIO_REQUIRE_LEAN = "1"
go test -v -count=1 ./internal/smt -run "TestLeanBV|TestParseAndValidateLeanAxioms|TestRenderLeanBVFile|TestFormalLeanContainsNoSorryAdmitOrAxiom"
go test -v -count=1 ./internal/interval -run "TestIntervalLeanDRT"
go test -v -count=1 ./internal/checker -run "TestDBMLeanDRT"
go test -v -count=1 ./cmd/probatio-verify -run "TestArithCertEndToEndAndTampering"
```

Lean 依存の Go テストは Lean ツールチェーン未導入環境では既定でスキップされますが、`PROBATIO_REQUIRE_LEAN=1` を指定すると未導入時にスキップせず失敗します。

## 本番想定エンドツーエンド・ワークフロー

[`examples/release_gate/`](../examples/release_gate) を対象に、`emit-go` → `manifest` / `policy` → `probatio-verify` → `plan` → `trace-check` → `probatio-apply --check-only` → `diff --fail-on-expand --fail-on-relax` を一連で確認する手順です。

bash:

```bash
# 1. 隔離 Go モジュールと契約を書き出し、独立検証器で監査（0=PASS, 1=FAIL, 2=INCONCLUSIVE）
./probatio-ire emit-go examples/release_gate --out-dir /tmp/rg_mod
./probatio-ire manifest --format json examples/release_gate > /tmp/rg_manifest.json
./probatio-ire manifest --format policy examples/release_gate > /tmp/rg_policy.json
./probatio-verify --json /tmp/rg_mod /tmp/rg_manifest.json

# 2. Plan JSON と Trace JSON を生成（ファイルは書き換えない / 正常時: 終了コード 0）
(cd examples/release_gate && ../../probatio-ire plan --plan-out /tmp/plan.json --trace-lock /tmp/trace.json . -- release 1.5.0 yuzuko REL-2048)

# 3. flow 単位のアクセスログ検証（正常時: 終了コード 0）
./probatio-ire trace-check /tmp/trace.json examples/release_gate

# 4. 独立 applier でポリシー・SHA-256 検証付きチェック（実適用する場合は --check-only を外す / 正常時: 終了コード 0）
./probatio-apply --dir examples/release_gate --policy /tmp/rg_policy.json --check-only --json /tmp/plan.json

# 5. 契約マニフェスト差分（差分なし: 終了コード 0 / HIGH 拡張・非緩和ロック違反: 終了コード 1）
./probatio-ire diff --fail-on-expand --fail-on-relax --json /tmp/rg_manifest.json examples/release_gate
```

PowerShell:

```powershell
# 1. 隔離 Go モジュールと契約を書き出し、独立検証器で監査（0=PASS, 1=FAIL, 2=INCONCLUSIVE）
.\probatio-ire.exe emit-go examples/release_gate --out-dir "$env:TEMP\rg_mod"
.\probatio-ire.exe manifest --format json examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_manifest.json"
.\probatio-ire.exe manifest --format policy examples/release_gate | Out-File -Encoding utf8 "$env:TEMP\rg_policy.json"
.\probatio-verify.exe --json "$env:TEMP\rg_mod" "$env:TEMP\rg_manifest.json"

# 2. Plan JSON と Trace JSON を生成（ファイルは書き換えない / 正常時: 終了コード 0）
Push-Location examples/release_gate
..\..\probatio-ire.exe plan --plan-out "$env:TEMP\plan.json" --trace-lock "$env:TEMP\trace.json" . -- release 1.5.0 yuzuko REL-2048
Pop-Location

# 3. flow 単位のアクセスログ検証（正常時: 終了コード 0）
.\probatio-ire.exe trace-check "$env:TEMP\trace.json" examples/release_gate

# 4. 独立 applier でポリシー・SHA-256 検証付きチェック（実適用する場合は --check-only を外す / 正常時: 終了コード 0）
.\probatio-apply.exe --dir examples/release_gate --policy "$env:TEMP\rg_policy.json" --check-only --json "$env:TEMP\plan.json"

# 5. 契約マニフェスト差分（差分なし: 終了コード 0 / HIGH 拡張・非緩和ロック違反: 終了コード 1）
.\probatio-ire.exe diff --fail-on-expand --fail-on-relax --json "$env:TEMP\rg_manifest.json" examples/release_gate
```

`examples/release_gate` の各サブコマンド（`status` / `release` / `rollback` / `rollout` / `killswitch` / `freeze` / `maintenance` / `tune` / `meta`）の試用手順は [`examples/release_gate/README.md`](../examples/release_gate/README.md) にまとめています。

## CI・リリースの構成

| ワークフロー | 対象環境・トリガー | 主な内容 |
| :--- | :--- | :--- |
| [`.github/workflows/ci.yml`](../.github/workflows/ci.yml) | `push` (`banana`, `issue-*`) / `pull_request` / `workflow_dispatch`<br>`ubuntu-latest`, `windows-latest` | `go-test`: `go vet`, `go test -count=1 ./...`（Unix は `z3` CLI を導入し `PROBATIO_REQUIRE_Z3=1` で必須実行）, 3 バイナリビルド, [`.github/scripts/smoke_examples.py`](../.github/scripts/smoke_examples.py) による全 8 サンプルの `check` / `prove`・Go lib / WASM / Playground・`release_gate` スモーク, [`.github/scripts/verify_installer.py`](../.github/scripts/verify_installer.py) による `release-manifest.txt` と `install.sh` / `install.ps1` のモック検証, Unix のみ Z3 prove スモークおよび `FuzzParseStrictJSON` 10 秒。<br>`oracle-verify`: `ubuntu-latest` で `tools/oracle` の `uv sync --frozen --extra verify` + `uv run pytest -v`。<br>`lean-verify`: `ubuntu-latest` でピン止め Lean 4 (`v4.37.1`) と `bubblewrap` を導入し、[`.github/scripts/verify_lean_guards.py`](../.github/scripts/verify_lean_guards.py) による禁止構文・標準 3 公理・隔離 `ProbatioCore` への標準 `lake check`、および `PROBATIO_REQUIRE_LEAN=1` での Go 統合 / DRT / ArithCert E2E テストを実行。 |
| [`.github/workflows/lean-paranoid.yml`](../.github/workflows/lean-paranoid.yml) | `push` (`banana`) / 週次スケジュール（日曜 18:00 UTC） / `workflow_dispatch`<br>`ubuntu-latest` | `lean-paranoid`: 隔離 `ProbatioCore` に対して 6 つの独立カーネル（`nanoda`, `lean4lean`, `con-ron`, `con-leche`, `Lean paranoid`, `Lean default`）を全実行する `lake check --paranoid` を定期・統合ゲートとして実行。 |
| [`.github/workflows/release.yml`](../.github/workflows/release.yml) | `v*` タグ / `workflow_dispatch`<br>`ubuntu-latest` | `verify` 通過後、[`release-manifest.txt`](../release-manifest.txt) の定義に従い `linux` / `darwin` / `windows` × `amd64` / `arm64` の 6 ターゲット向けに 3 バイナリを `CGO_ENABLED=0` でクロスビルド（`bin/` 配下）。`LICENSE.MIT`・`README.md`・`README.en.md`・`references/{ja,en}/`・`examples/`・`sample/`・`stdlib/**/*.ire` を同梱し、`install.ps1`・`install.sh`・`checksums.txt` を添付（`workflow_dispatch` 時は `dev-<sha7>` の artifact アップロードのみ、`v*` タグ時に GitHub Release を作成）。`formal/lean/` と `probatio-lean-kernel` はリリースアーカイブに含めず、ソースビルド対象としています。 |

## リポジトリ運用上の注意

- **`.gitignore` はホワイトリスト方式**: ルート `.gitignore` は先頭の `*` で全除外し、公開するパスだけを `.gitignores/*.gitignore` に `!path` で列挙してマージする構成です。公開ドキュメントやソースファイルを追加・分割・リネームしたときは、対応するフラグメントファイルを更新してルート `.gitignore` を再生成します。
- **`pyz3shim` は配布対象外**: `tools/pyz3shim` は開発・CI 向けの補助ラッパーであり、リリースアーカイブには含めません。

## 関連ドキュメント

- `.ire` の型・構文・証明タグ・`extern`: [`references/ja/LANGUAGE.md`](../references/ja/LANGUAGE.md)
- 全コマンド・フラグ・終了コード: [`references/ja/CLI.md`](../references/ja/CLI.md)
- 内部アーキテクチャ・信頼境界: [`references/ja/ARCHITECTURE.md`](../references/ja/ARCHITECTURE.md)
