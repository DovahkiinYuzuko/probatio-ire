# Probatio Ire Verification Oracle (`tools/oracle`)

![Python 3.11+](https://img.shields.io/badge/Python-3.11%2B-3776AB?style=flat-square&logo=python&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](../../LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

Go 本体の外部依存ゼロ構成を保ったまま、Python 側で独立に検証を行うための補助ツール兼 CLI です。
`z3-solver` の wheel にネイティブの Z3 ライブラリが同梱されているため、OS へ個別に `z3` コマンドを導入しなくても、SMT-LIB2（`probatio-ire emit-smt` の出力）の検証と `hypothesis` によるランダム差分テストを実行できます。

## 目次

- [同梱物](#同梱物)
- [前提](#前提)
- [セットアップとテスト実行](#セットアップとテスト実行)
- [solve_smt.py (probatio-solve-smt) の単体実行](#solve_smtpy-probatio-solve-smt-の単体実行)
- [環境変数](#環境変数)
- [LICENSE](#license)

## 同梱物

| ファイル | 役割 |
| :--- | :--- |
| `solve_smt.py` (`probatio-solve-smt`) | `.smt2` ファイル・ディレクトリ・標準入力、または `--target <ire-path>` を Z3 で解き、`PROVED` / `COUNTEREXAMPLE` / `UNVERIFIED` / `UNSUPPORTED`（反例時は符号付き 64 ビット整数値）を返します。 |
| `tests/test_examples_smt.py` | `examples/` 配下の `emit-smt` 出力を Z3 で検証し、意図的なオーバーフローおよびゼロ除算で反例が返ることも自己検査します。 |
| `tests/test_interval_vs_z3.py` | `hypothesis` で境界付き `int64` 関数群をランダム生成し、Go 側の区間解析・`emit-smt` 出力・`emit-go` での `rt.Safe*` 省略/保持を、Python 側独立 Z3 `QF_NIA` オラクルと突合します。 |
| `tests/test_strict_json_oracle.py` | `probatio-ire validate` を、Python 側の独立した厳密 JSON（RFC 8259 + 重複キー / `int64` 境界 / スキーマ制約）オラクルと突合します。 |
| `tests/test_audit_regression.py` | `solve_smt.py` の SMT-LIB2 パーサおよび N 項 `xor` / `=` などの変換に関する回帰テストです。 |

- **`solve_smt.py` のフォールバック動作**: まず `QF_BV` で解き、広い 64 ビット乗算などでビットブラストが `unknown` になった場合は厳密な符号付き `QF_NIA` 変換へ自動フォールバックします（`SAT` 反例は元の `QF_BV` 式で再検証できたもののみ返します）。
- **オラクルの等価性検査**: `test_interval_vs_z3.py` の Python 側 `QF_NIA` オラクルは任意精度整数と、Go と同じ 0 方向切り捨て除算/剰余を用います。あわせて、`QF_BV` から `QF_NIA` への 4 ビット全探索等価性も確認します。

## 前提

- Python 3.11 以上
- Go 1.27 以上（テスト開始時に `probatio-ire` を一時ディレクトリへ 1 回だけビルドします。`PROBATIO_IRE_BIN` 指定時は省略可）

## セットアップとテスト実行

`tools/oracle` ディレクトリへ移動して実行します。

### `uv` を使う場合（最短手順）

bash:

```bash
cd tools/oracle
uv sync --extra verify
uv run pytest -v
```

PowerShell:

```powershell
cd tools\oracle
uv sync --extra verify
uv run pytest -v
```

### `pip` を使う場合（標準 `venv`）

Windows (PowerShell):

```powershell
cd tools\oracle
python -m venv .venv
.\.venv\Scripts\Activate.ps1
pip install -e ".[verify]"
pytest -v
```

Linux / macOS:

```bash
cd tools/oracle
python3 -m venv .venv
source .venv/bin/activate
pip install -e ".[verify]"
pytest -v
```

## `solve_smt.py` (`probatio-solve-smt`) の単体実行

`probatio-ire emit-smt` の対象ディレクトリをそのまま渡す例です。

bash:

```bash
# uv の場合
uv run probatio-solve-smt --target ../../examples/formal_stdlib

# pip (venv 有効化済み) の場合
probatio-solve-smt --target ../../examples/formal_stdlib
```

PowerShell:

```powershell
# uv の場合
uv run probatio-solve-smt --target ..\..\examples\formal_stdlib

# pip (venv 有効化済み) の場合
probatio-solve-smt --target ..\..\examples\formal_stdlib
```

生成済みの `.smt2` ファイルやディレクトリを渡すこともできます。

bash:

```bash
python solve_smt.py path/to/output.smt2 --json
python solve_smt.py path/to/smt_dir --strict
```

PowerShell:

```powershell
python solve_smt.py path\to\output.smt2 --json
python solve_smt.py path\to\smt_dir --strict
```

### CLI オプションと終了コード

| オプション / 引数 | 型・デフォルト | 挙動 |
| :--- | :--- | :--- |
| `inputs` | 位置引数（0 個以上） | `.smt2` ファイル、`.smt2` を含むディレクトリ、または標準入力を表す `-`。`--target` と併用可（両方省略時は終了コード `2`）。 |
| `--target <path>` | 文字列（未指定） | 指定した `.ire` ファイルまたはディレクトリに対し `probatio-ire emit-smt` を実行して結果を検証します。 |
| `--bin <path>` | 文字列（未指定） | `--target` 実行時に使う事前ビルド済み `probatio-ire` のパス。 |
| `--timeout-ms <ms>` | 整数（既定: `15000`） | 検証条件（VC）1 件あたりの Z3 タイムアウト（ミリ秒）。 |
| `--json` | フラグ（既定: `false`） | 結果を構造化 JSON 形式で標準出力へ出力します。 |
| `--strict` | フラグ（既定: `false`） | `UNSUPPORTED` の関数が 1 件以上ある場合も終了コード `1` を返します。 |

- **終了コード**: `0` = 全件 `PROVED`（かつ `--strict` 時は `UNSUPPORTED` なし）、`1` = `COUNTEREXAMPLE` / `UNVERIFIED`（または `--strict` 時の `UNSUPPORTED`）、`2` = 引数不足・入力読込エラー・実行失敗。

## 環境変数

| 変数名 | 既定値 | 役割 |
| :--- | :--- | :--- |
| `PROBATIO_ORACLE_EXAMPLES` | `20` | `hypothesis` のバッチ試行回数（`test_interval_vs_z3.py` は 1 バッチあたり 6 関数をまとめて検証するため、既定値でも計 120 関数を検査します）。 |
| `PROBATIO_IRE_BIN` | 未設定 | 事前ビルド済み `probatio-ire`（Windows は `.exe`）のパス。設定するとテスト開始時および `solve_smt.py --target` 実行時のビルドを省略します。 |

## LICENSE

[MIT](../../LICENSE.MIT)

Third-Party → [NOTICE.md](./NOTICE.md)
