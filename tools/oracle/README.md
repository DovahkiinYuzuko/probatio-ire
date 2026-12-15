# Probatio Ire Verification Oracle (`tools/oracle`)

Go 本体の外部依存ゼロ構成を保ったまま、Python 側で独立に検証を行うための補助ツール群です。
`z3-solver` の wheel にネイティブの Z3 ライブラリが同梱されているため、OS へ個別に `z3` コマンドを入れなくても SMT-LIB2（`probatio-ire emit-smt` の出力）の検証と `hypothesis` によるランダム差分テストを実行できます。

## 同梱物

- `solve_smt.py` (`probatio-solve-smt`): `emit-smt` が出力した `.smt2` ファイル / ディレクトリ / 標準入力、または `--target <ire-path>` を Z3 で解き、`PROVED` / `COUNTEREXAMPLE` / `UNVERIFIED` / `UNSUPPORTED`（反例時は符号付き 64 ビット整数値）を返します。まず `QF_BV` で解き、広い 64 ビット乗算などビットブラストが `unknown` になった場合は厳密な符号付き `QF_NIA` 変換へ自動フォールバックします（`SAT` 反例は元の `QF_BV` 式で再検証済みのみ返します）。
- `tests/test_examples_smt.py`: `examples/` 配下の `emit-smt` 出力を Z3 で検証し、意図的なオーバーフロー / ゼロ除算で反例が正しく返ることも自己検査します。
- `tests/test_interval_vs_z3.py`: `hypothesis` で境界付き `int64` 関数群をランダム生成し、Go 側の区間解析および `emit-smt` 出力を、Python 側で独立に構築した Z3 `QF_NIA`（任意精度整数 + Go と同じ 0 方向切り捨て除算/剰余）オラクルと突合します。あわせて `QF_BV` → `QF_NIA` 変換の 4 ビット全探索等価性と、`emit-go` での `rt.Safe*` 省略・保持も確認します。
- `tests/test_strict_json_oracle.py`: `probatio-ire validate` を、Python 側の独立した厳密 JSON（RFC 8259 + 重複キー / `int64` 境界 / スキーマ制約）オラクルと突合します。

## 前提

- Python 3.11 以上
- Go 1.27 以上（テスト開始時に `probatio-ire` を一時ディレクトリへ 1 回だけビルドします）

## セットアップと実行

以降のコマンドは `tools/oracle` ディレクトリ内で実行してください。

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

### `uv` を使う場合（任意）

```bash
cd tools/oracle
uv sync --extra verify
uv run pytest -v
```

## `solve_smt.py` の単体実行

`probatio-ire emit-smt` の対象をそのまま渡す例:

```bash
# uv の場合
uv run probatio-solve-smt --target ../../examples/formal_stdlib

# pip (venv 有効化済み) の場合
probatio-solve-smt --target ../../examples/formal_stdlib
```

生成済みの `.smt2` ファイルやディレクトリを渡す例（`--json` で機械可読出力、`--strict` で `UNSUPPORTED` も失敗扱い）:

```bash
python solve_smt.py path/to/output.smt2 --json
python solve_smt.py path/to/smt_dir --strict
```

## 環境変数

- `PROBATIO_ORACLE_EXAMPLES`: `hypothesis` のバッチ試行回数（既定: `20`。`test_interval_vs_z3.py` は 1 バッチあたり 6 関数をまとめて検証するため、既定でも計 120 関数を検査します）。
- `PROBATIO_IRE_BIN`: 事前ビルド済み `probatio-ire`（Windows は `.exe`）のパスを指定すると、テスト開始時のビルドを省略できます。
