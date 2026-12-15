# Probatio Ire Python Z3 Shim (`tools/pyz3shim`)

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
![Python + z3-solver](https://img.shields.io/badge/Python-z3--solver-3776AB?style=flat-square&logo=python&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](../../LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

ネイティブの `z3` コマンドが入っていない開発・CI 環境で、`probatio-ire` の `--solver <bin>` オプションへ渡せる Z3 互換ラッパーバイナリです。
`main.go` が `z3_shim.py` を `//go:embed` で内蔵し、実行時に `python -u -c` 経由で Python パッケージ `z3-solver` を呼び出します。

## 仕組みと前提

- **ビルド時**: Go 1.27 以上（外部 Go パッケージ不要）。
- **実行時**: `PATH` 上の `python` コマンドと、`import z3` 可能な `z3-solver` パッケージ（`tools/oracle` の仮想環境など）。

`probatio-ire` の `check --solver`、`prove --solver`、`audit-gaps --solver` は、ソルバに `--version` 応答と `-in` 対話モードでの SMT-LIB2 評価を要求します。`pyz3shim` はこれらを `z3.Z3_eval_smtlib2_string` へ橋渡しします。

## ビルドと実行例

bash:

```bash
go build -o pyz3shim ./tools/pyz3shim
./pyz3shim --version
probatio-ire prove --solver ./pyz3shim examples/release_gate
```

PowerShell:

```powershell
go build -o pyz3shim.exe ./tools/pyz3shim
.\pyz3shim.exe --version
probatio-ire.exe prove --solver .\pyz3shim.exe examples\release_gate
```

## 対応インタフェースと利用境界

| 項目 | 仕様・制約 |
| :--- | :--- |
| バージョン照会 | `--version` または `-version` で `Z3 version <version>` を標準出力へ返し、終了コード `0` で終了します。 |
| SMT-LIB2 評価 | `-in` 指定時またはファイル引数未指定時は標準入力から、ファイル引数指定時はそのファイルから S 式を読み取って順次評価します（`(exit)` で終了）。 |
| 配布・用途の境界 | 開発および CI 向けの補助シムであり、本番リリース配布バイナリの対象外です。`main.go` は起動時に外部プロセス `python` を実行するため、Python と `z3-solver` が利用できない環境では動作しません。 |

## LICENSE

[MIT](../../LICENSE.MIT)

Third-Party → [NOTICE.md](./NOTICE.md)
