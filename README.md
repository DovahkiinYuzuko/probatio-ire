# Probatio Ire

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](./LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

変数だけでなく、**関数とファイル I/O にも型定義があったら面白そう**という発想から作った、Go 1.27 へコンパイルする言語・ツールチェーンです。`.ire` ソースと対象設定ファイルを受け取り、値域制約・純粋性・I/O 権限・処理順タグ・算術安全性を静的検査したうえで、隔離された Go モジュールやネイティブ実行ファイル、変更計画 JSON を生成します。

変数・関数・ファイル I/O に厳格な型を持たせる設計は形式検証とも相性がよさそうだと思い、区間解析やモデル検査、SMT ソルバ連携といった機能もサブ要素として組み込んでいます。

## どんなコードが書けるか

値域付きの型（`type`）、設定ファイルの静的スキーマ（`schema`）、純粋関数（`fn`）、I/O 権限と処理順タグを持つ手順（`flow`）を 1 つの構文で書けます。

```ire
type Theme = "light" | "dark"
type Port  = int where 1..65535

schema Config @ "config.json" {
  ui.theme: Theme
  server.port: Port
}

tag Validated

fn formatPort(p: Port) -> string {
  return "port=${p}"
}

flow checkTheme() -> Result<Theme, Error>
  read Config.ui.theme
  produces Validated
{
  return Ok(Config.ui.theme.get()?)
}

entry flow main() -> Result<Unit, Error>
  read Config.ui.theme, Config.server.port
  write Config.ui.theme
{
  let _ = checkTheme()?
  let p = Config.server.port.get()?
  print(formatPort(p))
  emit Config.ui.theme.set("dark")
  return Ok(unit())
}
```

## 使い方

### 1. ビルド

`probatio-ire` をビルドします（補助バイナリ `probatio-apply` / `probatio-verify` を含めた構成は [`docs/DEVELOPMENT.md`](./docs/DEVELOPMENT.md) に記載しています）。

bash:

```bash
go build -o probatio-ire ./cmd/probatio-ire
```

PowerShell:

```powershell
go build -o probatio-ire.exe ./cmd/probatio-ire
```

### 2. `.ire` を Go コードへ変換して実行する

設定ファイルなしの [`examples/formal_stdlib/main.ire`](./examples/formal_stdlib/main.ire) を Go コードへ変換（`emit-go`）し、そのままコンパイルして実行（`run`）します。

bash:

```bash
./probatio-ire emit-go examples/formal_stdlib
./probatio-ire run examples/formal_stdlib
```

PowerShell:

```powershell
.\probatio-ire.exe emit-go examples/formal_stdlib
.\probatio-ire.exe run examples/formal_stdlib
```

`run` の出力:

```text
deploying on port 8080
total=100 bigSq=81000000000000000000000000000000000000 fmt=100
```

<details>
<summary>生成される Go コードの概要（全文は sample/formal_stdlib.go）</summary>

`emit-go` は各制約型を非公開フィールド構造体（`sealed.Probatio_Percent` 等）に、アフィン消費タグを消費直後にゼロ化される型へ展開した Go ソースを出力します。実際に生成されたコード全文は [`sample/formal_stdlib.go`](./sample/formal_stdlib.go) に保存しています。

</details>

### 3. ファイル I/O スキーマの検査と変更計画の出力

3 ファイル構成の [`examples/theme_app/`](./examples/theme_app) に対して静的検査（`check`）と変更計画のドライラン（`plan`）を実行します。あわせて契約違反を集めた [`examples/bad_cases/`](./examples/bad_cases) も試せます。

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

<details>
<summary>plan・check --json の出力見本（sample/theme_app_plan.json・sample/bad_cases_diag.json）</summary>

- `check examples/theme_app` は `ok` を返して終了コード `0` で終了します。
- `plan` は対象ファイルを書き換えず、変更差分と検証用スキーマを含む JSON（実出力見本: [`sample/theme_app_plan.json`](./sample/theme_app_plan.json)）を出力します。
- `check --json examples/bad_cases` は 12 件の構造化診断 JSON（実出力見本: [`sample/bad_cases_diag.json`](./sample/bad_cases_diag.json)）を返して終了コード `1` で終了します。

</details>

## 名前の由来

- **Probatio（プロバティオ）**: ラテン語で「検証・証明・吟味」を意味する名詞です。`Proba`（「試せ・証明せよ・承認せよ」の命令形）と `Stipulatio`（古代ローマ法の厳格な要式契約）を掛け合わせる過程で生まれました。
- **Ire（イレ）**: ラテン語で「行くこと」を意味する動詞 `eo` の不定法で、コンパイル先の **Go** になぞらえたサブネームです。将来ほかの言語へ展開する際も、`Probatio Rubigo`（Rust＝錆）や `Probatio Anguis`（Python＝蛇）のように並べるシリーズ命名を想定しています。

## 同梱サンプルと出力見本

| サンプル | ファイル数 | 内容 |
| :--- | ---: | :--- |
| [`examples/theme_app/`](./examples/theme_app) | 3 | 最小構成のチュートリアル用アプリ |
| [`examples/release_gate/`](./examples/release_gate) | 7 | 2 ファイルをまたぐリリース＆フィーチャーフラグ管理 CLI |
| [`examples/dogfood_baseline/`](./examples/dogfood_baseline) | 5 | テスト結果とマニフェスト差分で更新をゲートする CLI |
| [`examples/formal_stdlib/`](./examples/formal_stdlib) | 1 | `consumes`・区間解析安全 `int64`・`from error`・`BigInt`・`std/*` 確認用 |
| [`examples/bad_cases/`](./examples/bad_cases) | 1 | 12 種の契約違反と JSON 診断出力の確認用 |

生成結果の見本は [`sample/`](./sample) に置いています（[`formal_stdlib.go`](./sample/formal_stdlib.go) / [`theme_app_plan.json`](./sample/theme_app_plan.json) / [`bad_cases_diag.json`](./sample/bad_cases_diag.json)）。

## 詳細ドキュメント

全 CLI コマンド仕様、構文リファレンス、4 層隔離モジュールや `probatio-apply` / `probatio-verify` の内部設計、設計上の境界、テストや検証ツールの詳細は [`docs/DEVELOPMENT.md`](./docs/DEVELOPMENT.md) にまとめています。

## LICENSE

[MIT](./LICENSE.MIT)
