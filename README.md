# Probatio Ire

![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8?style=flat-square&logo=go&logoColor=white)
[![CI](https://img.shields.io/github/actions/workflow/status/DovahkiinYuzuko/probatio-ire/ci.yml?branch=banana&label=CI&style=flat-square&logo=githubactions&logoColor=white)](https://github.com/DovahkiinYuzuko/probatio-ire/actions/workflows/ci.yml)
[![Lean 4 Paranoid](https://img.shields.io/github/actions/workflow/status/DovahkiinYuzuko/probatio-ire/lean-paranoid.yml?branch=banana&label=Lean%204%20Paranoid&style=flat-square&logo=githubactions&logoColor=white)](https://github.com/DovahkiinYuzuko/probatio-ire/actions/workflows/lean-paranoid.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg?style=flat-square&logo=opensourceinitiative&logoColor=white)](./LICENSE.MIT)

[日本語](./README.md) | [English](./README.en.md)

変数だけでなく、**関数とファイル I/O にも型定義があったら面白そう**という発想から作った、外部モジュール依存ゼロ（Go 標準ライブラリのみ）の Go / WebAssembly ドメインコア言語・ツールチェーンです。`.ire` ソースを受け取り、値域制約、純粋性、算術安全性、I/O 権限と、手順の前提や消費順を表すタグをコンパイル時に静的検査します。検査を通過すると、組み込み Go ライブラリ、ブラウザや Node.js で動く WebAssembly モジュール、独立実行ファイル、または変更計画 JSON を出力します。

値域チェックや手順の抜け漏れ、AI エージェントや自動化スクリプトによる権限逸脱を防ぎたいドメインロジックの中核に向きます。設定ファイルの安全な更新も、その I/O 権限型を使った応用例の 1 つです。変数・関数・ファイル I/O に厳格な型を持たせる設計は、形式検証とも相性がよさそうだと思い、区間解析や状態空間のモデル検査、SMT ソルバ連携といった機能もサブ要素として組み込んでいます。さらに、数値区間・DBM・`QF_BV` の検証を裏打ちする Lean 4 の形式証明基盤（[`formal/lean/`](./formal/lean)）と独立カーネル検算も、ソースビルド前提の任意機能として備えています。

## 目次

- [使い方](#使い方)
- [普通の Go と組み合わせる例](#普通の-go-と組み合わせる例)
- [必要な環境・検証範囲・設計上の制約](#必要な環境検証範囲設計上の制約)
- [エージェントスキル](#エージェントスキル)
- [サンプルと出力見本](#サンプルと出力見本)
- [詳細ドキュメント](#詳細ドキュメント)
- [名前の由来](#名前の由来)
- [LICENSE](#license)

## 使い方

### ブラウザで試す（インストール不要）

インストールなしで動作を見たいときは、[WASM Playground](https://dovahkiinyuzuko.github.io/probatio-ire/?lang=ja) を開くとブラウザ上で動かせます。値の境界拒否、脱出ゲームの状態遷移と連動失効、AI ツール公開制御の 3 本を試せます。

- Playground のソースとローカルビルドスクリプト → [`playground/`](./playground)

### インストール

下の 1 コマンドで最新リリースを入れて `PATH` まで通せます（ダウンロード時に SHA-256 検証も自動で走ります）。

bash:

```bash
curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh | sh
```

PowerShell:

```powershell
irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1 | iex
```

`PATH` を反映するには、シェルを再起動するか再読み込みしてください（Windows は実行したウィンドウへ自動で反映されますが、すでに開いている別ウィンドウは再起動が必要です）。

<details>
<summary>インストール詳細・オプション・アンインストール・ソースからのビルド</summary>

- `checksums.txt` で SHA-256 を検証したあと、`probatio-ire`・`probatio-apply`・`probatio-verify` の 3 バイナリを配置します。
- 配置先は macOS / Linux が `$HOME/.probatio/probatio-ire/bin/`、Windows が `$HOME\.probatio\probatio-ire\bin`（`HOME` 未設定時は `USERPROFILE` または Windows のユーザープロファイルフォルダ）です。親ディレクトリには `LICENSE.MIT`・`README.md`・`README.en.md`・`references/`・`examples/`・`sample/`・`stdlib/` も一緒に入ります。
- macOS / Linux では、使っているシェルの設定ファイル（`.zshrc`・`.bashrc`・`.bash_profile`・`config.fish`・`.profile`）へ `PATH` 設定を重複なしで追記します。

| 目的 | macOS / Linux (`sh`) | Windows (`pwsh` / PowerShell) |
| :--- | :--- | :--- |
| バージョン指定 | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --version v0.4.0` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -Version v0.4.0` |
| `PATH` を変更しない | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --no-modify-path` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -NoModifyPath` |
| インストール先変更 | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| PROBATIO_IRE_HOME=/path/to/dir sh` | `$env:PROBATIO_IRE_HOME='C:\path\to\dir'; irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1 \| iex` |
| アンインストール | `curl -fsSL https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.sh \| sh -s -- --uninstall` | `& ([scriptblock]::Create((irm https://raw.githubusercontent.com/DovahkiinYuzuko/probatio-ire/HEAD/install.ps1))) -Uninstall` |

- 環境変数でも `PROBATIO_IRE_VERSION`（バージョン指定）や `PROBATIO_IRE_NO_MODIFY_PATH=1`（`PATH` 未変更）を指定できます。
- GitHub Releases アセットからも取得できます → [install.sh](https://github.com/DovahkiinYuzuko/probatio-ire/releases/latest/download/install.sh) / [install.ps1](https://github.com/DovahkiinYuzuko/probatio-ire/releases/latest/download/install.ps1)

#### ソースからのビルド

Go 1.27 以上があれば、リポジトリ直下で 3 バイナリをビルドできます。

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

- テスト実行・開発手順 → [`docs/DEVELOPMENT.md`](./docs/DEVELOPMENT.md)

</details>

### 導入確認

インストールできたら、Go 未導入の環境でも単体で動く `prove` を同梱サンプル（[`examples/pure_ledger/`](./examples/pure_ledger)）へ実行して動作を確認できます。

bash:

```bash
probatio-ire prove "$HOME/.probatio/probatio-ire/examples/pure_ledger"
```

PowerShell:

```powershell
probatio-ire prove "$env:USERPROFILE\.probatio\probatio-ire\examples\pure_ledger"
```

<details>
<summary>出力例を見る（PASS が出れば動作 OK）</summary>

1 行目のカッコ内には指定したパスが表示されます。

```text
probatio-ire prove: PASS (examples/pure_ledger)
  model-check: states=1 max_depth=0 bounded=false reachable_tags=0 unreachable_tags=0 reachable_flows=0 unreachable_flows=0 deadlocks=0
  interval int64: proved=5 runtime_checked=0 failed=0
  checked: declared tag order, affine consumption, and reachability (model-check); int64 interval arithmetic
  not-checked: whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok); external SMT solver checks (--solver not set)
```

</details>

リポジトリを clone してソースビルドした場合は、`./probatio-ire prove examples/pure_ledger` に読み替えてください。`PROBATIO_IRE_HOME` で導入先を変えた場合や、Windows で `$env:HOME` を別に設定している場合は、そのフォルダ配下を指定します。

## 普通の Go と組み合わせる例

Probatio Ire が出力するのは外部モジュール依存ゼロの普通の Go パッケージです。値域・手順・ファイル権限をコンパイル時に固定したい部分だけを `.ire` に書いて、普通の Go アプリからそのまま `import` して組み合わせられます。

[`examples/battle_core/`](./examples/battle_core) は、RPG のダメージ計算・必殺技の 1 回消費・セーブデータ JSON の書き換え権限を `.ire` に書き、普通の Go アプリから呼び出す例です。

**普通の Go からの呼び出し**（[`examples/battle_core/main.go`](./examples/battle_core/main.go) の抜粋）:

```go
import "example.com/battlecore"

// 1. 通常のバトル計算
dmg, _ := battlecore.CalcDamage(180, 40, 1)
left, _ := battlecore.RemainingHp(300, dmg)

// 2. 範囲外の攻撃力やゼロ除算は、計算本体に入る前の入口でエラーになる
_, errCheat := battlecore.CalcDamage(99999, 40, 1)
_, errZero := battlecore.CalcDamage(180, 40, 0)

// 3. ディスクの save.json を書き換えずに、メモリ上でセーブ変更計画 JSON を取得
saveBytes, _ := os.ReadFile("save.json")
res, _ := battlecore.Run(battlecore.RunOptions{
	Files: map[string][]byte{"save.json": saveBytes},
})
```

**実行結果（`go run .`）**:

```text
normal hit: damage=320 boss_hp_after=0
cheat atk(99999) rejected: atk: Atk value 99999 outside 1..999
zero critDiv(0) rejected: critDiv: CritDiv value 0 outside 1..10
flow stdout: boss defeated! save update staged
staged save changes (2 ops, save.json untouched):
  - boss_hp: 300 -> 0
  - cleared: false -> true
```

- 普通の Go 側から範囲外の攻撃力（`atk=99999`）や `critDiv=0` を渡すと、計算に入る前の入口検証でエラーが返ります。
- `battlecore.Run` にメモリ上の `save.json` を渡すと、ディスクのファイルは書き換えずに `boss_hp` と `cleared` の変更計画 JSON だけを受け取れます。
- `save.json` の `hero_hp` には書き込み権限を付けていないため、変更しようとするコードはコンパイル時に拒否されます。
- `prove` では必殺技タグ（`Charged`）の 1 回限り消費と `Victory` への到達（デッドロック 0 件）、4 箇所の整数演算でオーバーフローやゼロ除算が起きないことを事前に確かめています。

<details>
<summary>ルール側の .ire コードを見る（examples/battle_core/main.ire 抜粋）</summary>

```ire
type Atk = int where 1..999
  accept(1, 180, 999)
  reject(0, -10, 1000)

type Def = int where 1..999
type CritDiv = int where 1..10
type Hp = int where 0..9999
type Damage = int where 1..9999

schema Save @ "save.json" {
  hero_hp: Hp
  boss_hp: Hp
  cleared: bool
}

tag Charged
tag Victory
terminal Victory

fn calcDamage(atk: Atk, def: Def, critDiv: CritDiv) -> int {
  let base = (atk * 2) / critDiv
  if base > def {
    return base - def
  }
  return 1
}

fn remainingHp(hp: Hp, dmg: Damage) -> int {
  if dmg >= hp {
    return 0
  }
  return hp - dmg
}

// ... (Charged を発行する flow chargeBurst と entry flow main の全文は examples/battle_core/main.ire を参照)

flow finishBoss(atk: Atk, def: Def, critDiv: CritDiv) -> Result<Unit, Error>
  read Save.boss_hp
  write Save.boss_hp, Save.cleared
  consumes Charged
  produces Victory
{
  let bossHp = Save.boss_hp.get()?
  let dmg = calcDamage(atk, def, critDiv)
  let nextHp = remainingHp(bossHp, Damage.parse(dmg)?)
  if nextHp > 0 {
    return Err(error("boss still standing: ${nextHp} hp left"))
  }
  emit Save.boss_hp.set(0)
  emit Save.cleared.set(true)
  return Ok(unit())
}
```

</details>

<details>
<summary>手元で試すコマンドと prove の出力を見る</summary>

このリポジトリを clone したルートディレクトリで実行します（bash / PowerShell 共通。最後の `go run .` には Go 1.27 以上が必要です。`emit-go` は無出力で `examples/battle_core/gen/battlecore` を生成します）。

```bash
probatio-ire prove examples/battle_core
probatio-ire emit-go --target lib --package battlecore --module example.com/battlecore --out-dir examples/battle_core/gen/battlecore examples/battle_core
cd examples/battle_core
go run .
```

`prove` の出力:

```text
probatio-ire prove: PASS (examples/battle_core)
  model-check: states=4 max_depth=3 bounded=false reachable_tags=2 unreachable_tags=0 reachable_flows=2 unreachable_flows=0 deadlocks=0 terminal_states=1
  interval int64: proved=4 runtime_checked=0 failed=0
  checked: declared tag order, affine consumption, and reachability (model-check); int64 interval arithmetic
  not-checked: whether each flow can succeed with Ok at runtime (model-check assumes declared produces on Ok); external SMT solver checks (--solver not set)
```

</details>

- `.ire` の型・制約・`schema`・タグの構文仕様 → [`references/ja/LANGUAGE.md`](./references/ja/LANGUAGE.md)
- WebAssembly 出力・Z3 追加証明（`prove --solver z3`）の手順 → [`references/ja/CLI.md`](./references/ja/CLI.md)

## 必要な環境・検証範囲・設計上の制約

| 必要な環境 | 対象コマンド・条件 |
| :--- | :--- |
| 単体バイナリのみ | `check`・`prove`・`audit-gaps`・`diagnose`（いずれも `--solver` なし）、`emit-go`、`validate`、`manifest`、`diff`、`trace-check`、`synthesize`、`emit-smt`、`agent-tools`、`witness`、`probatio-apply`（`--replay-bin` なし） |
| 条件付きで Go 1.27 以上 | `plan`・`run --dry-run`（既定のインタプリタで回る範囲なら Go 不要。`--backend=go` を付けたときや、未対応の外部関数を使うときだけ必要） |
| `PATH` 上の Go 1.27 以上 | `build`、`--dry-run`・`--plan-out` を付けない通常の `run`、`scan-purity`、`probatio-verify`、生成した Go ライブラリのビルド・実行 |
| 外部ソルバ（`z3` など） | `prove`・`check`・`audit-gaps`・`diagnose` に `--solver <bin>` を付けたとき |
| 任意で Lean 4（`v4.37.1`）＋ソースビルド | `prove --solver lean_bv`、`emit-go --arith-cert-out` と `probatio-verify --arith-cert --lean-kernel`（`formal/lean/` と `probatio-lean-kernel` はリリースアーカイブ非同梱のため、clone 後に `lake build` して利用。手順は [`docs/DEVELOPMENT.md`](./docs/DEVELOPMENT.md)・[`references/ja/CLI.md`](./references/ja/CLI.md)） |

生成される Go ライブラリと WebAssembly モジュール自体は外部 Go モジュールに依存しません（ブラウザや Node.js で WebAssembly を動かすときは Go 標準のローダ `wasm_exec.js` を使います）。

### 静的検査と実行時検査の境界

**外部ファイルの実データと実行時成否**: `prove` がコンパイル時に検査するのは宣言された手順タグの遷移と整数演算の範囲であり、外部ファイルの中身や各 `flow` が実行時に `Ok` を返すかどうかは対象外です。設定ファイルや実行時入力が変わるたびに再コンパイルや全経路の実行解析を走らせずに済むよう、コンパイル時は宣言された契約の検証に絞り、実行時データに依存する判定と切り分ける設計です。実ファイルの妥当性確認は `validate`、`flow` の実行確認と変更計画の作成は `plan`（または `run --dry-run`）、適用前のポリシー照合と原子適用は `probatio-apply` が受け持ちます。

**状態空間探索の上限**: モデル検査には既定の上限（最大 64 ステップ・最大 10,000 状態）があり、これを超える規模の状態グラフは未確認（`UNVERIFIED`・終了コード `2`）で打ち切られます。状態爆発で検査が終わらなくなるのを防ぎ、探索コストの上限を固定しているためです。既定の上限を超える設計では、`--max-steps` と `--max-states` で上限を引き上げられます。

- 探索上限フラグ・終了コードの詳細 → [`references/ja/CLI.md`](./references/ja/CLI.md)

### ネットワーク・DB・動的スキーマを直接扱わない制約

`.ire` の `schema` が対象とするのは静的に定義された JSON・YAML・TOML・`.env` ファイルに限られ、任意のネットワーク通信、データベース I/O、実行時まで構造が決まらない動的データの処理は `.ire` 単体では書けません。これは、フィールド単位の型制約と宣言外の副作用をコンパイル時に静的に検証・遮断する隔離性を優先し、データ構造と副作用の経路を静的スキーマと許可済みの外部関数（`extern`）だけに絞っているからです。通信・DB・UI を含むアプリでは全体を `.ire` で書かず、値域・手順・権限を固定したい中核だけを `.ire` にして `emit-go --target lib` で出力します。外側の通信や動的処理は普通の Go で書き、上の [`examples/battle_core/`](./examples/battle_core) のように組み合わせて使います。

- 4 層隔離コード生成と信頼境界の設計 → [`references/ja/ARCHITECTURE.md`](./references/ja/ARCHITECTURE.md)

## エージェントスキル

ツールをインストール済みなら、Agent Skills 対応環境でスキル（[`skills/probatio-ire/`](./skills/probatio-ire)）もそのまま追加して AI から使えます。

```bash
npx skills add DovahkiinYuzuko/probatio-ire
```

スキルを入れると、AI は次の 3 段階に沿って処理を進めます。

- `.ire` の作成と静的チェック・証明（`check` / `diagnose` / `prove`）
- 生成された Go コードの独立チェッカーによる検証（`emit-go` + `probatio-verify`）
- 変更計画の作成とポリシー照合付きの適用（`plan` + `probatio-apply`）

実際にファイルを書き換える前や、型・I/O 権限を緩める必要がある場面では、作業を止めて人へ確認を求める手順をスキルに組み込んでいます。

- スキル定義の全文 → [`skills/probatio-ire/SKILL.md`](./skills/probatio-ire/SKILL.md)

## サンプルと出力見本

ほかのサンプルと実出力は `examples/` と `sample/` に分けて置いてあります。

| サンプル | ファイル数 | 内容 | 出力見本（[`sample/`](./sample)） |
| :--- | ---: | :--- | :--- |
| [`examples/battle_core/`](./examples/battle_core) | 4 | RPG バトル計算・必殺技 1 回消費・セーブ JSON 権限を `.ire` で書いて、普通の Go アプリから呼ぶ例 | — |
| [`examples/pure_ledger/`](./examples/pure_ledger) | 1 | 外部ファイルを使わない純粋計算コア（区間解析・Z3 証明・Go ライブラリ / WASM 出力） | [`pure_ledger_prove.json`](./sample/pure_ledger_prove.json) |
| [`examples/dungeon_escape/`](./examples/dungeon_escape) | 4 | 脱出ゲームの進行ルール・従属状態の連動失効・最短経路の自動合成・3 形式の設定ファイル編集 | [`dungeon_escape_synthesize.mmd`](./sample/dungeon_escape_synthesize.mmd) / [`dungeon_escape_witness.mmd`](./sample/dungeon_escape_witness.mmd) |
| [`examples/agent_gate/`](./examples/agent_gate) | 3 | 保有タグに応じて AI エージェントへ見せるツールを段階的に絞る記事公開ゲート | [`agent_gate_tools_before.json`](./sample/agent_gate_tools_before.json) / [`agent_gate_tools_after.json`](./sample/agent_gate_tools_after.json) |
| [`examples/formal_stdlib/`](./examples/formal_stdlib) | 1 | 標準ライブラリ・多倍長整数（`BigInt`）・承認消費・生成 Go コードの確認用 | [`formal_stdlib.go`](./sample/formal_stdlib.go) |
| [`examples/theme_app/`](./examples/theme_app) | 3 | 設定ファイルの変更計画を作る 3 ファイルの入門例 | [`theme_app_plan.json`](./sample/theme_app_plan.json) |
| [`examples/release_gate/`](./examples/release_gate) | 7 | 2 ファイルをまたぐリリース＆フィーチャーフラグ管理 CLI（日本語ガイド: [`examples/release_gate/README.md`](./examples/release_gate/README.md)） | — |
| [`examples/dogfood_baseline/`](./examples/dogfood_baseline) | 5 | テスト結果とマニフェスト差分で更新を判定する CLI | — |
| [`examples/bad_cases/`](./examples/bad_cases) | 1 | 12 種の契約違反と JSON 診断出力の確認用 | [`bad_cases_diag.json`](./sample/bad_cases_diag.json) |

- ブラウザ用 Playground のソースとローカルビルドスクリプト → [`playground/`](./playground)

## 詳細ドキュメント

目的に合わせて 4 つに分けています。

| ドキュメント | 内容 | 対象読者 |
| :--- | :--- | :--- |
| [`references/ja/LANGUAGE.md`](./references/ja/LANGUAGE.md) | 言語仕様（型・制約・ファイル I/O スキーマ・手順タグ・外部関数・診断分類） | `.ire` を書く人 |
| [`references/ja/CLI.md`](./references/ja/CLI.md) | 全 17 サブコマンド・関連バイナリのフラグ・探索上限・終了コード・実行時依存 | ツール・CI で実行する人 |
| [`references/ja/ARCHITECTURE.md`](./references/ja/ARCHITECTURE.md) | 全体パイプライン、4 層隔離コード生成、純粋性解析、信頼境界とディレクトリ構成 | 設計・監査・保守する人 |
| [`docs/DEVELOPMENT.md`](./docs/DEVELOPMENT.md) | リポジトリを clone して全バイナリをビルド・テスト・追試する手順と CI / リリース構成 | 開発・検証に参加する人 |

## 名前の由来

- **Probatio（プロバティオ）**: ラテン語で「検証・証明・吟味」を意味する名詞です。`Proba`（「試せ・証明せよ・承認せよ」の命令形）と `Stipulatio`（古代ローマ法の厳格な要式契約）を掛け合わせる過程で生まれました。
- **Ire（イレ）**: ラテン語で「行くこと」を意味する動詞 `eo` の不定法で、コンパイル先の **Go** にかけたサブネームです。将来ほかの言語へ広げる際も、`Probatio Rubigo`（Rust＝錆）や `Probatio Anguis`（Python＝蛇）のように並べるシリーズ命名を想定しています。

## LICENSE

[MIT](./LICENSE.MIT)
