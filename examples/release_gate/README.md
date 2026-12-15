# release_gate（Probatio Ire 実践サンプル）

2つの JSON 設定ファイル（`service.json` と `flags.json`）をまたいで、**本番サービスのリリース・ロールバック・段階ロールアウト・kill switch・メンテ切替・動的メタデータ編集**を安全に行うスタンドアロン CLI です。

## なぜこの設計にするか（4ファイル分離）

| ファイル | 役割 | `write` 権限 |
| --- | --- | --- |
| `contract.ire` | 人間がレビュー対象にする契約（制約型＋`accept`/`reject` 自己テスト、2つの `schema`、証明タグ、`extern`） | なし（宣言のみ） |
| `rules.ire` | 完全純粋ロジック `fn`（非負整数 / SemVer 解析＆比較、`prod` 下限・上限チェック、ロールアウト刻み幅検証） | **構造的に不可** |
| `gates.ire` | 読み取り専用ゲート `flow`（`GateChecked` / `ProdHardened` / `VersionVerified` / `RollbackVerified` / `RolloutApproved` を発行） | **ゼロ** |
| `commands.ire` | 最小権限の書き込み `flow` と CLI ディスパッチャ（`entry flow main`） | 必要キーのみ |

### コンパイル時・実行時に守られる不変条件

- **昇格手順の飛ばし防止**: `commitRelease` は `requires GateChecked, ProdHardened, VersionVerified` を要求するため、凍結チェック・`prod` 安全基準・SemVer 単調増加のどれか1つでも省くとコンパイルが通りません。
- **不変インフラのロック**: `Service.env`、`Service.network.port`、`Service.network.tls` には `main` を含めどの `flow` にも `write` 権限がありません。
- **未管理バイト列の完全保持**: `service.json` の `account_id`（$2^{53}$ 超整数 `9007199254740995`）、`secrets`、`upstream_pools`（小数 `0.7500` / `0.2500`）と、`flags.json` の `unmanaged_cohorts` はスキーマ外に置かれ、書き換え後も 1 バイトも変化しません。
- **障害対応を塞がない非対称ルール**: `freeze = true` の間は新規 `release` とフラグ拡大をブロックしつつ、`rollback`・フラグ縮小（0% 停止含む）・`killswitch` は実行できます。`killswitch payments on` は同じ `Plan` 内で `rollout.new_checkout` も自動で `0%` に落とします。
- **急拡大の歯止め**: `prod` 環境では 1 回の `rollout` 拡大幅を最大 `+25%` に制限します。

## ビルドと動作確認

リポジトリルートで `probatio-ire` をビルドしたあと、ネイティブ CLI `release_gate` を作れます。

```bash
go build -o probatio-ire ./cmd/probatio-ire
./probatio-ire check examples/release_gate
./probatio-ire build -o /tmp/release_gate examples/release_gate
```

`examples/release_gate` に移動して実行します（`--dry-run` を付けるとファイルを触らず JSON の `Plan` だけを表示します）。

```bash
cd examples/release_gate

# 1. 現在状態の確認（完全読み取り専用）
/tmp/release_gate -- status

# 2. 新バージョン昇格の dry-run（service.json と flags.json の 2 ファイル変更 Plan を確認）
/tmp/release_gate --dry-run -- release 1.5.0 yuzuko REL-2048

# 3. 急拡大の拒否例（prod では +25% 超えでエラー）
/tmp/release_gate --dry-run -- rollout new_checkout 80 yuzuko REL-2049

# 4. 段階拡大の許可例（10% -> 30%, +20%）
/tmp/release_gate --dry-run -- rollout new_checkout 30 yuzuko REL-2049

# 5. 決済 kill switch ON（rollout.new_checkout も同一 Plan で 0% へ自動停止）
/tmp/release_gate --dry-run -- killswitch payments on yuzuko INC-77

# 6. 緊急ロールバック（凍結中でも実行可能）
/tmp/release_gate --dry-run -- rollback 1.4.1 yuzuko INC-78

# 7. メンテナンス切替（ON はメッセージ必須 / OFF は null を書き込み）
/tmp/release_gate --dry-run -- maintenance on yuzuko OPS-12 "DB maintenance in progress"
/tmp/release_gate --dry-run -- maintenance off yuzuko OPS-13

# 8. 許可済み動的メタデータの参照・更新・削除
/tmp/release_gate -- meta get meta.canary_region
/tmp/release_gate --dry-run -- meta set meta.incident_ref INC-77 yuzuko INC-77
/tmp/release_gate --dry-run -- meta del meta.note yuzuko OPS-14

# 9. レート制限 / タイムアウト調整（prod は rps >= 100 かつ timeout <= 15000ms）
/tmp/release_gate --dry-run -- tune 2400 2500 yuzuko OPS-15

# 10. 実際に反映してトレースを宣言権限と照合
/tmp/release_gate --trace-lock /tmp/rg-trace.json -- release 1.5.0 yuzuko REL-2048
../../probatio-ire trace-check /tmp/rg-trace.json .
```

## 契約の可視化

```bash
./probatio-ire manifest --format text examples/release_gate
./probatio-ire manifest --format mermaid examples/release_gate
```
