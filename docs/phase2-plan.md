# Phase 2 の計画 (3 サービス: 注文 → 在庫の引当 + 決済)

2026-12-12。人間が OK を出してから実装に入る。出発点は docs/phase1-report.md の「まとめ」と、各節目の「残した制約」。

人間が決めたこと (コーディネーター経由):
- 題材は 3 サービス (注文 → 在庫の引当 + 決済)。狙いは、**新しい題材で生成器の穴を見つけて直すこと**
- 手書きの見本は消した (最初の commit 651152b。見本は tag `samples-handwritten`)
- Quint との比較はしない
- repo はローカルの phase2 ブランチだけ。push しない

## 1. 題材の仕様の案

### サービス
| サービス | 役 | config | 操作 (`Op`) | 状態・台帳 |
|---|---|---|---|---|
| 在庫 `Inventory` | 呼ばれる側 (新規) | **あり**: 品目ごとの初期在庫 `List Stock` (品目の行は config で作られる) | `reserve (key : HoldKey) (lines : List Line)` → `HoldOutcome` (`held` / `outOfStock`)、`release (key : HoldKey)` → `ReleaseOutcome`、`stock (sku : Ref Item)` → `Qty` (読む操作)、`holds` → `List Hold` (台帳を読む操作) | `items : Table Item` (初期在庫・残り)、`holds : Table Hold` (キー・明細・`held` / `released` / `rejected`。行は消さない) |
| 決済 `Payment` | 呼ばれる側 | なし | Phase 1 の例 2 のまま (`charge` / `refund` / `ledger`) | Phase 1 のまま |
| 注文 `Order` | 呼ぶ側 (呼び先 2 つ) | なし | `place (lines : List Line) (amount : Amount)` → `Ref Order`、`cancel (id : Ref Order)`、`get (id : Ref Order)` → `OrderView` (中に `id`)、`list` → `List OrderView` | `orders : Table Order`。注文ごとに `stock` と `pay` の 2 つの小さい状態 (`none` / `pending` / `ok` / `failed` / `undoing` / `undone`) と、まとめた `status` (`placing` / `confirmed` / `compensating` / `failed` / `cancelling` / `cancelled`) |

- `Line = { sku : Ref Inventory.Item, qty : Qty }` (`Qty` は 1〜5 のエンティティ)。**別のサービスの Table を指す `Ref` を含む structure** が、`List` の中に入って操作の引数になる
- `place` は引当と課金を **同時に** 送る (saga)。両方 ok → `confirmed`。片方が失敗したら、成功したほうを補償する (`release` / `refund`) → `failed`
- `cancel` (`confirmed` のときだけ): 両方を補償する → `cancelled`
- 冪等キー: 在庫は `HoldKey = { order, attempt }`、決済は Phase 1 の `Key` をそのまま使う。再送は同じキーで行う

### 全体の不変条件 (`Obs` = 注文の `list` + 在庫の `holds` と `stock` + 決済の `ledger`)
| # | 名前 | 中身 |
|---|---|---|
| K1 | `settledIsConsistent` | 落ち着いた注文は両側がそろっている: `confirmed` なら有効な引当と有効な課金がちょうど 1 つずつ、`failed` / `cancelled` なら両方とも 0 |
| K2 | `atMostOneHoldAndCharge` | 1 つの注文に有効な引当・有効な課金は高々 1 つ (Phase 1 の J1 の在庫版も含む) |
| K3 | `stockConserved` | 品目ごとに「残り + 有効な引当の数量 = 初期在庫」 (在庫だけで書けるので、在庫の `invariants` にも置く) |
| K4 | `noOrphan` | 有効な引当・課金は、存在して `failed` / `cancelled` でない注文のものだけ |

### 仕込む穴 (Lean の仕様にフラグで開ける。Phase 1 と同じ形)
| 穴 | 中身 | 破れる不変条件 (見込み) |
|---|---|---|
| H1 片方だけ成功 | 引当が `outOfStock` で返ったとき、課金の結果を見ずに `failed` にする (課金が後から ok で返っても返金しない) | K1, K4 |
| H2 補償が二重に走る | 在庫の `release` が冪等でない (解放済みの引当をもう一度戻す) + 注文が補償の `release` をタイムアウトで再送する。どちらか片方だけでは壊れない、**2 つのサービスの仕様にまたがる穴** | K3 |
| H3 タイムアウトを失敗とみなす | 課金がタイムアウトしたら `failed` にして引当だけを戻す。課金は実は適用後に返事が消えただけ (compose の穴 (c) の 3 サービス版) | K1, K4 |

直した版は K1〜K4 とも破れないこと (誤検知 0) も確かめる。

### Go の実装に入れるバグ (差分テスト・合成のテストで探す)
- 在庫 (単体の差分テスト、config と `List Line` の引数を通る): `partialReserve` (足りない品目があっても前の明細を引き当ててしまう)、`releaseTwice` (解放済みを再び戻す) の 2 種
- 注文 (相手 2 つのモデル + 故障の層 + K1〜K4): `noRefundOnStockOut` (H1 相当)、`newKeyPerRetry` (再送で新しいキー)、`timeoutIsFailure` (H3 相当)、`cancelOnlyStock` (取消で返金を送らない) の 4 種

## 2. 今回直す制約・作る機能

### 直す (Phase 2 の範囲)
| # | 制約 (phase1-report.md のどこ) | 直し方 |
|---|---|---|
| F1 | 呼び先は 1 つまで (dsl.md Q5) | `System` を「呼ぶ側 + 呼び先のリスト」にする。メッセージに呼び先を持たせ、故障のイベントもどの呼び先のものかを持つ。Go は呼び先ごとに `<Dep>Client`・アダプタ・故障の層をつなぐ |
| F2 | `caller.step` と `calls.send` が食い違っても検出しない (M6) | **`Service` と `Calls` を 1 つの宣言から作る** (下の DSL の変更点)。`dropSends` を利用者が書かなくなる |
| F3 | 呼び先に config がある System は生成できない (M7) | Go の合成テストが呼び先の config を rapid で作り、アダプタの `$reset` に渡す。Lean の穴探しは今も呼び先の config を作っているので、Go 側だけ |
| F4 | `List (Ref α)` / `Option (Ref α)` の引数、structure の中の `Ref` (M2, M3, M4) | 値の中の `Ref` を辿る処理を、rapid の生成器・Plausible の生成器・縮めの `mapRefs` で共通にする。codegen のエラーをやめる |
| F5 | view や list の中の id、config で最初からある行を参照として覚えない (M3) | Go の `Refs` が、返り値の値の中の `Ref` を全部覚える (F4 と同じ辿り方)。config で作られる行は、Lean の参照モデルが `$reset` の返事で id を返し、それを覚える |
| F6 | (新規) 別のサービスの Table を指す `Ref` | 注文の `Line.sku` は在庫の品目を指す。Go の合成テストで、在庫のモデルが返した id を注文の生成器が使えるようにする (F5 の `Refs` をサービス間で共有) |
| F7 | `System.sources` と `observe` の食い違いを検出しない (M7) | **`observe` を書かせず、`sources` から Lean が作る**。`sources` の読む操作を Lean のモデルの状態に対して実行して `Obs` を組む。Go と Lean が同じ宣言から `Obs` を集めるので食い違わない |
| F8 | 名前の Go 化 (`'` / `getId` と `getID` の衝突) (M2) | 名前の変換を 1 か所にまとめ、衝突は codegen のエラーにする。3 サービスで名前が増えるので一緒に直す |
| F9 | config の生成が毎回失敗すると何も試さずに「破れなかった」と出る (M4) | 生成できた件数を出し、0 件なら失敗にする。在庫の config で起きやすいので直す |

題材で踏んだ別の穴は、その節目で直すか、ここに足して報告する。

### 残す (Phase 2 では直さない)
- HTTP の境界 (必須キーの decode、`uint32` を超える数) — HTTP の層を作るときにまとめて
- l の Go 側 (Go の故障を合成モデルのイベントに訳して比べる)
- Go のテストでの呼ぶ側の再起動
- 組 (`α × β`) の引数 (structure で書けるので)、Prop の引数を持つ構築子
- 幅の違う数を比べる規則が Go でコンパイルできない件、文字列の長さの上限と 20 を超える下限の境目
- `types_gen.go` と `api_gen.go` の版のずれ、CLI が空行に返事をしない件
- 縮めで call id を詰めるのが 12 まで (3 サービスで反例が長いまま残るなら直す)
- 非同期 (キュー) — dsl.md の決まり 9 のまま

### DSL の書き方の変更点
**(1) 呼ぶ側を 1 つの宣言で書く (F2)**。今は `@[api_service] def service` (`step := dropSends (send {})`) と `def calls : Calls ...` を別々に書いている。これを次の形にする:

```lean
@[api_service]
def service (h : Holes := {}) : CallingService where
  name := "order"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  callees := [Inventory.service, Payment.service]   -- F1
  send := send h            -- State × Resp × List Out を返す
  onReply := onReply h
  onTimeout := onTimeout h
  restart := restart h
```
`CallingService.toService` が `step` を作る (`dropSends` はライブラリの中だけ)。Phase 1 の例 2 (shop) もこの形に書き直す。

**(2) 呼び先が 2 つのときの `Out` (F1)**。案は 2 つ (下の Q1):
- 案 A (推奨): ライブラリが `Out` を作る。利用者は `.to Inventory (.reserve k ls)` / `.to Payment (.charge k a)` のように、呼び先を名前で指して送る。`onReply` は `Out` の構築子で場合分けする。`Service` が `Type 1` なので、呼び先のリストは長さを型に持たせた形 (`Callees [inv, pay]`) にする
- 案 B: 利用者が `inductive Out | inventory (op : Inventory.Op) | payment (op : Payment.Op)` を書き、`System` に「構築子 → 呼び先」の対応を渡す。Lean としては素直だが、対応の書き間違いを検出する仕組みが要る

**(3) `System` から `observe` を消す (F7)**。`sources` だけを書く:
```lean
@[api_system]
def shop : System where
  caller := Order.service
  Obs := Obs
  sources := [("orders", .caller "list"), ("holds", .callee "inventory" "holds"),
              ("ledger", .callee "payment" "ledger")]
  invariants := [inv "K1 settledIsConsistent" ..., ...]
```

**(4) 呼び先の Table を指す `Ref` (F6)**: 書き方は今と同じ `Ref Inventory.Item`。決まり 2 の「1 つの状態で同じ `α` の Table は 1 つ」を「1 つの System で 1 つ」に広げる。

## 3. 節目と確かめ方
Phase 1 と同じく、**穴の検出率** (Lean、50 シードのうち反例が見つかった数、100 / 1000 / 10000 件) と **バグの検出率** (Go、`X_BUG=<名前>` でシード 1〜20、100 / 1000 ケース、`go test -c` の実行ファイルで) で確かめる。比べる相手の手書きの見本は無いので、次の 3 つで代える:
- 直した版で誤検知 0 (Lean 10000 件、Go 1000 ケース)
- 素朴な生成器 (状態を見ずにメッセージや `Ref` を選ぶ) との比較で、仕様から作った生成器の効き目を示す
- 縮めた反例を読んで、穴の筋書きどおりの最短に近い列になっているか

| 節目 | 中身 | 確かめること |
|---|---|---|
| P1 | 在庫を単体で (F3 の Lean 側・F4・F5・F9) | 在庫の仕様が書け、`derive_hunt_gens` / `#hunt` / 差分テストが通る。Go の在庫のバグ 2 種を 20/20。在庫だけで開けられる穴 (H2 の在庫側だけ開けて `release` を 2 回呼ぶ) を 1000 件で 50/50 |
| P2 | 呼び先 2 つの合成 (Lean 側、F1・F2・F7) | 注文 + 在庫 + 決済の `System` を `#hunt` にかけ、H1〜H3 を 1000 件で 50/50。直した版は 10000 件で 0。Phase 1 の shop を新しい書き方に移して、Phase 1 の (a)(b)(c) の表が変わらない |
| P3 | 呼び先 2 つの合成 (Go 側、F1・F3・F6) | 注文の Go のテストが、在庫と決済のモデル (故障の層つき) + K1〜K4 で注文のバグ 4 種を 1000 ケースで 20/20。直した実装は 1000 ケースで 0 |
| P4 | 名前の Go 化と後始末 (F8)、レポート | Phase 1 の全部の表 (予約 4 種・決済 2 種・shop の予約 4 種、穴 H1〜H3・(a)(b)(c)) が回帰していない。docs/phase2-report.md に結果・見つけた生成器の穴・残した制約を書く |

各節目で `/code-review high --fix` をかけてから commit し、`task-report.sh` で報告する。節目ごとに止まって OK を待つかは Q4。

## 4. 見積もり
人間 1 人 + LLM 支援の人日 (Phase 1 と同じ基準)。

| 節目 | 中身 | 人日 |
|---|---|---|
| P1 | 在庫の仕様、値の中の `Ref` を辿る共通処理 (Go・Lean・縮め)、config の行の id、Go の実装とバグ | 3〜5 |
| P2 | `CallingService`、呼び先のリスト (型の扱いが一番の難所)、`sources` から `Obs`、合成の生成器・縮め、注文の仕様と穴、shop の書き直し | 4〜6 |
| P3 | codegen (呼び先ごとの Client・アダプタ・故障の層・config)、サービスをまたぐ `Refs`、注文の Go の実装とバグ | 3〜5 |
| P4 | 名前の Go 化、回帰、レポート | 1〜2 |
| **合計** | | **11〜18 人日** |

LLM の壁時計: Phase 1 は見積もり 18.5〜29.5 人日に対し約 1 時間 20 分 (レビュー込み)。Phase 2 は P2 の型の扱い (`Service` が `Type 1` で、呼び先のリストを異なる型の集まりとして扱う) で試行錯誤が増えると見て、**2〜4 時間** (レビュー 4 回 + 検出率の計測を含む)。

## 5. 人間に聞きたいこと
- **Q1. 呼び先 2 つのとき、送る要求 (`Out`) はライブラリが作る (案 A) か、利用者が inductive を書く (案 B) か。** 推奨は案 A (書き間違いが起きない。呼び先を足すとき利用者の型を直さなくてよい)。P2 で案 A の型が重すぎたら、報告してから案 B に切り替えてよいか
- **Q2. `System` から `observe` を消して `sources` だけにしてよいか (F7)。** 推奨は「消す」。Lean の穴探しで `Obs` を作るのも読む操作経由になり、ghost の値を `Obs` に入れられなくなる (今の決まりでも Go が集められない値は `Obs` に置けないので、実害は無い見込み)
- **Q3. 決済は Phase 1 の例 2 (`Examples/Payment.lean`) をそのまま使ってよいか。** 推奨は「そのまま」。新しいのは在庫と注文に絞り、決済は回帰の確認も兼ねる
- **Q4. 節目ごとに止まって OK を待つか、P1〜P4 を続けて進めて節目ごとに報告だけするか。** 推奨は「続けて進め、報告だけ」(Phase 1 と同じ)。P2 で Q1 の案を切り替えるときだけ止まる
- **Q5. 「直す」の一覧 (F1〜F9) と「残す」の一覧の分け方でよいか。** 特に、HTTP の境界と l の Go 側を今回も残すこと
