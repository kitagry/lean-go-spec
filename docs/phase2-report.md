# Phase 2 レポート (3 サービス: 注文 → 在庫の引当 + 決済)

docs/phase2-plan.md (2026-12-12 承認) を実装した記録。節目 P1〜P4 ごとに追記する。作業は Claude (Opus 5.5)。時間は LLM の壁時計。

## 動かし方
Phase 1 (docs/phase1-report.md) と同じ。足したもの:
```
cd lean && lake build inventory-hunt && .lake/build/bin/inventory-hunt   # 在庫の穴探しの表
```
- バグの検出率は Phase 1 と同じく、`go test -c` で作った実行ファイルを `-rapid.seed=1..20` で回して取った (`X_BUG=<名前>`)

## P1: 在庫を単体で (F3 の Lean 側・F4・F5・F9)

### 作ったもの
- `lean/Examples/Inventory.lean` (約 200 行): 在庫の仕様。品目は config (`List Stock`) で最初から作られる。`reserve key lines` は全部の明細を引き当てるか、何も引き当てないか。キーごとに 1 回で、2 回目は最初の結果を返す。`release key` は引当を戻す。reserve より先に release が届いたらキーを無効にし (`voided`)、遅れて来た reserve は何も引き当てない (決済の `refund` と同じ形)。引当は台帳 (`Table Hold`) で、行を消さない
  - 不変条件: V1 `stockConserved` (品目ごとに「残り + 引き当て中の数量 = 初期在庫」)、V2 `keysUnique`
  - 穴: H2 の在庫側 (`releaseTwice`: 解放済みの引当をもう一度戻す)
- `go/examples/inventory/`: 生成物と、手書きの実装 (`memory.go`)、バグ 2 種
- `lean/Examples/InventoryHunt.lean` (`inventory-hunt`)、`lean/LeanGoSpecTest/Inventory.lean` (参照モデルの振る舞いと穴探しの `#guard`)

### 生成器の直し
| # | 直したこと | どこ |
|---|---|---|
| F5 | **config で最初からある行の id を、Go のテストが知る**。`Service` に `tables : State → List (String × Nat)` を足した。既定値はタクティク `table_counts` が `State` の `Table α` のフィールドから作るので、利用者は書かない。参照モデルは `$reset` の返事で `{"Examples.Inventory.Item":2,...}` を返し、Go のテストは `refs.SeenCounts(m.Reset(...))` で覚える | `Core.lean`, `Serve.lean`, `lgs/model.go` |
| F5 | **返り値の中の id を全部覚える**。`refs.SeenIn(got)` が値を reflect で辿り、生成した id の型 (`ItemID` など、テストの `refTables` に並べる) の値を全部覚える。view・list・structure・エンティティの非公開フィールドの中も見る。Phase 1 は返り値がちょうど `Ref α` の操作からしか覚えなかった | `lgs/refs.go`, `Gen/Test.lean` |
| F4 | **値の中の `Ref` を引く**。生成器の形を `draw<T>(t, refs, label) (T, any, bool)` にそろえ、`List` は `lgs.DrawList`、`Option` は `lgs.DrawOption`、`Ref` は `lgs.DrawRef` で、どの深さでも同じ式を組み立てる (`drawExpr`)。structure の中の `Ref` を codegen のエラーにしていたのをやめた。config も同じ式で引くので、`List Stock` のような config も生成できる | `Gen/Test.lean`, `lgs/refs.go` |
| F9 | **config の生成が毎回失敗したら失敗にする**。`huntSeedN` が引けたシナリオの数も返す。`#hunt` は 0 件なら「config の生成器が規則を一度も満たさなかった」とエラーにする (Phase 1 は「破れなかった」と出ていた) | `Hunt.lean` |

- Lean 側の穴探しは、Phase 1 のままで `List Line` (structure の中の `Ref`) の生成器と縮めが作れた (`derive_hunt_gens` の `mapRefs` が structure と `List` を辿る)
- Fixture に `pick (ids : List (Ref Item)) (one : Option (Ref Item))` を足し、`List` / `Option` の中の `Ref` の生成器が Go でコンパイルでき、差分テストが通ることを確かめた
- 呼ぶ側のアダプタ (`<pkg>test.Model.Reset`) も行数を返すようにした (P3 で呼び先の config の行を呼ぶ側の生成器に渡すため)

### 検出率
Lean (50 シードのうち反例が見つかった数、括弧内は 1 シードあたりの ms):

| 穴 | 不変条件 | 100 | 1000 | 10000 |
|---|---|---|---|---|
| H2 (在庫側) | V1 stockConserved | 35 (3) | 50 (2) | 50 (7) |
| 直した版 | V1, V2 | 0 (1) | 0 (16) | 0 (159) |

縮めた反例は 3 操作 (筋書きどおりの最短):
```
V1 stockConserved breaks after 3 operation(s)
  config: [0,3]
  reserve key={"attempt":0,"order":0} lines=[{"qty":3,"sku":1}]
  release key={"attempt":0,"order":0}
  release key={"attempt":0,"order":0}
```
config は Phase 1 と同じく縮めない (`[0,3]` の 0 の品目は要らない)。

Go (`INVENTORY_BUG=<名前>`、シード 1〜20):

| バグ | 100 ケース | 1000 ケース |
|---|---|---|
| `partialReserve` (足りない明細があっても、前の明細を引き当てたままにする) | 20/20 | 20/20 |
| `releaseTwice` (解放済みの引当をもう一度戻す) | 20/20 | 20/20 |
| バグなし | 0/20 | 0/20 |

- 縮めた反例の例 (`partialReserve`): config `[0,1]`、`reserve` (品目 1 を 1 個と品目 0 を 1 個)、`item 1` → モデルは残り 1、実装は 0
- 比べるために `SeenCounts` を外した版 (config の行を覚えない、Phase 1 の形) でも、2 種とも 100 ケースで 20/20 だった。存在しない id として 0 が引かれ、`item 0` の view の id を `SeenIn` が覚えて広がるため。config の行を覚える効き目は、このバグでは数字に出なかった

### 回帰
Phase 1 の表は全部同じ数字: 予約の穴 H1〜H3 (reservation-hunt の表がそのまま)、予約のバグ 4 種・決済のバグ 2 種 (100 ケースで 20/20)、shop の予約のバグ 4 種 (1000 ケースで 20/20)、バグなしは 0/20。

### コードレビュー (`/code-review high --fix`) で直したもの
- `#hunt` の展開が `#eval IO.println (← ...)` で、`do` が無く elaborate できなかった (どのテストも `#hunt` を使っていなかったので build が通っていた)。`LeanGoSpecTest/Inventory.lean` に `#hunt` の出力を `#guard_msgs` で確かめるテストを足した
- `go/.gitignore` の `testdata/rapid/` が `go/testdata/rapid` にしか効かず、バグの検出率を測ったときの rapid の `.fail` ファイルが commit に入りかけた。`**/testdata/rapid/` にした
- 在庫の実装が、呼び出し元の `lines` のスライスをそのまま台帳に入れていた

### 残した制約
- `table_counts` は、状態が structure で、`Table α` がその直接のフィールドのときだけ数える。`extends` や入れ子の状態だと黙って 0 行になる (Go の生成器は id 0 しか引かなくなる)
- `SeenIn` は返り値の中の id を全部覚えるので、存在しない行の id をそのまま返す操作があると、存在する行の数を多く見積もる (今の例には無い)
- `#hunt svc cases n` の `cases` は、`svc cases n` を関数適用と読まれて効かない (Phase 1 から)
- config は縮めない (Phase 1 と同じ)
- 決まり 4 の警告 (読む操作が無い Table) は、引数にちょうど `Ref α` がある操作しか見ない。`List (Ref α)` だけで指される Table は警告の対象外 (誤った警告も出ない)
- `SeenIn` は id の型を reflect の型で見分ける。呼び先の id の型 (`payment.XID`) は `refTables` に入れていない (P3 でサービスをまたぐ id を扱うときに足す)

## P2: 呼び先 2 つの合成 (Lean 側、F1・F2・F7)

### 作ったもの
- `lean/LeanGoSpec/System.lean` を書き直した
  - **F2 呼ぶ側を 1 つの宣言で書く**: `CallingService` (`Service` のフィールドに加えて `callees` / `send` / `links` / `restart`)。`Service` は `CallingService.toService` が `step := dropSends send` で作るので、利用者は `dropSends` を書かず、`step` と `send` は食い違えない。Phase 1 の `Calls` は無くなった
  - **F1 呼び先のリスト (Q1 の案 A)**: 呼ぶ側は呼び先を API (`Sig` = `Op` / `Resp` / `Error`) の並びで宣言する (`callees := [Inventory.service.sig, Payment.service.sig]`)。送る要求の型 `Out callees` はライブラリが作る (呼び先ごとの和型)。値は `Out.to Inventory.service (.reserve k ls)` で作る。返事は呼び先ごとに型の付いた `Link` (`onReply` / `onTimeout`) で受けるので、利用者は `Out` を場合分けしない。`System.callees` は実装 (`Service`) の並びで、型が `Sig` で一致すれば穴を開けた版 (`Inventory.withHoles h`) も入る
  - **F7 `observe` を消した (Q2)**: `Obs` は `sources` だけから作る。Lean は `sources` の読む操作を JSON の形で組み立て、モデルの状態に対して実行し、答えの JSON から `Api Obs` で `Obs` を decode する。Go のテストと同じ道を通るので、集めるものが食い違わない。`Source` は `caller op` (引数なし) / `callerEach op arg` (行ごと) / `callee name op` (呼び先を名前で指す) の 3 種。`sources` から `Obs` が作れないと、擬似的な不変条件 `sources` が破れる
- `lean/LeanGoSpec/HuntSystem.lean`: `system_gens% sys` が、呼ぶ側の操作と、呼ぶ側と全部の呼び先の config の生成器を、`derive_hunt_gens` が作った instance から組む (呼び先の config の型は `Callees.Configs` を簡約してから探す)
- `lean/Examples/Order.lean` (約 230 行): 注文。`place` で引当と課金を同時に送り、片方が失敗したら成功したほうを補償する。脚 (`stock` / `pay`) ごとに `pending / done / rejected / undoing / undone`。`resume` で結果が分からない呼び出しを同じキーで送り直す
- `lean/Examples/Store.lean` (約 100 行): `Obs` (注文の `list`、在庫の `items` と `holds`、決済の `ledger`)、K1〜K4、穴 H1〜H3、`@[api_system] store`。在庫に全品目を読む `items` を足した (K3 を `Obs` の上で書くため)
- `lean/Examples/StoreHunt.lean` (`store-hunt [--naive]`): 検出率の表と縮めた反例
- Phase 1 の shop を新しい書き方に移した。仕様の変更は、`Calls` を `CallingService` に、`observe` を消して `sources` に呼び先の名前を足したところだけ

### 検出率
50 シードのうち反例が見つかった数 (括弧内は 1 シードあたりの ms)。比べる相手の手書きの見本は無いので、状態を見ずにメッセージを選ぶ素朴な生成器 (call id を `0..5`、方向を半々で選ぶ。重みは同じ) と比べた (`store-hunt --naive`)。

| 穴 | 不変条件 | 仕様から作った生成器 100 / 1000 / 10000 | 素朴な生成器 100 / 1000 / 10000 |
|---|---|---|---|
| H1 片方だけ成功 | K1 settledIsConsistent | 50 (8) / 50 (3) / 50 (5) | 50 / 50 / 50 |
| H1 | K4 noOrphan | 50 / 50 / 50 | 50 / 50 / 50 |
| H2 補償が二重に走る | K3 stockConserved | **4 (30) / 41 (339) / 50 (458)** | 0 / 0 / 0 |
| H2 | V1 stockConserved (在庫自身の不変条件) | 4 / 41 / 50 | 0 / 0 / 0 |
| H3 タイムアウトを失敗とみなす | K1 settledIsConsistent | 50 (28) / 50 (8) / 50 (13) | 34 / 50 / 50 |
| H3 | K4 noOrphan | 50 / 50 / 50 | 34 / 50 / 50 |
| H1+H2+H3 | K1 | 50 / 50 / 50 | 50 / 50 / 50 |
| H1+H2+H3 | K3 | 17 / 49 / 50 | 0 / 0 / 10 |
| 直した版 | K1〜K4、V1、V2、P1、sources | 0 (12) / 0 (128) / 0 (1288) | 0 / 0 / 0 |

- **H2 は 1000 件で 41/50 で、計画の確かめ方 (1000 件で 50/50) に届かなかった**。10000 件では 50/50。H2 は「品目が足りる注文を置く → 4 通が届いて確定 → 取消 → release が 2 回届く (重複か、タイムアウトの再送)」の 9 イベントが要り、ほかの穴より深い。素朴な生成器は 10000 件でも 0 なので、状態から送信中のメッセージを選ぶ効き目はここで一番大きい
- 深さを下げる候補 (今回はやっていない): Lean の生成器は `Ref` を状態を見ずに `0..3` から選ぶ (決まり 1)。config で品目が 0〜2 個のときは、明細の多くが存在しない品目を指して `notFound` で引当が失敗する。config で作られた行の数を生成器が知れば、確定まで届く注文が増えるはず (Go 側は F5 で知るようにした)
- H1 は浅い (存在しない品目で引当が失敗し、課金だけ通る、4 イベント)。素朴な生成器でも見つかる
- 直した版で誤検知 0 (10000 件)。`sources` から `Obs` が作れないときの擬似不変条件 `sources` も破れない

縮めた反例 (`store-hunt`):
```
H1: K1 settledIsConsistent breaks after 4 operation(s)
  config: [null,[[],[null,null]]]
  place amount=13 lines=[{"qty":3,"sku":1},{"qty":2,"sku":0}]
  deliver call=1 dir="req"          課金が通る
  deliver call=0 dir="req"          品目が無いので引当は notFound
  deliver call=0 dir="resp"         注文はすぐ failed (課金の返事を待たない)

H2: V1 stockConserved breaks after 9 operation(s)
  config: [null,[[1,2],[null,null]]]
  place amount=9 lines=[{"qty":1,"sku":0}]
  deliver call=0 dir="req"; deliver call=0 dir="resp"; deliver call=1 dir="req"; deliver call=1 dir="resp"
  cancel id=0
  dup call=2 dir="req"              release が重複して届く
  deliver call=2 dir="req"; deliver call=2 dir="req"

H3: K1 settledIsConsistent breaks after 5 operation(s)
  config: [null,[[2],[null,null]]]
  place amount=4 lines=[{"qty":3,"sku":0},{"qty":3,"sku":3}]
  deliver call=0 dir="req"          引当は在庫不足で rejected
  timeout call=1                    課金のタイムアウトを rejected とみなし、注文は failed
  deliver call=1 dir="req"          遅れて課金が通る
  deliver call=0 dir="resp"
```
- 3 つとも筋書きどおりの形で、余分なイベントは無い
- H2 は計画で「在庫と注文の両方の仕様にまたがる穴」としたが、実際には注文の側に穴は要らなかった。ネットワークが release を重複させれば、直した注文でも 2 回届く。冪等でない在庫の release は、呼ぶ側がどう書いても壊れる (P1 の単体の穴探しでも見つかっている)。単体では「release を同じキーで 2 回呼ぶ」が、合成では「取消 + 重複」が筋書きになる

### Phase 1 の shop の回帰
新しい書き方 (`CallingService`・`sources`) に移した shop の表は、検出率が Phase 1 と全部同じ数字で、縮めた反例も同じだった。

| 穴 | 不変条件 | Phase 1 100 / 1000 / 10000 | Phase 2 100 / 1000 / 10000 |
|---|---|---|---|
| (a) | J1 | 50 (2) / 50 (1) / 50 (3) | 50 (23) / 50 (12) / 50 (14) |
| (a) | J2 | 49 (13) / 50 (8) / 50 (15) | 49 (118) / 50 (57) / 50 (71) |
| (b) | J1 | 49 (6) / 50 (4) / 50 (8) | 49 (53) / 50 (34) / 50 (38) |
| (b) | J2 | 50 (1) / 50 (0) / 50 (1) | 50 (11) / 50 (4) / 50 (7) |
| (c) | J2 | 23 (7) / 50 (8) / 50 (13) | 23 (59) / 50 (63) / 50 (58) |
| 直した版 | J1〜J3 | 0 / 0 / 0 | 0 (9) / 0 (95) / 0 (946) |

- **1 シードの時間が 5〜10 倍になった**。`Obs` を Lean の関数 (`observe`) で直接作っていたのを、`sources` の読む操作を JSON で組み立てて実行し、答えを decode する形にしたため (F7 の代償)。最初は不変条件ごとに `Obs` を作り直していた。1 歩に 1 回だけ作って `World` に持たせ、直した版の時間を 1/3 にした (10000 件で 1 シード 2953 ms → 946 ms)。表全体は 1 分半 (Phase 1 は数秒)
- 速くするなら、`sources` の読む操作を JSON を通さずに呼ぶ (読む操作の構築子を elaborate 時に作る) 形が候補

### コードレビュー (`/code-review high --fix`) で直したもの
- `callerEach` が読む行の上限 (1000) に達したとき、黙って 1000 行の `Obs` を作っていた。上限に達したら `sources` の擬似不変条件が破れるようにした
- 呼ぶ側の読む操作と呼び先の読む操作で、decode → step → encode の同じコードが 2 か所にあった。`Service.query` にまとめた
- 呼ぶ側のテストの `refTables` に呼び先の id の型 (`inventory.ItemID`) を入れていたので、注文の view が存在しない品目の id をそのまま返すと、存在する品目の数を多く数えた (数えるたびに存在しない品目を指す明細が増えていく)。呼び先の行は呼び先のモデルの reset の返事から覚えることにして、`refTables` から外した。P1 で残した制約 (存在しない id をそのまま返す操作) が、3 サービスの題材で実際に起きた
- `--callee <name>=<dir>/` (末尾の `/`) でパッケージ名が取れなかった。同じ名前の `--callee` を 2 回渡すと黙って片方を使っていた。前者は直し、後者はエラーにした
- 呼び先のパッケージを import するかを `<pkg>.` の部分一致で決めていた (`payment.` が `ment` というパッケージに当たる)。直前が識別子の文字でないときだけにした

### 残した制約
- `callerEach` の読み方が Lean と Go で違う。Lean は「操作がエラーを返す最初の id まで」、Go は「テストが見た id の数だけ」読み、途中でエラーが返るとテストを止める。行の途中で読む操作がエラーを返す仕様だと、Lean の穴探しは通り Go のテストは落ちる (今の例は全部の行が読める)
- `Obs` を作るのは 1 歩ごとで、調べる不変条件が `Obs` を使わない場合も作る
- 送る要求の型 `Out` は呼び先ごとの和型なので、反例の表示や Go 側には出てこない。反例は呼び出しを call id で示す (Phase 1 と同じ)

## P3: 呼び先 2 つの合成 (Go 側、F1・F3・F6)

### 作ったもの
- codegen (P2 の commit に入っている): `lake exe lean-go-spec gen Examples.Store --out ... --go-package order --callee inventory=<dir> --callee payment=<dir>`。呼び先ごとに `<Dep>Client` の別名、モデル (`<pkg>test.Start`)、故障の層 (`<pkg>test.Faulty`) をつなぐ。故障の層は 1 つの `lgs.Net` を共有する (`deliverHeld` はどちらの呼び先の遅れた要求も流す)
  - **F3 呼び先の config**: 呼び先の config (在庫の `[]inventory.Stock`) を呼ぶ側のテストが rapid で引き、呼び先のモデルの `Reset` に渡す。生成器は呼ぶ側のテストに呼び先の型の名前で作る (`drawinventoryStock`)
  - **F6 サービスをまたぐ `Ref`**: 呼び先のモデルの `Reset` が返す行数 (`Examples.Inventory.Item: n`) を `refs` に入れるので、注文の `place` の明細 (`inventory.Line` の `sku`) は在庫に実在する品目と、存在しない品目 1 つから引かれる
  - 利用者が書くのは `newTestHandler(inventory InventoryClient, payment PaymentClient) Handler` の 1 行
- `go/examples/store/order/`: 生成物 (`types_gen.go` 105 行、`api_gen.go` 32 行、`system_gen_test.go` 159 行) と、手書きの実装 (`memory.go` 約 240 行)、バグ 4 種
  - 実装は同期: `Place` は引当と課金を順に呼び、タイムアウトしたら同じキーで送り直し (1 回の呼び出しで 3 回まで送る)、それでも分からなければ脚を `pending` のまま返す。`Resume` で送り直す。補償 (release / refund) も同じ

### 検出率
`ORDER_BUG=<名前>`、シード 1〜20。バグなしは 100・1000 ケースとも 0/20。

| バグ | 100 ケース | 1000 ケース | 縮めた反例 |
|---|---|---|---|
| `noRefundOnStockOut` (引当が失敗したら、課金を返さずにすぐ failed、H1 相当) | 20/20 | 20/20 | 品目なしの config で `place` (存在しない品目) → K1・K4 |
| `newKeyPerRetry` (タイムアウトの再送で新しいキー) | 20/20 | 20/20 | `place` [課金が適用後に消える] → K1・K2 |
| `timeoutIsFailure` (課金のタイムアウトを rejected とみなす、H3 相当) | 20/20 | 20/20 | `place` [課金が適用前に 2 回、適用後に 1 回消える] → K1・K4 |
| `cancelOnlyStock` (取消で在庫だけ戻し、返金しない) | 20/20 | 20/20 | `place; cancel 0` → K1・K4 |

- 最初は `cancelOnlyStock` を補償の共通の関数に入れていて、取消でなく「失敗したときの補償」で見つかっていた。取消のときだけに絞って測り直した (上の数字)
- 縮めた反例の多くは、在庫の config を空にし、存在しない品目で引当を失敗させる。在庫が足りないより短いため。F6 (在庫に実在する品目を引く) が要るバグは、この 4 種には無かった
- Phase 1 の shop の予約のバグ 4 種は、新しい codegen でも 1000 ケースで 20/20、バグなしは 0/20

### コードレビュー (`/code-review high --fix`)
正しさのバグは無かった。直したのは実装の書き方 4 件: 呼び出しごとにその呼び先のエラー型だけを「答え」とみなす (在庫の呼び出しが決済のエラーを受けない)、id の範囲の確かめを `uint64` で行う、名前付きの返り値の影を消す、フィールド名 `os` を `orders` に。直した後も検出率は同じ (4 種とも 100・1000 ケースで 20/20、バグなしは 0/20)。
