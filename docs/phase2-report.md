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
