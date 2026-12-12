# Phase 0 レポート

docs/design.md の「最小実験の計画 > Phase 0」の結果。2026-12-12 実施。作業は Claude (Opus 5.5) が行った。時間はすべて **LLM が書いた場合の壁時計** で、人間が書く場合の目安にはならない (特に証明)。

## 環境
- mise.toml に `"github:leanprover/elan" = "latest"` (elan 4.5.0)。mise はこの tool で `elan-init` しか入れないので、`elan-init -y --no-modify-path --default-toolchain none` で `~/.elan/bin` に展開し、mise.toml の `[env] _.path` で PATH に足した
  - 注意: 引数なしの `mise install` や `mise exec` は、グローバル設定の node を (NixOS では) ソースからビルドし始める。`mise install github:leanprover/elan` のように tool を指定する
  - Claude Code のサンドボックス内では elan / lake の DNS 解決が失敗することがあった
- Lean v4.36.0 (`lean/lean-toolchain`)、Plausible v4.36.0 (`lean/lakefile.toml`)。Mathlib は使っていない

## ファイル
| パス | 内容 |
|---|---|
| `lean/Reservation/Types.lean` | エンティティ (`Capacity`, `Seats`)、`Status`、`State`、`Op`、`Response`、不変条件 I1〜I4、両方の仕様で共通の `create` / `get` |
| `lean/HoleHunt/Holey.lean` | 穴を仕込んだ最初の版。穴 H1〜H3 は `Holes` のフラグで個別に開け閉めできる |
| `lean/Reservation/Spec.lean` | 穴を直した版 |
| `lean/Reservation/Proofs.lean` | 直した版が不変条件を保つ証明 |
| `lean/HoleHunt/` | 穴探し (Plausible・全列挙)。`decide` 系の計測に使ったコードは残していない。`Plausible*.lean` は反例が出ると error になるデモなので、`lake env lean HoleHunt/Plausible3.lean` のように個別に実行する |
| `lean/HoleHuntMain.lean` | 検出率の表を出す実行ファイル (`lake build holehunt && .lake/build/bin/holehunt`) |

## 手順 1: 仕様

操作は `create(seats)` / `confirm(id)` / `cancel(id)` / `refund(id)` / `get(id)`。エラーは `invalidInput | notFound | soldOut | invalidTransition`。エラーのときは状態を変えない。

直した版の状態遷移:
```
pending --confirm--> confirmed --refund--> refunded
   |
   +----cancel-----> cancelled
```

不変条件:
| # | 名前 | 内容 | 種類 |
|---|---|---|---|
| E1 | `Capacity` | 0 ≤ 定員 ≤ 1000 | エンティティ (入力の検証) |
| E2 | `Seats` | 1 ≤ 席数 ≤ 10 | エンティティ (入力の検証) |
| I1 | `seatsWithinCapacity` | 確定済みの席数の合計 ≤ 定員 | 状態全体 (集約) |
| I2 | `refundOnlyPaid` | 予約ごとに 返金回数 ≤ 支払い回数 | 状態 (予約ごと) |
| I3 | `refundAtMostOnce` | 予約ごとに 返金回数 ≤ 1 | 状態 (予約ごと) |
| I4 | `cancelledNeverPaid` | 取消済みなら支払い 0 回 | 状態 (予約ごと) |

書いていて決めたこと:
- 「返金は 1 回だけ」「支払い済みだけ返金」をそのまま命題にするため、予約に `payments` / `refunds` の回数を持たせた。状態遷移だけだと「お金がいくら動いたか」が状態に残らず、二重返金を不変条件で書けない。**お金の不変条件には、履歴 (台帳) を状態に持たせる設計が要る**。DSL の書き方の指針として残すべき
- id はリストの位置にした (`create` が末尾に足す)。`List.set` / `getElem?` の補題がそのまま使え、証明が楽になる。Go 側でも連番にすれば JSON で一致させやすい
- 数は `Nat` にした。E1・E2 の上限があるので、合計は 1000 × … を超えない。Go への変換で固定幅にするときは、この上限から幅を決められる

## 手順 2: 穴探し

### 仕込んだ穴
どれも単独なら「ありそう」なルール。
- **H1** 確定済みも取り消せて、支払い済みを取り消すと返金する
- **H2** 取消済みも返金できる (「取り消したものは返金」)
- **H3** 返金済みを「復活」として再確定できる。席は一度押さえたので、定員チェックと再支払いをしない

### 方法ごとの結果
| 方法 | 見つかったか | 時間 | 手間 |
|---|---|---|---|
| `#eval` で手書きのシナリオ | 見つかる (H1+H2 で二重返金、I2・I3 違反) | 即時 | 穴を疑っていないと書けない。探す道具ではない |
| `#eval` で全列挙 (長さ ≤ 6、席 {1,2}、id {0,1}、定員 {0,1,2}) | 全部の穴で最短の反例が出る。H3 だけなら 5 操作の二重返金 | ファイル全体 (3 つの仕様で長さ 6 まで) で約 5 秒 | 列挙の関数 15 行。定義域を小さく選ぶ判断が要る |
| `decide` (同じ全列挙を命題にする) | 「偽」とだけ出る。**どの操作列かは出ない** | 穴ありは長さ 3 で 0.3 秒 | 直した版は長さ 3 でも `maxRecDepth` で失敗 |
| `decide +kernel` | 直した版で長さ 4 まで成功 | 長さ 4 で 3.4 秒・1.6GB、長さ 5 で 31 秒・8GB | 実用的なのは長さ 4 まで |
| `native_decide` | 直した版で長さ 7 まで成功 | 長さ 6 で 3.5 秒、長さ 7 で約 31 秒 | コンパイラを信頼する (カーネルの検査ではない) |
| Plausible (素朴な生成器) | 一部だけ。下の表 | 100 件で 2ms、10000 件で 200ms | `deriving Arbitrary` だけで済む |
| Plausible (定義域に合わせた生成器) | **全部見つかる**。下の表 | 100 件で 0〜2ms | 生成器 30 行 |
| 証明 | 直した版で成功 (下) | 約 30 秒、ビルド 6 回 (LLM) | 補題 4 個、約 160 行 |

### Plausible の検出率
50 シードで何回反例が見つかったか (括弧内は 1 シードあたりの ms)。naive は `deriving Arbitrary` の生成器 (引数は任意の `Nat`)、tuned は席数 0〜11・id 0〜3・定員 0〜20 に絞った生成器。

| 開いている穴 | 不変条件 | naive 100 | naive 1000 | naive 10000 | tuned 100 | tuned 1000 |
|---|---|---|---|---|---|---|
| H1+H2+H3 | I1 | 0 (2) | 0 (23) | 5 (206) | 50 (1) | 50 (2) |
| H1+H2+H3 | I2 | 12 (1) | 48 (7) | 50 (4) | 50 (0) | 50 (0) |
| H1+H2+H3 | I3 | 0 (2) | 1 (22) | 26 (151) | 50 (0) | 50 (1) |
| H1+H2+H3 | I4 | 5 (2) | 41 (8) | 50 (8) | 50 (0) | 50 (0) |
| H1 のみ | I4 | 5 (2) | 41 (8) | 50 (8) | 50 (0) | 50 (0) |
| H2 のみ | I2 | 12 (1) | 48 (7) | 50 (4) | 50 (0) | 50 (0) |
| H3 のみ | I1 | 0 (2) | 0 (23) | 0 (229) | 42 (1) | 50 (5) |
| H3 のみ | I2 | 0 (2) | 0 (23) | 0 (228) | 50 (1) | 50 (3) |
| H3 のみ | I3 | 0 (2) | 0 (22) | 0 (228) | 50 (1) | 50 (3) |
| 直した版 | I1〜I4 | 0 | 0 | 0 | 0 | 0 |

(表にない組み合わせは、すべての設定で 0。たとえば H1 だけなら I1〜I3 は壊れない)

読み取れること:
- **素朴な生成器では、深い穴 (H3) は 10000 件でも見つからない**。任意の `Nat` を引数にすると、`create` はほとんど入力エラーになり、id も既存の予約にほとんど当たらない
- **定義域に合わせると 100 件 (数 ms) で全部見つかる**。必要な情報は (a) 入力の制約 (E2 の 1..10)、(b) id は既存の予約から選ぶ、(c) 定員は小さく、の 3 つ。(a) はエンティティの不変条件から、(b) は「この引数は既存のエンティティの参照」という印から、機械的に作れる。**生成器を自動で作るには、DSL に「参照」の概念が要る**
- H3 だけでも二重返金 (I2・I3) が起きる: `confirm → refund → confirm (復活) → refund`。仕込んだときは定員超過のための穴のつもりだったので、意図していない壊れ方まで見つかったことになる
- 穴は連鎖する。H1+H2+H3 で I1 が壊れる最短の例は、定員 0 で `create 1, cancel 0, refund 0 (H2), confirm 0 (H3)` の 4 操作で、H2 と H3 の組み合わせ。仕込んだ側が想定していなかった経路

### Plausible の使い勝手で気づいたこと
- `∀ (cap : Nat) (ops : List Op), ...` と量化子を入れ子にすると、縮め (shrink) が安定しない。外側の `cap` を縮めるたびに内側の `ops` が作り直されるので、縮め 0 回で 28 操作の反例が出ることもあった。**定員と操作列を 1 つの `Scenario` 型にまとめると安定し**、4 回試して 4 回とも 3〜5 操作まで縮んだ。生成器を作るなら、シナリオ (初期状態 + 操作列) を 1 つの値として生成すべき
- 縮めても完全に最小にはならない。前の `create` を消すと後ろの id がずれて反例でなくなるので、`create, create, confirm 1, cancel 1` のような形で止まる。id を「何番目の create か」で表す (相対参照) と縮めやすくなるはず
- `deriving Arbitrary` があるので、生成器の土台はすぐ作れる。`Testable.checkIO` に渡す命題は、量化子を `NamedBinder` で包まないと instance が見つからない (タクティク `plausible` は自動で包む)
- 反例は `issue: false does not hold` としか出ない。どの不変条件が壊れたかは、反例を `#eval` で `violations` にかけて調べる必要がある。不変条件ごとに命題を分けるか、Bool ではなく `Inv s` を直接書く工夫が要る

### 証明
`Spec.run_preserves : Inv (run Spec.step (State.init c) ops)` を証明した (`sorry` なし、公理は propext / Classical.choice / Quot.sound だけ)。
- **`Inv` そのままでは帰納法が回らない**。確定済みを返金したあと `refunds ≤ payments` が成り立つには「確定済みなら支払い 1 回・返金 0 回」を知っている必要がある。そこで、状態ごとに支払い・返金の回数を決める `Consistent` と「id = リストの位置」を足した強い不変条件 `SInv` を作り、`SInv → Inv` を示した。**利用者は「保ちたい性質」より強い不変条件を自分で見つける必要がある**。ここが証明の一番の負担
- 補題は 4 個: 合計と `List.set` の関係 (`confirmedSeats_set`)、末尾追加 (`confirmedSeats_append`)、`setRes` の共通部分、初期状態。Mathlib なしで core の `List` の補題と `omega` で足りた
- 詰まったところ: `Except` の do 記法を展開するのに `simp only [bind, Except.bind]` と `split` を繰り返す必要があった (操作ごとにほぼ同じ 15 行)。DSL で操作を書く形を決めておけば、この部分はタクティクにまとめられる
- 穴あり版の証明は試していない (反例があるので通らない)。同じ道筋なら、取消のところで `Consistent` が保てず止まるはず (確定済みを取り消すと「取消済みで支払い 1 回」になる)。証明が止まっても反例 (操作列) は出てこないので、Plausible で先に見つけるほうが速い
