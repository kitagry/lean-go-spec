# Phase 1 レポート (生成器の MVP)

docs/dsl.md の設計 (2026-12-12 承認) を実装した記録。節目 M1〜M7 ごとに追記する。作業は Claude (Opus 5.5)。時間は LLM の壁時計。

## 動かし方
```
cd lean && lake build                    # ライブラリ・例・Lean のテスト (#guard)・codegen・参照モデル CLI
cd go && go generate ./...               # Lean の仕様から *_gen.go を作り直す (lake が PATH に要る: ~/.elan/bin)
go test ./...
cd lean && lake build reservation-hunt shop-hunt && .lake/build/bin/reservation-hunt && .lake/build/bin/shop-hunt   # 穴探しの検出率の表
```
- `lake build` の既定のターゲットに `LeanGoSpecTest` (JSON・例・codegen 用の仕様の `#guard`) を入れた。`#guard` が偽なら build が落ちる
- codegen は `lake exe lean-go-spec gen <Module> --out <dir> --go-package <pkg>` (単体の service)、または `... --callee-out <dir> --callee-package <pkg>` (`@[api_system]` の呼ぶ側)。`go:generate` に書いてある
- わざと入れたバグの検出率は `X_BUG=<名前>` を付けて、`go test -c` で作った実行ファイルをシードごとに回して取った (`go test` のキャッシュを避けるため)
- golangci-lint は mise の shim が repo の mise.toml を見て失敗するので、`~/.local/share/mise/installs/golangci-lint/2.15.0/.../golangci-lint` を直接呼んだ

## M1: ライブラリの土台・宣言の収集・JSON・型の変換 (部品 n, a, e, b)

### 作ったもの
| パス | 内容 |
|---|---|
| `lean/LeanGoSpec/Json.lean` | `Api` クラス (`enc` / `dec`)。decode のエラーを `shape` (形が違う) と `invalid` (エンティティの規則に反する) に分けた |
| `lean/LeanGoSpec/Core.lean` | `Ref` / `Table` / `Inv` / `Service` |
| `lean/LeanGoSpec/Derive.lean` | `deriving Api` の handler。エンティティには `T.validate` (規則を順に確かめ、最初に破れた規則の名前を返す) も作る |
| `lean/LeanGoSpec/Prop.lean` | エンティティの命題の解析。Lean の規則の文字列と Go の条件式を同じ木から作る |
| `lean/LeanGoSpec/Gen/` | codegen (`Collect` が `Service` の値から型を辿り、`Go` が書き出す) |
| `lean/LeanGoSpecGen.lean` | `lean-go-spec gen` |
| `lean/Examples/Reservation.lean` | 例 1 (Phase 0 の予約を DSL で、約 150 行) |
| `lean/LeanGoSpecTest/` | JSON の往復・例 1 の動作・codegen 用の仕様 (`Fixture`) |
| `go/examples/reservation/` | 例 1 から生成した `types_gen.go` と、それを確かめるテスト |
| `go/internal/fixture/` | `Fixture` から生成した Go と、例に出てこない経路 (2 フィールドのエンティティ、`String.length`、範囲の無い `Nat`、`List` / `Option`) のテスト |

### 手書きの見本 (`go/reservation/types_gen.go`) との diff
意味の違いは無い。違いは次のとおり。
- `ValidationError.Rule` にフィールド名が付く (`"hpos: 1 ≤ val"`)。Lean の `Seats.validate` のエラーと同じ文字列
- エンティティと enum に `MarshalJSON` / `UnmarshalJSON` が付く (Phase 0 ではテストの中で手で decode していた)。enum は知らない値を弾く
- View の `Seats` が `uint32` から `Seats` (エンティティ) になった。Phase 0 の View は Lean で `Nat` だったため
- `ReservationID` の定義が `types_gen.go` に入った (Phase 0 は手で置いていた)
- 定数の名前は Lean の名前から付く (`maxSeats` → `MaxSeats`)
- doc comment は Lean の doc comment から来る

### 書いていて分かったこと
- `Service` に型をフィールドとして持たせる形 (`Type 1`) は問題なく書けた。`respApi : (op : Op) → Api (Resp op) := by intro op; cases op <;> exact inferInstance` という既定値の証明で、利用者は `Op.Resp` の instance を書かずに済む (Q4 の案 1 は M1 では詰まらなかった)
- codegen は `Service.Resp service (Op.create x)` を `whnfD` するだけで、操作ごとの返り値の型 (`Ref Reservation` / `ReservationView` / `PUnit`) が取れた
- `deriving Api` の handler は Plausible の `deriving Arbitrary` と同じく `initialize registerDerivingHandler` で登録できた
- codegen の実行ファイルは `importModules` に `loadExts := true` を渡すと `enableInitializersExecution` (unsafe) が要る。tag の属性を読むだけなら不要だった
- エンティティの中で幅の違う `Nat` を比べる規則 (`lo ≤ hi` で `hi < 100` だけに上限がある) は、Go で型が合わずコンパイルできなかった。エンティティの `Nat` のフィールドは、いちばん広い幅にそろえた

### 残した制約 (コードレビューの指摘のうち直していないもの)
- **Go の struct は、キーが無い JSON や `null` をゼロ値で読む**。Lean の `dec` は全部のキーを必須にしている。参照モデルの CLI は全部のキーを送るので差分テストには影響しないが、HTTP の境界で利用者の入力を Go で decode すると、`NewX` を通らない値ができる。HTTP の層を生成するときに、キーを必須にする decode を生成する
- **幅を絞ったエンティティ (`uint32`) に `2^32` 以上の数が来ると、Go は decode のエラー、Lean は規則違反 (`invalidInput`) になる**。rapid は `uint32` の範囲でしか値を作らないので差分テストには出ない
- **`String.length` / `List.length` (Go の `int`) と `Nat` のフィールドを比べる規則は、Go でコンパイルできない**。命題の木に型の情報が無いため。例には出てこない

## M2: エンティティ → NewX・操作 → Handler・参照の印 (部品 c, d, i)

### 作ったもの
- `api_gen.go`: `Handler` interface。`Op` の構築子ごとに 1 メソッドで、引数は構築子の引数の型、返り値は `Op.Resp` (`Unit` なら `error` だけ)。構築子の doc comment がメソッドのコメントになる
- codegen の決まりの検査 (`lean/LeanGoSpecTest/Rules.lean` でテスト):
  - 決まり 3: 操作の引数に生の `Nat` / `Int` (`List` / `Option` の中も) があればエラー
  - `Error` の型に `invalidInput` が無ければエラー
  - エンティティの命題が Go に訳せる形でなければ、どのフィールドかを示してエラー (`Even.even does not translate ...`)
  - 決まり 4: `Ref α` を引数に取る操作があるのに、`α` を読む操作 (`Ref α` を取り、`Ref α` 以外を返す) が無ければ警告
- 参照の印 (i): 操作の引数の `GoField.ref` に `Ref α` の `α` を持たせた。rapid の生成器 (M3) と Plausible の生成器 (M4) がこれを使う
- 例 1 の `Op` に doc comment を足した

### 手書きの見本 (`go/reservation/api_gen.go`) との diff
- メソッドの集合とシグネチャは同じ (`Create(ctx, Seats) (ReservationID, error)` など)。`api_test.go` の stub で固定した
- `APIError` は `types_gen.go` に入った (見本は `api_gen.go`)
- コメントは Lean の doc comment から来る

### 残した制約 (コードレビューの指摘のうち直していないもの)
- Lean の名前に `'` などの Go で使えない文字があると、gofmt が失敗する (エンティティのフィールドと操作の引数の両方)。名前を Go 用に直す処理を 1 か所にまとめて直すべき
- 名前が Go で同じになる 2 つの構築子 (`getId` と `getID`) を検出しない (Go のコンパイルエラーになる)
- `List (Ref α)` / `Option (Ref α)` の引数は参照として扱わない (決まり 4 の警告が出ることがある)
- `types_gen.go` を書いた後に `api_gen.go` の gofmt が失敗すると、2 つのファイルの版がずれる (もう一度 gen すれば直る)

## M3: 参照モデル CLI・rapid テストの生成 (部品 f, g)

### 作ったもの
- `lean/LeanGoSpec/Serve.lean`: `LeanGoSpec.serve service (spec_hash% M)`。利用者の CLI は 2 行 (`lean/Examples/ReservationMain.lean`)。1 行を処理する `handleLine` は純粋な関数にして `#guard` でテストした (`LeanGoSpecTest/Serve.lean`)
  - 制御のメッセージは `$` で始まるキー (`{"$hello":{}}` / `{"$reset":<Config>}`)。操作は `$tag` の形そのまま
  - エンティティの規則に反する引数は `invalidInput`、形の崩れたメッセージは `protocolError`
  - **仕様のハッシュ**: `spec_hash% M` は、`M` と同じパッケージから import しているモジュールの `.olean` のハッシュを、CLI のコンパイル時に計算する。codegen も同じ計算をして `spec_gen_test.go` に埋める。食い違えば `go generate` を促して止まる (確かめた)。ソースではなく `.olean` にしたのは、lake が search path にビルドの出力しか置かないため
- `go/lgs/`: 生成したテストが使う固定のライブラリ。プロセス管理 (compose の `leanproc` を移した)、`StartModel` (ハッシュの確認)、`Check` / `CheckErr` / `ExpectInvalid` (モデルと Handler の答えを比べる)、`Refs` (参照の生成器)
- `spec_gen_test.go` の生成 (`lean/LeanGoSpec/Gen/Test.lean`)。値の定義域は Phase 0 の tuned 生成器と同じ考え方:
  - エンティティの `Nat` は `0..min(上限 + 1, 20)` (上限の外を 1 つ含む)。`Seats` は 0..11、`Capacity` は 0..20 になり、Phase 0 の手書きと同じ
  - 文字列のエンティティは長さの上限 + 1 まで
  - plain な structure の `Nat` は 0..3
  - `Ref α` は返り値で見た id + 存在しない id を 1 つ
  - 規則に反する引数は Handler に渡さず (型が持てない)、モデルが `invalidInput` を返すことを確かめる
- `go/examples/reservation/handler.go` / `bugs.go`: Phase 0 の実装とバグを移した。変えたのは `Get` が席数を `Seats` 型のまま返す 1 行だけ
- `go/internal/fixture/`: Fixture にもモデルの CLI と実装を付け、例に無い経路 (2 フィールドのエンティティ、`あ` を含む文字列、`List` の返り値) を差分テストで確かめた

### 検出率の再現 (Phase 0 のバグ 4 種)
`RESERVATION_BUG=<名前>`、rapid の既定 (100 ケース)、シード 1〜20。

| バグ | Phase 0 (手書きのテスト) | Phase 1 (生成したテスト) |
|---|---|---|
| `offByOne` | 20/20 | 20/20 |
| `cancelConfirmed` | 20/20 | 20/20 |
| `refundKeepsSeats` | 20/20 | 20/20 |
| `refundToCancelled` | 20/20 | 20/20 |

- バグなしの実装は 1000 ケースで食い違いなし (0.42 秒。Phase 0 は 0.38 秒)
- 縮めた反例の例 (`refundKeepsSeats`): `config 2; create 1; create 2; confirm 1; refund 1; confirm 0` → モデルは ok、実装は soldOut。Phase 0 と同じ 5 操作

### 手書きの見本 (`go/reservation/spec_gen_test.go`、約 250 行) との diff
- 生成したテストは約 80 行。プロセス管理・返事の decode・比較 (Phase 0 では約 170 行) は `lgs` に移った
- Phase 0 の見本は `Response` の直和を Go で decode する関数 (`decodeResponse`) を手で持っていた。`Op.Resp` にしたので、操作ごとに返り値の Go の型へ直接 decode でき、直和の decode が要らなくなった
- `Check` は `cmp` で比べ、エンティティの非公開フィールドも見る。nil と空のスライスは同じとみなす (JSON ではどちらも `[]`)
- 利用者が書くのは `newTestHandler(config Capacity) Handler` の 1 行で、Phase 0 と同じ

### 残した制約 (コードレビューの指摘のうち直していないもの)
- `Refs` は、返り値の型がちょうど `Ref α` の操作からしか id を覚えない。view や list の中の id、config で最初からある行は覚えない。`create` が view を返す仕様だと、`confirm` などには存在しない id しか渡らない (警告も出ない)
- CLI は空行に返事をしない (Go の `lgs` は空行を送らない)
- `go/lgs/proc.go` と compose の `go/compose/internal/leanproc` は同じコードの写し。compose は手書きの見本として残しているので触っていない
- structure の引数の中の `Ref` は生成器が作れないので、codegen がエラーにする

## M4: Lean 側の穴探しの生成器 (部品 h)

### 作ったもの
- `lean/LeanGoSpec/Hunt.lean` (仕様のライブラリとは別。Plausible に依存するのはここだけ)
  - `derive_hunt_gens svc`: service の config と操作から届く型ごとに、生成器 (`HuntGen`) を作る。値の定義域は Go の rapid と同じ規則 (`drawBound` を共有): エンティティの `Nat` は `0..min(上限 + 1, 20)` で、規則を満たすまで引き直す。`Ref α` は `0..3`。それ以外の `Nat` は `0..3`
  - `HuntGen.mapRefs`: 値の中の `Ref` を書き換える。縮めで使う
  - シナリオ (config + 操作の列) を 1 つの値として作る (Phase 0 の学び)。列の長さは Plausible の `checkIO` と同じく、ケース番号に比例して大きくする
  - 実行と縮めは自前。Plausible の `Testable` を使わないので、`NamedBinder` などの手間が無く、**破れた不変条件の名前が出る**
  - 縮め: 操作を 1 つずつ消す。そのとき、後ろの操作の参照を詰めた (`n > c` を `n - 1` にした) 候補も試す。Phase 0 で縮めが止まった「前の `create` を消すと後ろの id がずれる」問題への対策
  - `#hunt svc [with gens] [cases n]`: 結果を表示する
- `lean/Examples/ReservationHoles.lean`: 例 1 に Phase 0 の穴 H1〜H3 をフラグで開けた版 (`{ Reservation.service with step := step hs }`)
- `lean/Examples/ReservationHunt.lean` (`lake build reservation-hunt && .lake/build/bin/reservation-hunt`): 検出率の表

利用者が書くのは 2 行:
```lean
derive_hunt_gens Examples.Reservation.service
#hunt Examples.Reservation.service
```
出力 (H3 だけ開けた版):
```
I2 refundOnlyPaid breaks after 5 operation(s)
  config: 7
  create seats=5
  confirm id=0
  refund id=0
  confirm id=0
  refund id=0
```

### 検出率の再現
50 シードのうち反例が見つかった数 (括弧内は 1 シードあたりの ms)。Phase 0 の tuned は手書きの生成器 (30 行)、Phase 1 は仕様から作った生成器。

| 開いている穴 | 不変条件 | Phase 0 tuned 100 | Phase 0 tuned 1000 | Phase 1 100 | Phase 1 1000 |
|---|---|---|---|---|---|
| H1+H2+H3 | I1 | 50 | 50 | 50 (0) | 50 (0) |
| H1+H2+H3 | I2 | 50 | 50 | 50 (0) | 50 (0) |
| H1+H2+H3 | I3 | 50 | 50 | 50 (0) | 50 (0) |
| H1+H2+H3 | I4 | 50 | 50 | 50 (0) | 50 (0) |
| H1 のみ | I4 | 50 | 50 | 50 (0) | 50 (0) |
| H2 のみ | I2 | 50 | 50 | 50 (0) | 50 (0) |
| H3 のみ | I1 | 42 | 50 | 40 (2) | 50 (2) |
| H3 のみ | I2 | 50 | 50 | 50 (1) | 50 (1) |
| H3 のみ | I3 | 50 | 50 | 50 (1) | 50 (1) |
| 直した版 | I1〜I4 | 0 | 0 | 0 | 0 |

- **手書きの tuned 生成器と同じ検出率を、仕様から作った生成器で再現できた**。表全体で 1.6 秒
- (M5 で、上限が 20 を超える規則の境目も引くようにした後の数字。変える前は H3 / I1 の 100 件が 43)
- 縮めは、Phase 0 で `create, create, confirm 1, cancel 1` のように止まっていたものが、参照を詰める候補で最短まで縮む (`LeanGoSpecTest/Hunt.lean` に、H3 の反例が 5 操作以下になるテストを置いた)
- config (定員) は縮めない。上の出力の `config: 7` は、もっと小さくても反例になる

### 残した制約 (コードレビューの指摘のうち直していないもの)
- エンティティの中の `Ref` は縮めで詰めない (エンティティの規則がそのフィールドに依存すると、書き換えた値が規則を破りうる)
- Prop の引数を持つ構築子 (`| mk (n : Nat) (h : n < 5)`) には生成器を作れない。エンティティにすれば作れる
- config の生成が毎回失敗する (規則を満たす値が `0..20` に無い) と、何も試さずに「破れなかった」と出る

## M5: 2 つ目の題材 (決済) を単体で (部品の確かめ)

### 作ったもの
- `lean/Examples/Payment.lean`: compose の決済を DSL で書き直した (約 110 行。compose は約 100 行)。金額をエンティティ `Amount` (1〜100) にしたので、compose の `invalidAmount` は `invalidInput` にまとまり、`step` から金額 0 の場合分けが消えた。台帳は `Table Entry` で、行を消さない
- `go/examples/payment/`: 生成物と、compose の実装 (`memory.go`) とバグ 2 種を移したもの。実装の変更は型の名前だけ (`EntryCharged` → `EntryStatusCharged` など)
- 決済にも `derive_hunt_gens` が通る (plain な structure の `Key` を含む)。不変条件「台帳のキーは重複しない」は破れない

### 検出率の再現 (compose の決済のバグ 2 種)
| バグ | compose (手書きのテスト) | Phase 1 (生成したテスト) |
|---|---|---|
| `refundUnknownNotFound` (知らないキーの返金を記録しない) | 20/20 | 20/20 |
| `refundForgetsKey` (返金で台帳の行を消す) | 20/20 | 20/20 |

どちらも 0〜2 ケース目で見つかる (compose と同じ)。

### 手書きの見本 (`go/compose/payment/`) との diff
- `api_gen.go` は 58 行 → 19 行 (型は `types_gen.go` に移った)。`spec_gen_test.go` は 84 行 → 72 行
- interface の名前が `Service` から `Handler` になった (生成器の決まり)
- 定数の名前が型の名前を前に付ける形になった (`Refunded` → `RefundOutcomeRefunded`、`EntryCharged` → `EntryStatusCharged`)。手書きの見本は短い名前を選んでいた
- `Charge` の金額の引数が `uint32` から `Amount` (エンティティ) になり、返り値は `uint64` (範囲の無い `Nat`)

### 生成器の直し (M5 で見つかったもの)
- **`Ref` を使わない service で、生成したテストがコンパイルできなかった** (`refs` が未使用)。決済で初めて出た。使うときだけ宣言するようにした
- **上限が 20 を超える規則が試されていなかった** (レビューの指摘)。生成器は `0..min(上限 + 1, 20)` から引くので、`Amount ≤ 100` の 100 と 101 は一度も引かれなかった。上限が 20 を超えるときは 1/10 の確率で上限と上限 + 1 も引くようにした (Go の `lgs.NearBound` と Lean の `genNatNear`)。rapid は 0 の方向に縮めるので、Go では境目に行くのを 9 のときにして、縮めると小さい値に戻るようにした
- **`X_BUG=<名前> go test` がキャッシュされた成功を返していた** (レビューの指摘)。`go test` は、テストの実行中に読んだ環境変数だけをキャッシュのキーにする。`init` で読むと効かないので、`newTestHandler` でも読むようにした。上の検出率の表はどれも、キャッシュを使わない実行ファイル (`go test -c`) で取った

### 残した制約
- 上限の近くを引くのは値の上限だけで、文字列の長さの上限と、20 を超える下限 (`50 ≤ val`) は扱わない。下限が 20 を超えると、引いた値はほとんど規則に反する
- config にも上限の近くを引くので、予約のテストの約 1 割は定員 1000 (満席にならない) か 1001 (規則に反してスキップ) になる
- `Charge` の返り値は `Nat` にしたので、Go では「1 以上の金額」という保証が型に残らない。`Amount` を返す仕様にもできる (仕様の書き方の選択)
- `go/examples/payment/memory.go` は compose の `memory.go` とほぼ同じコード (型の名前だけ違う)

## M6: 合成の枠組み (Lean 側、部品 l)

### 作ったもの
- `lean/LeanGoSpec/System.lean`
  - `Calls svc Out OutResp OutError`: 呼ぶ側が書く `send` (利用者の操作と、送る要求) / `onReply` / `onTimeout` (既定は何もしない) / `restart` (既定は全部残る、決まり 6)
  - `System`: 呼ぶ側・呼ばれる側・`Calls`・`Obs` と `observe`・全体の不変条件
  - `World` (両方の状態・送信中のメッセージ・次の call id・返事を待っている call) と `Event` (`user` / `deliver` / `drop` / `dup` / `timeout` / `restart`)。メッセージは **call id と方向 (`req` / `resp`) で指す** (決まり 7)
  - `System.toService`: システム全体を「操作 = イベント」の `Service` にする。これで M4 の穴探し・縮め・表示がそのまま使えた
  - `Channel` は `rpc` だけ (決まり 9 の、非同期を足す場所)
- `lean/LeanGoSpec/HuntSystem.lean`: 合成のシナリオの生成器。**メッセージやタイムアウトを指すイベントは、シナリオを作りながらモデルを進め、そのとき実際にあるものから選ぶ**。重みは compose と同じ (利用者 4 : deliver 4 : drop / dup / timeout / restart 各 1)。縮めでは、`Ref` と call id を別々に詰める候補も試す
- `lean/Examples/Shop/Reservation.lean` (予約、決済を呼ぶ側、約 170 行)、`lean/Examples/Shop.lean` (`Obs`・J1〜J3・穴 (c) を開けた決済・`@[api_system] shop`、約 70 行)。compose の `Compose.lean` (約 290 行) から、合成の部分 (`Msg` / `Event` / `deliver` / `drop` / `dup` / `crash` / `step`) が消えた
- `lean/Examples/ShopHunt.lean` (`lake build shop-hunt && .lake/build/bin/shop-hunt`): 検出率の表と、穴ごとの縮めた反例

### 検出率の再現 (compose の穴 (a)(b)(c))
50 シードのうち反例が見つかった数 (括弧内は 1 シードあたりの ms)。compose の tuned は手書きの生成器 (メッセージは送信中のリストの位置 0..3 から選ぶ)。

| 穴 | 不変条件 | compose tuned 100 / 1000 / 10000 | Phase 1 100 | Phase 1 1000 | Phase 1 10000 |
|---|---|---|---|---|---|
| (a) | J1 | 50 / 50 / 50 | 50 (2) | 50 (1) | 50 (3) |
| (a) | J2 | 23 / 50 / 50 | 49 (13) | 50 (8) | 50 (15) |
| (b) | J1 | 28 / 50 / 50 | 49 (6) | 50 (4) | 50 (8) |
| (b) | J2 | 49 / 50 / 50 | 50 (1) | 50 (0) | 50 (1) |
| (c) | J2 | 18 / 50 / 50 | 23 (7) | 50 (8) | 50 (13) |
| (a)+(b)+(c) | J1 | 50 / 50 / 50 | 50 (2) | 50 (1) | 50 (3) |
| (a)+(b)+(c) | J2 | 49 / 50 / 50 | 50 (1) | 50 (0) | 50 (1) |
| 直した版 | J1〜J3 | 0 | 0 | 0 | 0 |

- **全部の行で compose の手書きの tuned と同じかそれ以上**。100 件で差が大きいのは (a) の J2 (23 → 49) と (b) の J1 (28 → 49)。送信中のメッセージを状態から選ぶので、空振りのイベントが無くなったため
- 縮めた反例は、compose の全列挙で出た最短と同じ長さになった:
  - (a) J1、5 イベント: `create, confirm 0, timeout call 0 (再送・新キー), deliver call 1 req, deliver call 0 req`
  - (b) J2、4 イベント: `create, confirm 0, deliver call 0 req, restart`
  - (c) J2、6 イベント: `create, confirm 0, refund 0, deliver call 1 req (返金が先), deliver call 0 req (課金が通る), deliver call 1 resp`
- 最初は (c) が 7 イベントで止まった。予約の id と call id を同じ関数で詰めていたので、`create` を消すと call id まで詰められ、別のメッセージを指してしまったため。2 つを別々に詰める候補にして直した

### 設計 (docs/dsl.md) から変えたこと
- **`calls` を `Service` のフィールドにせず、別の値 `Calls` にした**。`Service` に呼び先の `Service` を持たせると、`Service` が自分自身を含む型になる。また `Calls` を呼び先の service ではなく型 (`Op` / `Resp` / `Error`) で添字付けたので、穴を開けた決済 (`{ Payment.service with step := ... }`) にも同じ `Calls` が使える。`System` の `calls` フィールドで両方をつなぐ
- 呼ぶ側の `Service.step` は `dropSends send` (送る要求を捨てたもの) と書く。`step` と `calls.send` は別々に書けるので、食い違っても検出しない (レビューの指摘、下の制約)
- `restart` は、全部の予約に効く 1 つのイベントにした (compose の `crash id` は予約ごと)。決まり 6 の「プロセスが落ちる」に合わせた
- dsl.md の例の `observe := [.getAll ..., .query ...]` (Go がどの読む操作で `Obs` を集めるか) は M7 で足す。M6 の `observe` は Lean の関数 (`State → State → Obs`)

### 残した制約
- `caller.step` と `calls.send` が食い違っても検出しない
- 縮めで call id を詰めるのは 12 まで。それより大きい call id を作ったイベントを消すと、詰めきれず反例が長いまま残ることがある (検出には影響しない)
- 組 (`α × β`) を引数に持つ操作には、`derive_hunt_gens` が生成器を作れない
- 仕様のハッシュは `.olean` から取るので、`LeanGoSpec` ライブラリを変えただけでも変わる (Go の再生成を求める。安全側に倒れる)

## M7: 相手の参照モデルのアダプタ・故障の層・全体の不変条件 (部品 j, k, m)

### 作ったもの
- **j. アダプタ** (`<pkg>test/model_gen.go`、どの service にも生成): Lean の参照モデルを、その service の `Handler` として見せる。決済なら `paymenttest.Start(t)` が `payment.Handler` を返す。呼ぶ側のテストは、これを手書きのモックの代わりにつなぐ (`paymenttest/model_test.go` で、冪等キーと void の振る舞いを確かめた)
- **k. 故障の層** (`<pkg>test/faults_gen.go` + 固定の `go/lgs/fault.go`): `Faulty(h, net)` は呼び出しのたびに rapid で故障を選ぶ。種類は compose と同じ 5 種 (なし ×3、適用前に消える、適用後に消える、遅延、重複) で、遅延した要求は `deliverHeld` の操作で後から届く。故障の種類と選び方は `lgs.Net` (固定) にあり、生成するのはメソッドごとの 1 行だけ。compose にあった「故障 → 合成モデルのイベント」の訳は、l の Go 側と一緒に後回しにした
- **m. 全体の不変条件**: Go に訳さず、Lean で評価する (決定事項 Q2)
  - `LeanGoSpec.serveSystem` (`lean/LeanGoSpec/ServeSystem.lean`): `{"$check":<Obs>}` に、破れた不変条件の名前を返す。`lean/Examples/ShopMain.lean` が `shop-model`
  - `System.sources`: Go のテストが `Obs` の各フィールドを集める方法の宣言。例 2 は `[("reservations", .callerEach "get"), ("ledger", .callee "ledger")]` (予約の `Get` を見た id 全部に、決済のモデルの `Ledger` を 1 回)。宣言の無いフィールドがあると codegen がエラーにする
- **呼ぶ側の生成** (`lake exe lean-go-spec gen Examples.Shop --out ... --callee-out ../go/examples/payment --callee-package payment`): `@[api_system]` の呼ぶ側の `types_gen.go` / `api_gen.go` / `system_gen_test.go`
  - 呼び先の型 (`Payment.Amount`、`Payment.Entry`) は、呼ぶ側に宣言し直さず `payment.Amount` を参照する。呼び先の生成で集めた型の集合で判定する
  - `type PaymentClient = payment.Handler` (呼び先の API 全部、決まり 8)
  - `TestSystem`: 予約の Handler を、故障の層を挟んで決済のモデルにつなぐ。操作のたびに `Obs` を集めて `shop-model` に `$check` を送り、破れていれば止める
- `go/examples/shop/reservation/`: compose の予約の実装とバグ 4 種を移した。変えたのは型の名前 (`ID` → `ResID`、`View` → `ResView`、金額が `payment.Amount`) と、決済の `ErrNotFound` が無くなったことによる 1 行だけ

利用者が書くのは compose と同じ 1 行: `func newTestHandler(payment PaymentClient) Handler`。

### 検出率の再現 (compose の予約のバグ 4 種)
`RESERVATION_BUG=<名前>`、シード 1〜20。compose の数字は「合成モデルとの比較あり」と「不変条件だけ」の両方で同じだった。Phase 1 は不変条件だけ (l の Go 側を後回しにした範囲どおり)。

| バグ | compose 100 ケース | compose 1000 ケース | Phase 1 100 ケース | Phase 1 1000 ケース |
|---|---|---|---|---|
| `newKeyPerRetry` (同じ確定の中のリトライで新しいキー、穴 a) | 20/20 | 20/20 | 20/20 | 20/20 |
| `newKeyPerConfirm` (確定のやり直しで新しいキー、穴 b) | 13/20 | 20/20 | 17/20 | 20/20 |
| `refundSkipsUnknown` (結果が分からない課金の返金で決済を呼ばない、穴 c) | 17/20 | 20/20 | 17/20 | 20/20 |
| `pendingOnTimeout` (最後のタイムアウトで `pending` に戻す) | 19/20 | 20/20 | 20/20 | 20/20 |

- バグなしの実装は 1000 ケースで不変条件が破れない (0.95 秒)
- 縮めた反例は compose と同じ形: `newKeyPerRetry` は `create; confirm [適用後に消える, なし]` → J1、`refundSkipsUnknown` は `create; confirm [前, 前, 後]; refund` → J2、`pendingOnTimeout` は `create; confirm [前, 前, 遅延]; deliverHeld` → J2

### 手書きの見本との diff
| compose (手書き) | 行数 | Phase 1 (生成) | 行数 |
|---|---|---|---|
| `payment/paymenttest/model_gen.go` | 107 | `paymenttest/model_gen.go` + `faults_gen.go` | 45 + 37 |
| `reservation/api_gen.go` (型と interface) | 92 | `types_gen.go` + `api_gen.go` | 75 + 27 |
| `reservation/spec_gen_test.go` (故障の層・合成モデルとの比較・J1〜J3 の Go の訳) | 385 | `system_gen_test.go` | 96 |

- compose の `spec_gen_test.go` は、合成モデルのプロセス管理・直和の decode・故障の層・故障 → イベントの訳 (`eventsFor`、メッセージの位置を数える)・J1〜J3 を Go に手で訳した `checkInvariants` を持っていた。Phase 1 では、故障の層は `lgs` に、不変条件は Lean に移った。合成モデルとの比較 (l の Go 側) は範囲外なので無い
- compose の `PaymentClient` は決済の操作の一部 (`Charge` / `Refund`) だけの interface だった。Phase 1 は決まり 8 どおり、呼び先の `Handler` 全体の別名
- compose の決済のアダプタは `uint32` の金額を受けていた。Phase 1 は `payment.Amount` (エンティティ) で、予約から決済まで同じ型が通る

### 残した制約
- 呼び先に config がある System は生成できない (例 2 の決済は config が無い)
- 呼ぶ側の Go のテストは、呼ぶ側の再起動 (Handler を作り直して永続層を引き継ぐ) を試さない。Lean の穴探しは `restart` を試す (決まり 6 のとおり、Go の再起動は MVP の外)
- `System.sources` と Lean の `observe` が同じものを集めているかは検出しない (両方を書く必要がある)

## まとめ

### 範囲 A+ でできたこと
| 部品 | 中身 | 確かめたこと |
|---|---|---|
| n. ライブラリの土台 | `Ref` / `Table` / `Service` / `Inv`、`@[api_service]` | 例 1・例 2 が書けた |
| a, b, e. 収集・型の変換・JSON | `deriving Api` (`$tag` の JSON)、`types_gen.go` | Fixture と例で、Lean と Go の JSON が差分テストで一致 |
| c. エンティティ → `NewX` | 命題の許可形、規則ごとのエラー (Lean と同じ文字列) | Lean と Go で同じ規則名 |
| d. 操作 → Handler | `Op.Resp` から返り値の型 (Q4 の案 1 で詰まらなかった) | 手書きと同じシグネチャ |
| i. 参照の印 | `Ref α` から両側の生成器 | 検出率の再現 |
| f. 参照モデル CLI | `LeanGoSpec.serve` (利用者は 2 行)、仕様のハッシュ | 古い CLI を検出 |
| g. rapid テスト | `spec_gen_test.go` + `lgs` | Phase 0 のバグ 4 種、compose の決済のバグ 2 種を 20/20 |
| h. Lean 側の生成器 | `derive_hunt_gens` + `#hunt` | Phase 0 の tuned の表を再現 |
| l. 合成の枠組み (Lean 側) | `System` / `Calls` / メッセージの id / 故障のイベント / `restart` | compose の穴 (a)(b)(c) を compose の tuned と同じか上の率で、最短の反例で |
| j, k, m. 合成の最初の版 (Go 側) | アダプタ・故障の層・`Obs` を Lean で評価 | compose の予約のバグ 4 種を 1000 ケースで 20/20 |

ライブラリと codegen は Lean で約 2100 行、Go の固定のライブラリ (`lgs`) は約 420 行。

### 利用者が書くもの
- 仕様: 例 1 は約 150 行、例 2 は決済約 120 行 + 予約約 170 行 + 系約 70 行
- 参照モデル CLI: 2 行 × service / system の数
- 穴探し: `derive_hunt_gens svc` と `#hunt svc` の 2 行 (System は `systemGens` で生成器を組む 3 行)
- Go: 実装と `newTestHandler` の 1 行。`go:generate` の 1 行

### 設計 (docs/dsl.md) から変えたこと
- `calls` を `Service` のフィールドにせず、別の値 `Calls` にして `System` でつないだ (M6)
- 仕様のハッシュはソースではなく `.olean` から取る (M3)
- dsl.md の「状態を見ずに `Ref` を選ぶ」は Lean の単体の生成器ではそのまま。ただし合成のメッセージとタイムアウトは、状態を見て選ぶ (決まり 7 に書いた方針どおり)

### 見積もりとの比較
dsl.md の見積もりは 18.5〜29.5 人日 (人間 1 人 + LLM 支援)。LLM の壁時計では、承認から M7 の完了まで約 1 時間 20 分 (20:27〜21:45)。各節目に `/code-review high --fix` を 1 回ずつかけ、レビューの待ち時間 (1 回 3〜4 分) もこれに含む。Phase 0・compose (見積もり数人日 → 約 40 分) と同じく、LLM が書くなら見積もりより桁で短い。dsl.md で「メタプログラミングは試行錯誤が多い」と見込んだが、Lean の deriving handler・`Expr` の簡約・`whnfD` で返り値の型を取る部分は、どれもビルドのエラーを 2〜4 回直す程度で済んだ。人間が書く場合の時間は、この実験からは分からない。

### Phase 2 (2 つ目の題材) に向けた気づき
- **生成器の穴は 2 つ目の題材で見つかる**。M5 (決済) で「`Ref` の無い service でテストがコンパイルできない」「上限 20 超の規則の境目が引かれない」が出た。M7 では「呼び先の型を参照する」「呼び先のパッケージを import する」が要った。Phase 2 の題材 (在庫の引当など) では、`List` / `Option` の引数、`Ref` を含む structure の引数、config のある呼び先、呼び先が 2 つ (Q5) が出そう。各節目の「残した制約」の一覧が、そのまま候補になる
- **縮めは id を詰める候補がないと最短まで行かない**。`Ref` と call id を別々に詰める必要があった。ほかの種類の id (冪等キーの `attempt` など) が増えると、同じ扱いが要るかもしれない
- **「呼ぶ側の `step` = `dropSends send`」は書き間違えられる**。`Service` と `Calls` を 1 つの宣言からまとめて作る形 (マクロか、`Calls` から `Service` を作る関数) にしたい
- **l の Go 側 (合成モデルとの比較)** は、メッセージの id があるので、Go の故障を `deliver call dir` などに訳すのは compose より簡単になるはず。お金を壊さない振る舞いのずれ (状態の名前の違いなど) を見たくなったら足す
- **HTTP の層**: Go の struct は、キーが無い JSON をゼロ値で読む (M1 の制約)。HTTP の境界を生成するなら、キーを必須にする decode が要る
- 手書きの見本 (`lean/Reservation*` / `lean/Compose*` / `go/reservation` / `go/compose`) は、diff の見本の役目を終えた。消すかどうかは人間の判断 (Q3 で「Phase 1 の最後に決める」とした)
  - → Phase 2 の最初に消した (人間の判断)。見本は tag `samples-handwritten` (41445c4) にある
