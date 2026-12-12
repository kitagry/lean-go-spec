# Phase 1 レポート (生成器の MVP)

docs/dsl.md の設計 (2026-12-12 承認) を実装した記録。節目 M1〜M7 ごとに追記する。作業は Claude (Opus 5.5)。時間は LLM の壁時計。

## 動かし方
```
cd lean && lake build                    # ライブラリ・例・Lean のテスト (#guard)・codegen
cd go && go generate ./examples/... ./internal/fixture/   # Lean の仕様から *_gen.go を作り直す
go test ./...
```
- `lake build` の既定のターゲットに `LeanGoSpecTest` (JSON・例・codegen 用の仕様の `#guard`) を入れた。`#guard` が偽なら build が落ちる
- codegen は `lake exe lean-go-spec gen <Module> --out <dir> --go-package <pkg>`。`go:generate` に書いてある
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
