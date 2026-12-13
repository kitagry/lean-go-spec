# B のレポート: OSS として出せる形に固める

docs/notes-ja/oss-plan.md (2026-12-13 承認、Q1〜Q6 は推奨どおり) を実装した記録。作業は Claude (Opus 5.5)。時間は LLM の壁時計。

前提 (人間の決定): 名前は今のまま (repo `lean-go-spec`、Lean のライブラリ `LeanGoSpec`、Go の `lgs`)、名前を後から変えやすくする。ライセンスは MIT。public にするのは B の後に人間に確かめてから (B では public にしない)。

## B1: examples の配置替え (e6332e9)

### やったこと
- 例ごとに `examples/<name>/` に Lean の仕様と Go を同じディレクトリで置いた (reservation / payment / inventory / shop / store)。ディレクトリは小文字、Lean のモジュールは大文字 (`[[lean_lib]] name = "Reservation" srcDir = "reservation"`、Q5)。`examples/` に lake package (`lean-go-spec-examples`、本体を path で require) と go module (本体の module を replace) を 1 つずつ
- 系の例の Go のパッケージ名は、呼ぶ側のサービスの名前ではなくディレクトリ名 (`shop` / `store`)
- 例を import していた本体のテスト 8 ファイルを、本体の小さい fixture 3 つで書き直した: `Booking` (単体、表と `Ref`、穴つき)、`Shelf` (config が行を作る)、`Mall` (呼び先 2 つの系、呼び先に穴)。例そのものの確かめは `examples/ExamplesTest/` に移した。本体は例なしでビルド・テストできる
- lake package 名を `reservation` から `lean-go-spec` に (ハイフン入りの名前が通ることを確かめた)
- `go:generate` は `examples/gen.sh` (1 か所) を呼ぶ

### 配置替えで要った直し (計画に無かったもの)
- **生成物が参照モデルの実行ファイルを見つける方法**: 今まで `lgs` のソースからの固定の相対パス (`../../lean/.lake/build/bin`) で探していたので、examples/ の lake package からも、利用者のリポジトリからも見つからなかった。codegen が「生成するファイルから、仕様の lake package の build の場所への相対パス」を生成物に書き、`lgs.ModelPath` は呼んだファイルからの相対で解く。build の場所は `.olean` の置き場所から求める (レビューで、作業ディレクトリから求めていたのを直した)
- **仕様のハッシュ**: 「同じ root 名のモジュール」で数えていたので、例ごとに root が分かれると、呼び先の仕様だけを変えても呼ぶ側のハッシュが変わらなくなる。「同じ lake package のモジュール」で数えるようにした。決済の仕様だけを変えると store のハッシュが変わり (11532350858365060357 → 8479738173963480971)、戻すと元に戻ることを確かめた

### 回帰
Lean の表 (予約・在庫・shop・store) は改善 A と全部同じ数字、直した版の誤検知 0。Go のバグ 16 種は全部 20/20、バグなしは 0/20。生成した Go の差は import path・パッケージ名・ハッシュ・モデルのパスだけ。

## B2: HTTP の境界 (6656e4b)

### やったこと
- **Lean 側**: `deriving Api` の decode が知らないキーを形の崩れとして拒む (Q2)。Go が持てない数は規則違反 (`invalidInput`) にする: `uint64` を超える `Nat`、`int64` の外の `Int`、`uint32` を超える `Ref`
- **Go の厳密な decode** (`types_gen.go`): Lean と同じ読み方で JSON を読む
  - 知らないキーは先に、欠けたキーはフィールドの順に 1 つずつ (Lean と同じく、最初の問題で止まる)
  - `null` は `Option` のフィールドだけ
  - 整数の書き方は Lean の規則に合わせた。Lean で確かめた規則は「小数部の桁数 − 指数 ≤ 0 なら整数」(`1e2`・`1.5e1`・`-0` は整数、`1.0`・`1.50e1`・`100e-2` は整数でない)
  - 型に入らない数は `*ValidationError` (規則違反)。リストの要素も同じ規則
  - 生成する `ValidationError` に印のメソッド `RuleViolation()` を付け、別のパッケージ (呼び先) の型の規則違反も見分けられるようにした
- **`NewHTTPHandler`** (`http_gen.go`): `POST /<操作>`、本体は引数のオブジェクト。200 ok / 400 `invalidInput` / 422 ほかの仕様のエラー / 400 形の崩れ (`protocolError`) / 413 本体が 1 MiB 超 / 500 Handler の失敗 (`internalError`) (Q1)
- **`TestHTTP`** (`http_gen_test.go`): 要求をわざと崩し (キーを消す・知らないキーを足す・`null` にする・`2^32`/`2^64`/`-1`/`1.5`/`1e2`/`1.0`・型を変える、`lgs.Mutate`)、Go の HTTP 層と Lean の参照モデルの CLI に送って比べる (`lgs.CheckHTTP`)。単体のサービスは答えの中身まで比べる。呼ぶ側 (shop・store) は、呼ぶ側だけの参照モデル (`<系>-caller-model`、`send` から呼び出しを除いたもの) が呼び先の結果を予測できないので、decode の結果 (形の崩れ / `invalidInput` / 通った) だけを比べる

### 新しいテストが見つけた食い違い
作ってすぐの実行で 2 つ見つかり、直した:
1. Lean はフィールドを順に decode して最初の問題で止まる (先のフィールドが規則違反なら、後ろのキーの欠けには届かない)。Go は先に欠けたキーを全部調べていた → フィールドの順に調べるようにした
2. 呼ぶ側の HTTP 層が、呼び先の型 (`payment.Amount`) の規則違反を形の崩れとして扱っていた (自分のパッケージの `ValidationError` しか見ていなかった) → `RuleViolation()` の interface で見分ける

### テストが穴を見つけられることの確かめ
reservation の生成物の decode を 1 か所ずつ緩い形に戻し、`TestHTTP` を 20 シード × 100 ケースで回した:

| decode | 落ちたシード |
|---|---|
| 厳密 (今の生成物) | 0/20 |
| 知らないキーを無視する | 20/20 |
| 欠けたキーをゼロ値で読む | 20/20 |
| `uint32` を超える数を形の崩れにする (Lean は規則違反) | 20/20 |

### 回帰
Lean の表は B1 と同じ数字。Go のバグ 16 種は全部 20/20、バグなしは 0/20。

### 残した制約
- 重複したキーの JSON オブジェクト: Lean のパーサーは後のものを取り、Go は拒む (`lgs.Mutate` は作らない)
- 範囲の無い `Nat` の `List` の要素は、レビューで厳密にしたが、`List (List Nat)` のような入れ子は例に無く、確かめていない

## B3: 英語の文書・LICENSE・名前の整理 (b8ddc22)

### やったこと
- `README.md` (英語): 何ができるか、始め方、repo の構成、ビルドとテスト、依存とライセンス
- `docs/tutorial.md`: 予約サービス (tickets) を空のディレクトリから作る。**手順を実際になぞり、出力は本物を貼った**: 仕様の穴 (二重の取消) を `#hunt` が 3 操作の反例で見つける → 直す → Go を生成 → 実装 → わざと入れたバグを `TestSpec` と `TestHTTP` が見つける → HTTP サーバーを立てて curl で叩く
- `docs/reference.md`: DSL の決まり 1〜9、型と JSON、穴探し、参照モデル、codegen、系 (`CallingService` / `System` / `sources`)、HTTP、制約、名前の変え方 (Renaming)
- `LICENSE` (MIT、Ryo Kitagawa、2026)
- 日本語の実験レポートを `docs/notes-ja/` に移し、英語の説明 1 段落 (`docs/notes-ja/README.md`) を付けた (Q3)。中身は書き換えていない (古いパスや名前もそのまま)
- **名前を書く場所を減らした**: `lgs` の import path は、計画を書いた時点の 3 ファイル 4 か所から B2 で 4 ファイル 6 か所に増えていた。生成物のヘッダとエラーの接頭辞の `lean-go-spec` と一緒に、`lean/LeanGoSpec/Gen/Names.lean` の 2 つの定数 (`toolName` / `lgsPath`) にまとめた。`lgsPath` を一時的に別の文字列にして生成し直すと、生成物の差は import の 20 行だけだった。ほかの場所 (lakefile、go.mod、例の Go の import、文書) はリファレンスの Renaming の表に並べた

### ついでに直した生成器の穴
- `#hunt svc cases n` が効かなかった (Phase 2 の P1 から残していた): サービスを項として読むので、`cases` まで関数適用の引数として飲み込んでいた。サービスと生成器を `term:max` で読むようにし、`#guard_msgs` のテストを足した。リファレンスに `cases` を書いたレビューの直しが、実際には効かない書き方だったことから気づいた

### 回帰
Lean の表は B1・B2 と同じ数字。Go のバグ 16 種は全部 20/20、バグなしは 0/20。

## B4: CI (c1d3416)

### やったこと
- `scripts/ci.sh`: CI が確かめることを全部、手元でも同じように回せる形で
  1. `lean/` と `examples/` の `lake build` (`#guard` のテストと、穴探しの実行ファイルも)
  2. `go generate` が生成物を変えないこと (回す前と後の生成物を比べる。手元で生成し直して未コミットでも誤って落ちない)
  3. 両方の Go の module で golangci-lint (`go/.golangci.yml` を両方に) と `go test`
  4. ツールの名前 (`lean-go-spec`) が、リファレンスの Renaming の表の外のファイルに無いこと
- `.github/workflows/ci.yml`: push と PR で `scripts/ci.sh` を回す (Q4)。Lean の toolchain (`~/.elan`) と lake の build (`.lake`) をそれぞれキャッシュし、lake の build は失敗しても保存する (lint やテストの失敗のたびに作り直さないため)。actions は pinact で SHA に固定、elan のインストールスクリプトはタグ (v4.5.0) に固定
- shellcheck と actionlint を通した

### 確かめ
- `scripts/ci.sh` が手元で最後まで通る (キャッシュが効いて約 7 秒)
- 仕様だけを変えて生成し直さないと、「go generate changed these files」で落ちる (変わる生成物 5 つを並べる)
- 名前を一覧の外のファイルに書くと、そのファイルを示して落ちる
- GitHub Actions (phase2 ブランチの push、run 49049809808): 成功。キャッシュなしの初回で全体 3 分 42 秒、うち `scripts/ci.sh` が 2 分 52 秒 (Plausible・ライブラリ・例のビルドを含む)

### push
- phase2 ブランチを初めて push した。origin/main は改善 A (b520bae) まで進んでいて phase2 の先祖なので、送ったのは B の 5 コミット + B4。push の前に、秘密 (トークン・鍵・`.env`)・生成物 (`.lake/`・`.olean`・rapid の `.fail`)・200KB 超の blob・commit message のセッションのリンクと trailer が無いことを確かめた。force push はしていない。repo の visibility は変えていない

## まとめ

### 見積もりとの比較
計画の見積もりは 8.5〜13.5 人日、LLM の壁時計で約 3〜4.5 時間。実際は承認 (09:19 の commit) から B4 の commit (10:12) まで約 55 分 (各節目の `/code-review high --fix` と回帰の計測を含む)。チュートリアルを実際になぞる分を含めても、見積もりの下限より短かった。

### 新しく見つかったこと
- 配置替えで、生成物の「参照モデルの見つけ方」と「仕様のハッシュの数え方」が、単一の lake package を前提にしていたことが分かった。利用者のリポジトリでも同じ問題が起きるので、OSS にする前に気づけてよかった
- HTTP の差分テストは、作った当日に食い違いを 2 つ見つけ、緩い decode を 3 通りとも 20/20 で見つけた。「Lean の参照モデルと Go の境界を同じ要求で比べる」形は、HTTP 層でも効く
- 名前を書く場所は、気をつけていても増える (計画時 4 か所 → 6 か所)。1 か所の定数と、CI の grep の両方が要る

### 残した制約 (B の範囲の外)
- public にすること (人間に確かめる)
- 重複したキーの JSON (B2)
- Lean のバージョンは v4.36.0 に固定。追従は CI で確かめる形にしたが、新しい版では試していない
- 呼ぶ側の Go のテストは、呼ぶ側の答えを系全体のモデルと比べない (Phase 1 から)
