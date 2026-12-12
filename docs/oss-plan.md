# B の計画: OSS として出せる形に固める

2026-12-12。Phase 2 と改善 A (phase2 ブランチ b520bae) の続き。人間が OK を出してから実装に入る。

人間が決めたこと (2026-12-12):
- **名前は今のまま**: repo `lean-go-spec`、Lean のライブラリ `LeanGoSpec`、Go の固定ライブラリ `lgs` (import path `github.com/kitagry/lean-go-spec/go/lgs`)。PoC の位置づけで、使えそうになったら名前を考え直す。**名前を後から変えやすい形 (名前を書く場所を少なく) にする** (1-7)
- **ライセンスは MIT**。LICENSE ファイルの追加も B の範囲 (1-8)
- **public にするのは B が終わり、README・英語のドキュメント・ライセンスがそろってから**。public にする操作そのものは B に入れず、B の最後に人間に確かめる

## 1. 範囲

### 1-1. HTTP の境界の生成
残した制約のうち HTTP 層のもの (docs/phase1-report.md M1、docs/phase2-report.md):
- Go の struct は、キーが無い JSON や `null` をゼロ値で読む。Lean の `dec` は全部のキーを必須にしている
- 幅を絞ったエンティティ (`uint32`) に `2^32` 以上の数が来ると、Go は decode のエラー、Lean は規則違反 (`invalidInput`) になる
- 範囲の無い `Nat` (`uint64`) に `2^64` 以上の数が来ると、Lean は受け、Go は持てない
- 知らないキーを、Lean は無視する (Go の `encoding/json/v2` も既定では無視)

作るもの:
- **厳密な decode を `types_gen.go` に生成する**: plain な structure にも `UnmarshalJSON` を付け、全部のキーを必須にし、`null` は `Option` (ポインタ) のフィールドだけ許す。エンティティは数をいちばん広い幅 (`uint64`、それを超えたら `json.Number` で受けて範囲外とする) で受けてから `NewX` に通し、範囲外は Lean と同じく規則違反にする。参照モデルの CLI は全部のキーを送るので、今の差分テストには影響しない
- **`http_gen.go`**: `NewHTTPHandler(h Handler) http.Handler`。形は RPC 風 (`POST /<操作の名前>`、本体は引数のオブジェクトで、キーは Lean の引数名)。返事は `{"ok":<Resp>}` / `{"error":"<仕様のエラー>"}`、形の崩れは `{"protocolError":"..."}`。参照モデルの CLI と同じ 3 分類にそろえる。HTTP のステータスの対応は Q1
- **境界の差分テスト `http_gen_test.go`**: rapid で「正しい要求」と「崩した要求」(キーを消す、`null` にする、`2^32`・`2^64`・負の数・小数・型の違う値・知らないキー) を作り、Go の `NewHTTPHandler` と Lean の参照モデルの CLI に同じ JSON を送り、3 分類と `ok` の中身が一致することを確かめる。Lean の CLI は今の `handleOp` のまま (decode の `shape` → `protocolError`、`invalid` → `invalidInput`)
- 知らないキーの扱いは Q2 (推奨は両側で拒む。Lean の `deriving Api` の `dec` と Go の decode の両方を変える)
- 範囲の外: 認証、ルーティングの自由な宣言 (REST 風のパス)、OpenAPI の出力。必要なら B の後に

### 1-2. 英語の README とチュートリアル
- `README.md`: 何ができるか (仕様の穴探し・Go の型と Handler・差分テスト・合成と故障)、動かし方、最小の例、状態 (実験的、Lean v4.36.0 固定)
- `docs/tutorial.md`: 予約の例 (examples/reservation) を 1 から作る。仕様を書く → `#hunt` で穴を見つけて直す → `go generate` → Handler を書く → `go test` でわざと入れたバグが見つかる → 決済を呼び先にして合成する (examples/shop)
- `docs/reference.md`: DSL の決まり (docs/dsl.md の決まり 1〜9 と型の変換・命題の許可形・JSON の形を、今の実装に合わせて英語で)、codegen の引数、`lgs` の役割
- コードのコメントは今も英語なので手を入れない

### 1-3. examples の配置替え (人間の決定どおり)
```
lean/                 本体の lake package (LeanGoSpec / LeanGoSpecGen / LeanGoSpecTest)
go/                   本体の go module (lgs と、codegen の確かめ用の internal/fixture)
examples/
  lakefile.toml       例の lake package。本体を path で require
  go.mod              例の go module。本体の module を replace で参照
  reservation/        Lean の仕様 + 生成した Go + 手書きの実装とバグ
  payment/
  inventory/
  shop/               shop の系 (予約が決済を呼ぶ)
  store/              store の系 (注文が在庫と決済を呼ぶ)
```
- **本体のテストを本体の fixture で書き直す**: Examples を import している本体のテスト 8 ファイル (`LeanGoSpecTest/{Serve,Reservation,Rules,Hunt,HuntSystem,ServeSystem,Inventory,Store}.lean`) を、`LeanGoSpecTest` の中の小さい仕様で書き直す。確かめたいライブラリの性質ごとに fixture を作る: 表と `Ref` (今の予約の役)、config が行を作る (在庫の役)、呼び先 1 つと 2 つの系と穴 (shop・store の役)。例そのものの振る舞いの確かめ (在庫の参照モデルの返事、store の穴が見つかること、`derive_observer` のエラー) は `examples/` 側のテストに移す
- **大文字・小文字の扱い** (Q5): 推奨は「ディレクトリは Go に合わせて小文字、Lean のモジュールは `lean_lib` の `srcDir` で大文字」。例: `examples/reservation/Reservation.lean` は `[[lean_lib]] name = "Reservation" srcDir = "reservation"` でモジュール `Reservation`、穴を開けた版は `examples/reservation/Reservation/Holes.lean` で `Reservation.Holes`。Go のパッケージは `reservation`。Go は `.go` の無いサブディレクトリを無視するので、同じディレクトリに置ける
- 系の例の Go のパッケージ名は、呼ぶ側のサービスの名前ではなくディレクトリ名 (`shop` / `store`) にする (Go の慣習: パッケージ名 = ディレクトリ名)。codegen の `--go-package` で指定するだけで、codegen の変更は要らない
- 仕様のハッシュは今「同じ root のモジュール」を数えている。例ごとに root が分かれる (`Reservation` / `Shop` …) ので、系の例が呼び先の仕様を変えても、呼ぶ側の Go のハッシュが変わらない。**ハッシュを「同じ package のモジュール」で数えるように直す** (B1 の中で)
- `examples/` の lake package が本体を `require ... path = "../lean"` で参照し、codegen を `lake exe lean-go-spec gen` で呼べること (依存先の実行ファイルを `lake exe` で呼べる) を確かめる。利用者の使い方と同じ形になる

### 1-4. lake package 名の修正
- `lean/lakefile.toml` の `name = "reservation"` を今の名前に合わせて `lean-go-spec` にする (lake がハイフン入りの package 名を受け付けることは確かめた)。例の lake package は `lean-go-spec-examples`

### 1-5. 日本語の実験レポートの扱い (Q3)
- 推奨: `docs/*.md` (design / dsl / phase0・compose・phase1・phase2 のレポートと計画、この計画) を `docs/notes-ja/` に移し、`docs/notes-ja/README.md` (英語 1 段落) で「開発の記録 (日本語)」と説明する。中身は書き換えない (記録として残す)。英語の利用者向けの文書は 1-2 の 3 つ
- 代案: main から消して tag (例 `notes-ja`) にだけ残す / 英訳する (分量が多く、記録としての価値に見合わない)

### 1-6. CI (GitHub Actions)
- `.github/workflows/ci.yml`: elan で `lean-toolchain` の版を入れ、`.lake` をキャッシュし、`lean/` と `examples/` で `lake build` (`#guard` のテストを含む)、`go generate ./...` の後に `git diff --exit-code` (生成物が仕様と一致すること)、`go vet`、`go test ./...`、golangci-lint
- 中身は `scripts/ci.sh` に書き、workflow はそれを呼ぶだけにする。ローカルで同じスクリプトを回して確かめる (push しないうちは GitHub 上では回らない。Q4)
- 検出率の表 (`*-hunt`) は時間がかかる (store で 44 秒) ので、CI の既定では回さず、`workflow_dispatch` で手動で回せる別の job にする

### 1-7. 名前を後から変えやすくする
今、名前が書かれている場所 (数えたもの):
- Go の `lgs` の import path `github.com/kitagry/lean-go-spec/go/lgs` が codegen の 3 ファイルに 4 か所 (`Gen/Test.lean`、`Gen/SystemTest.lean`、`Gen/Model.lean`)
- Lean のライブラリ名 `LeanGoSpec` (モジュール・名前空間・利用者の `import`)、codegen の実行ファイル名 `lean-go-spec` (`go:generate` の行)、lake package 名、Go の module path (`go/go.mod`)、README・文書

やること:
- codegen が出す `lgs` の import path を 1 つの定数 (`Gen/Names.lean` など) にまとめる。生成物のヘッダの `lean-go-spec` の名前も同じ定数から出す
- 例の `go:generate` の行は、codegen を直接書かず `examples/gen.sh` (1 か所) を呼ぶ形にする
- Lean のライブラリ名 (`LeanGoSpec`) と Go の module path は、利用者の書くコードに出るので減らせない。`docs/reference.md` に「名前を変えるときに直す場所」の一覧を置き、B4 の CI のスクリプトに「一覧の外に古い名前が残っていないか」を grep で確かめる手順を足す

### 1-8. ライセンス
- repo の root に `LICENSE` (MIT、著作者は Ryo Kitagawa、2026 年) を置く。README にライセンスの節を足す
- 依存の確かめ: Plausible (Apache-2.0)、rapid (MPL-2.0)、go-cmp (BSD-3-Clause)。どれも依存として使うだけで、写して取り込んではいないので MIT と矛盾しない。README に依存の一覧を書く

## 2. 節目と確かめ方
各節目で `/code-review high --fix` → commit → `task-report.sh`。回帰の確かめは Phase 2・改善 A と同じ: **Go のバグ 16 種が 20/20、バグなしは 0/20、Lean の表 (予約・在庫・shop・store) の検出率が改善 A の数字と同じ、直した版の誤検知 0**。

| 節目 | 中身 | 確かめること |
|---|---|---|
| B1 | 配置替え (1-3)・package 名 (1-4)・ハッシュを package で数える | 本体の `lake build` が Examples 無しで通る。`examples/` で `lake build`・`go generate`・`go test` が通り、生成物の差は import path・パッケージ名・ハッシュだけ。回帰の表 (上) が全部同じ |
| B2 | HTTP の境界 (1-1) | 境界の差分テストが全部の例で通る。**古い緩い decode (今の生成物) に戻すと、境界の差分テストが「キーが無い」「`2^32`」「知らないキー」の要求で落ちる** (テストが穴を見つけられることの確かめ)。回帰の表が同じ |
| B3 | README・チュートリアル・リファレンス (1-2)、日本語の文書の移動 (1-5)、LICENSE (1-8)、名前を書く場所の整理 (1-7) | チュートリアルの手順を空のディレクトリで最初からなぞり、書いてあるとおりに動く (コマンドと出力を貼る)。`lgs` の import path を一時的に別の文字列に変えて生成し直すと、生成物の差がその 1 定数から来るものだけになる |
| B4 | CI (1-6) | `scripts/ci.sh` がローカルで通る。わざと仕様だけ変えて生成し直さないと、`git diff --exit-code` で落ちる。古い名前の grep が一覧の外で何も見つけない。workflow の文法は actionlint で確かめる |

B4 の後、public にしてよいかを人間に確かめて止まる (public にする操作は B に入れない)。

## 3. 見積もり
人間 1 人 + LLM 支援の人日 (Phase 1・2 と同じ基準)。

| 節目 | 人日 | LLM の壁時計 |
|---|---|---|
| B1 配置替え | 2〜3 | 40〜60 分 (本体のテストの書き直しが大半) |
| B2 HTTP の境界 | 3〜5 | 60〜90 分 |
| B3 文書 | 2〜3 | 40〜60 分 (チュートリアルを実際になぞる時間を含む) |
| B3 文書・LICENSE・名前の整理 | +0.5 (1-7・1-8 の分) | +10〜20 分 |
| B4 CI | 1〜2 | 20〜30 分 |
| **合計** | **8.5〜13.5** | **約 3〜4.5 時間** (レビューと回帰の計測を含む) |

Phase 1・2 は見積もりより短く終わった (Phase 2 は 2〜4 時間の見込みに約 55 分)。B は文書とチュートリアルのなぞりが多く、LLM でも短くなりにくいと見る。

## 4. 人間に聞きたいこと
名前・ライセンス・public の時期は決まった (冒頭)。残りは B の中身の判断:
- **Q1. HTTP のステータスの対応をどうするか。** 推奨: 形の崩れと `invalidInput` は 400、それ以外の仕様のエラーは 422 にまとめ、本体は 3 分類の JSON (仕様のエラーの名前は本体で区別する)。代案: 仕様にエラーごとのステータスを宣言させる (DSL の変更が要る)
- **Q2. 知らないキーを両側で拒んでよいか。** 推奨は「拒む」(打ち間違いのキーが黙って無視されない)。Lean の `deriving Api` の decode も変わるので、参照モデルの CLI も知らないキーで `protocolError` を返すようになる
- **Q3. 日本語の実験レポートは `docs/notes-ja/` に移して残す形でよいか。** (推奨)。代案は main から消して tag にだけ残す
- **Q4. CI は public にする前 (private のうち) から GitHub Actions で回すか。** 回すなら phase2 ブランチ (か main) の push が要る。回さないなら、B4 はローカルの `scripts/ci.sh` と actionlint までで止める
- **Q5. 例のディレクトリは小文字、Lean のモジュールは大文字 (`srcDir` で分ける) でよいか。** (推奨)。代案は Lean のモジュールも小文字 (`reservation.Spec`)。Lean の慣習 (モジュールは大文字始まり) から外れる
- **Q6. Go の module の位置は今の `go/` (import path `.../lean-go-spec/go/lgs`) のままでよいか。** (推奨: 名前を変えるときに一緒に考え直す)。代案は repo の root に go.mod を置く (`.../lean-go-spec/lgs` と短くなるが、root に Go のファイルが増える)
