# lean-go-spec design メモ (v2, 2026-12-12)

v1 (選択肢を広げていた段階) は `design-v1.md` に残してある。

## 前提 (人間と合意済み)
| # | 決まったこと |
|---|---|
| 1 | 生成するのは **型** (と handler の interface・テスト)。実装の自動生成はしない |
| 3 | 実装は人間が手書き。テストを仕様から生成して実装に当てる |
| 4 | 一番の心配は **仕様そのものの穴** (ルール同士の矛盾、操作列で不変条件が壊れる)。実装のずれは二番目 |
| 5 | 新規の実験的なプロダクト。既存の仕様や API は無い |
| 6 | **OSS** として他人にも使ってもらう。Lean の流行を考えると、利用者に Lean を書かせるのは壁ではないかもしれない |
| 7 | 仕様は **Lean の DSL** で書く |

一言で: **「Lean で API の仕様を書くと、仕様の穴を自動で探して (必要なら証明して)、Go の型・handler の interface・テストを生成するライブラリ」**。

## 全体像
```
 Lean (利用者が書く)                          Go (生成 + 利用者が書く)
┌───────────────────────────┐
│ 仕様 DSL                   │   codegen    ┌──────────────────────────────┐
│  - エンティティ (型+不変条件) │ ───────────▶ │ types_gen.go     型 + NewX 検証 │
│  - 操作 (状態遷移関数)       │              │ api_gen.go       Handler interface│
│  - 不変条件                 │              │ spec_gen_test.go rapid 状態機械  │
└──────────┬────────────────┘              └──────────────┬───────────────┘
           │                                              │ 利用者が実装
   穴探し・証明 (Lean 内)                            handler.go (手書き)
   1. decide / #eval                                      │
   2. Plausible で反例探し                                 │
   3. 証明 (任意)                                          │
           │                                              │
           └──── lake build ──▶ 参照モデル CLI ◀── JSON ───┘ 差分テスト
```

役割の重み (前提 4 を反映):
1. **仕様の穴探し** (Lean 内で完結) — 本命
2. **型・interface の生成** — 仕様と実装の入口を一致させる
3. **差分テスト** (Go 実装 対 Lean 参照モデル) — 実装のずれを見る。二番目

## DSL のイメージ (たたき台)
予約 API を例にする。実際の構文は実験で決める。

```lean
-- エンティティ: 不変条件つきの型
structure Capacity where
  val : UInt32
  h   : val ≤ 1000          -- Go では NewCapacity の検証になる

inductive Status | pending | confirmed | cancelled | refunded

structure Reservation where
  id     : String
  seats  : UInt32
  status : Status

structure State where
  capacity     : Capacity
  reservations : List Reservation

-- 操作: 状態遷移関数。エラーも仕様の一部
inductive ApiError | soldOut | notFound | invalidTransition

def confirm (s : State) (id : String) : Except ApiError State := ...
def cancel  (s : State) (id : String) : Except ApiError State := ...
def refund  (s : State) (id : String) : Except ApiError State := ...

-- 不変条件
def seatsWithinCapacity (s : State) : Prop :=
  ((s.reservations.filter (·.status == .confirmed)).map (·.seats.toNat)).sum ≤ s.capacity.val.toNat

-- 穴探し: 全操作が不変条件を保つか
--   1. Plausible で操作列をランダムに作って反例を探す
--   2. 反例が無ければ theorem として証明 (任意)
theorem confirm_preserves :
    seatsWithinCapacity s → confirm s id = .ok s' → seatsWithinCapacity s' := ...
```

属性 (`@[api_entity]`, `@[api_op]`, `@[api_invariant]` など) で印を付け、codegen がその印を集める形を想定。

## 最小実験の計画
### 題材
**予約 API** (作成・確定・取消・返金)。状態遷移とお金が絡み、穴を仕込みやすい。
- 不変条件の例: 確定済みの座席数が定員を超えない / 返金は 1 回だけ / 返金は支払い済みのものだけ / 取消済みは確定できない
- 仕込む穴の例: 「確定後の取消を許す」+「取消で返金する」+「返金後の再確定を許す」→ 二重返金と定員超過が起きる

### Phase 0: 生成器なしで価値を確かめる (3〜5 人日)
生成器を作る前に、「Lean で仕様を書くと本当に穴が見つかるか」「Go と繋ぐと何が嬉しいか」を手作業で確かめる。
1. 予約 API の仕様を Lean で書く (DSL は作らず、普通の Lean で)
2. 穴を仕込み、`decide` / Plausible / 証明のそれぞれで見つかるか、何分かかるかを記録する
3. 参照モデルを `lake build` で JSON 入出力の CLI にする
4. Go の型・interface・rapid の状態機械テストを **手で** 書く (= 生成器が出すべきものの見本)
5. Go の実装を手で書き、わざとバグを入れ、差分テストで見つかるかを確かめる
6. (比較用、任意) 同じ仕様を Quint で書き、穴の見つけやすさを比べる

**判断ポイント**
- 仕様の穴が Plausible で自動で見つかるか。見つからず証明が必須なら、利用者の負担が想定より重い → DSL の設計を見直す
- 現実的な不変条件のうち、Go の検証コードに訳せる形 (下の c) に収まるものがどれだけあるか

### Phase 1: 生成器の MVP (2〜4 週間、下の見積もり参照)
Phase 0 で手書きした Go コードを、生成器が出せるようにする。生成結果を手書き版と diff して確かめる。

### Phase 2: 評価
- 2 つ目の題材 (例: 在庫の引当) で DSL と生成器を使い、Phase 0 の書き味と比べる
- OSS として出せる形か (エラーメッセージ、ドキュメント、Lean のバージョン追従) を判断する

## Lean→Go 生成器を自作する範囲と見積もり
前提: 人間 1 人 + LLM 支援。Lean のメタプログラミングに慣れていなければ ×1.5 程度。

### 作るもの
| 部品 | 内容 | 見積もり | 難所 |
|---|---|---|---|
| a. 宣言の収集 | 属性付きの structure / inductive / def を `Environment` から集める | 1〜2 日 | Lean のメタプログラミング API の習得 |
| b. 型の変換 | structure→struct、enum 的な inductive→定数、データ付き inductive→sealed interface、`Option`→ポインタか `Optional[T]`、`List`/`Array`→slice、`String`/`Bool`/`UInt*`/`Int*` | 2〜3 日 | 直和型の表し方を決めること |
| c. 不変条件→検証付きコンストラクタ | 部分型や structure 内の命題を `NewX(...) (X, error)` に変換 | 2〜4 日 | **任意の命題は Go に訳せない** → 比較・長さ・論理演算など許可した形だけ訳し、それ以外はエラーにする |
| d. 操作→Handler interface | `State → Input → Except ApiError Output` から Go のメソッドと error 型を作る | 1〜2 日 | State を Go 側の interface に見せない設計 |
| e. JSON の一致 | Lean の `ToJson`/`FromJson` と Go の `encoding/json` で同じ表現にする | 1〜2 日 | inductive の JSON 表現。ずれると差分テストが全部壊れる |
| f. 参照モデル CLI | 操作列を JSON Lines で受けて結果を返す main を生成 | 1〜2 日 | プロセス起動のコスト (1 プロセスで多数の操作を処理する) |
| g. rapid テストの生成 | 操作ごとの入力生成器と、Handler と参照モデルに同じ操作を投げて比べる状態機械 | 3〜4 日 | 不変条件を満たす入力を生成すること |
| **合計** | | **11〜19 人日 (約 2〜4 週間)** | |

Phase 0 (3〜5 人日) と合わせて、**MVP までおよそ 3〜5 週間**。

### MVP でやらないこと
- 任意の Lean 関数の Go への変換 (実装生成。前提 1 で不要)
- DB・時間・並行性のモデル化 (状態は Lean の値として持つだけ)
- OpenAPI の出力 (あると便利だが後回し。b・d の後に足せる)
- cgo で Lean のコードを直接リンクする方式 (Cedar に近く速いが重い。まず CLI 経由)

### 技術的なリスク
| リスク | 内容 | 対策 |
|---|---|---|
| 数値の意味の違い | Lean の `Nat`/`Int` は上限なし、Go は固定幅 | DSL では `UInt64` などの固定幅を使わせる。`Nat` はエラーにするか、上限チェック付きで訳す |
| 文字列の意味の違い | Lean の `String.length` はコードポイント数、Go の `len` はバイト数 | 長さの制約は `utf8.RuneCountInString` に訳す |
| Lean のバージョン追従 | Lean は毎月リリースされ、メタプログラミング API も変わる | toolchain を固定し、追従は CI で確かめる。OSS としての保守コストになる |
| Plausible の限界 | 深い操作列で起きる反例を見逃すかもしれない | Phase 0 で確かめる。足りなければ自前の操作列生成器か Quint との併用 |
| 不変条件の訳せる範囲 | 利用者の命題の多くが訳せないと、型生成の価値が下がる | Phase 0 で、現実の不変条件が許可形にどれだけ収まるかを数える |
| 既存プロジェクトとの重複 | 似たものが既にあるかもしれない | 実装前に「Lean + API 仕様 + codegen」の OSS を改めて調べる (v1 のサーベイでは見つからず) |

## 次の判断 (人間)
- Phase 0 に進むか、repo を作るか (ACTIONS 8)

## サーベイ (v1 から引き継ぎ)
2026-12-12 時点。subagent の調べ。URL は未検証のものを含む (特に 2026 年の arXiv)。

### 結論の要点
- **Lean→Go のコード生成は無い**。Lean の公式バックエンドは C のみ。Rocq の extraction も Go 非対応。Dafny は Go を出せるが、`_dafny.Int` などのランタイム依存があり、Go らしくないので本番には向かない → 「型までしか生成しない」という人間の見立ては、調べた結果とも合う
- **Lean の仕様 + 別言語の実装 + 差分テスト (Cedar 方式) は実績がある**。Cedar は Lean モデルと Rust 実装に毎晩約 1 億件を流し、証明で 4 件、差分テスト/PBT で 21 件のバグを見つけた。Lean モデルの実行は Rust と同程度の速さ (5μs 対 7μs)。**差分テストのほうがバグを多く見つけている**点は、「テストが本体」の整理を裏付ける
- **Go での前例は TLA+ 側にある** (etcd raft の trace validation)。Lean と Go の組み合わせで Cedar 方式をとった事例は見つからなかった
- **LLM に証明させるのは Lean が一番難しい**: vericoding ベンチの成功率は Dafny 82%、Verus 44%、Lean 27% (2025-09)。証明を LLM 任せにする前提なら、Lean は不利

### ツール別
| 分類 | ツール | 状況 | 今回との関係 |
|---|---|---|---|
| Go を直接検証 | Gobra (ETH) | 活発 (2026-02) | Go に注釈を書いて検証する。ドメインロジックの一部なら候補 |
| Go を直接検証 | Goose/Perennial (MIT) | `lean` ブランチで Lean 4 + iris-lean に移植されている | 分離論理なので重い。参考扱い |
| Go→Lean | Aqueduct (2026-10) | LLM で Go などを Lean に移植し、差分テストで確かめる | 「既存の Go から Lean の仕様を起こす」向き。未確認 |
| 他言語→Go | Dafny の Go バックエンド | 公式 | 参照実装としてなら使える |
| Lean のテスト | Plausible | 活発。ADT の生成器を derive できる | 定理を証明する前に、反例が無いか確かめる |
| Lean のテスト | Chamelean | 研究 | 帰納的関係から生成器を作る |
| Go の PBT | rapid v1.3.0 (2026-03) | 活発。shrink と状態機械に対応 | 第一候補。testing/quick は凍結、gopter は停滞 |
| モデル→テスト | Quint (`quint run --mbt` + ITF) | Go の connector は無い | ITF を再生する部分を自作すれば使える |
| モデル→テスト | P / PObserve | 生成先は C#/C | 本番ログの検査に使える |
| LLM×検証 | Verina, CLEVER, vericoding, AlphaProof Code (2026-11) | 研究・製品が増えている | Go を対象にしたものは Aqueduct 以外に無い |

### 最小実験への反映
- 差分テストは「Lean のモデルを `lake build` で CLI にする → rapid が作った入力を JSON で渡す → Go 実装の出力と比べる」で組める。新しい道具は要らない
- 自作が必要なのは、(a) Lean の型から Go の struct と検証付きコンストラクタを作る生成器、(b) Lean の定理を rapid のプロパティにする変換 (最初は手書きか LLM)

