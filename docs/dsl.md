# DSL と生成器の構成 (Phase 1 の設計案)

2026-12-12。Phase 1 (生成器の MVP、範囲 A+) の実装に入る前に、DSL の決まりと生成器の構成を決めるための文書。docs/design.md (合意事項)、docs/phase0-report.md、docs/compose-report.md の学びを出発点にしている。**末尾の「判断が要る点」に人間の答えが要る**。

範囲 (人間が決めたこと):
- 単体の生成器 (部品 a〜i) + 合成の最初の版 (j 相手の参照モデルのアダプタ / k 故障の層 / m 全体の不変条件)。l の Go 側 (合成モデルとの比較) は後回し
- サービス間の通信は同期 (gRPC/HTTP 相当) だけ。非同期は DSL の決まりで拡張の余地を残す
- 1 チーム・1 repo。外向きのモデルの切り出しと Lean パッケージでの配布は入れない
- 証明は任意で、生成器の対象外

## 方針の要点
1. **利用者が書くのはふつうの Lean**。新しい構文 (マクロで作る独自の書き方) は作らない。印は「型」(`Ref α`, `Table α`) と `deriving Api` と、サービスをまとめる 1 つの値 (`@[api_service]`) で付ける。証明を書く人が、ふつうの Lean の補題をそのまま使えるようにするため (Phase 0 で `List.set` / `getElem?` の補題が効いた)
2. **Lean 側の生成物はテキストを出さず、Lean の中で作る** (deriving handler とライブラリ関数)。参照モデル CLI は `def main := LeanGoSpec.serve service` の 1 行になる (部品 f はライブラリになる)
3. **Go 側の生成物は、Lean の実行ファイル (`lean-go-spec gen`) が利用者のモジュールを import し、`Environment` から読んで出す**
4. **JSON の形は生成器が両側で決める**。Lean の `deriving ToJson` の形 (文字列とオブジェクトが混ざる、引数名が出る) に Go を合わせるのをやめ、Go で素直に読める形を Lean 側の `deriving Api` で作る (部品 e が軽くなる)
5. **全体の不変条件は Go に訳さず、Go が観測した値を Lean の CLI に送って Lean の定義で評価する** (部品 m)。訳し間違いが起きず、Lean の穴探しと Go のテストが同じ定義を使う

## DSL の書き味

### 例 1: Phase 0 の予約 (単体)
Phase 0 の `lean/Reservation/Types.lean` + `Spec.lean` (約 180 行) を DSL で書き直したもの。完全ではない。

```lean
import LeanGoSpec
open LeanGoSpec

namespace Reservation

def maxCapacity : Nat := 1000
def maxSeats : Nat := 10

/-! ## エンティティ: Prop のフィールドを持つ structure。Go では NewX の検証になる -/

/-- 定員。 -/
structure Capacity where
  val : Nat
  h : val ≤ maxCapacity
  deriving Api

/-- 1 件の予約の席数。 -/
structure Seats where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ maxSeats
  deriving Api

inductive Status | pending | confirmed | cancelled | refunded
  deriving Api

/-! ## 状態: Go には出ない。payments / refunds は仕様の中だけの値 (ghost) -/

structure Reservation where
  seats : Seats
  status : Status
  payments : Nat
  refunds : Nat

structure State where
  capacity : Capacity
  reservations : Table Reservation      -- id は連番 (Table が振る)

/-! ## 操作 -/

inductive ApiError | invalidInput | notFound | soldOut | invalidTransition
  deriving Api

structure ReservationView where
  id : Ref Reservation
  seats : Seats
  status : Status
  deriving Api

/-- 操作の引数はエンティティ型か参照。生の Nat は受けない。 -/
inductive Op
  | create (seats : Seats)
  | confirm (id : Ref Reservation)
  | cancel (id : Ref Reservation)
  | refund (id : Ref Reservation)
  | get (id : Ref Reservation)
  deriving Api

/-- 操作ごとの返り値の型。Go の Handler のメソッドの返り値になる。 -/
abbrev Op.Resp : Op → Type
  | .create _ => Ref Reservation
  | .get _ => ReservationView
  | _ => Unit

def confirmedSeats (s : State) : Nat :=
  s.reservations.rows.foldl (fun n r => if r.status = .confirmed then n + r.seats.val else n) 0

def step (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .create seats =>
    let (t, id) := s.reservations.insert ⟨seats, .pending, 0, 0⟩
    return ({ s with reservations := t }, id)
  | .confirm id => do
    let r ← s.reservations.find id |>.toExcept .notFound
    match r.status with
    | .pending =>
      if confirmedSeats s + r.seats.val ≤ s.capacity.val then
        return ({ s with reservations := s.reservations.set id
                    { r with status := .confirmed, payments := r.payments + 1 } }, ())
      else throw .soldOut
    | _ => throw .invalidTransition
  | .cancel id => ...
  | .refund id => ...
  | .get id => do
    let r ← s.reservations.find id |>.toExcept .notFound
    return (s, ⟨id, r.seats, r.status⟩)

/-! ## 不変条件: Bool の関数。名前は反例の表示と Go のエラーに出る -/

def seatsWithinCapacity (s : State) : Bool := confirmedSeats s ≤ s.capacity.val
def refundOnlyPaid (s : State) : Bool := s.reservations.rows.all fun r => r.refunds ≤ r.payments
-- refundAtMostOnce, cancelledNeverPaid も同じ形

/-! ## サービスとしてまとめる。codegen はここから辿る -/

@[api_service]
def service : Service where
  name := "reservation"
  Config := Capacity                  -- 初期状態の引数 (rapid / Plausible が生成する)
  init c := ⟨c, .empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step
  invariants := [
    inv "I1" seatsWithinCapacity, inv "I2" refundOnlyPaid,
    inv "I3" refundAtMostOnce, inv "I4" cancelledNeverPaid ]

end Reservation
```

参照モデル CLI (`lean/Examples/ReservationMain.lean`):
```lean
import Examples.Reservation
def main : IO UInt32 := LeanGoSpec.serve Reservation.service
```

穴探し (Plausible に依存するので、仕様のライブラリとは別のモジュール):
```lean
import Examples.Reservation
import LeanGoSpec.Hunt

#hunt Reservation.service (cases := 1000)
-- 出力の例 (穴 H3 を開けた場合):
--   I3 refundAtMostOnce が破れた (縮めた後 5 操作)
--     config: capacity 0
--     create 1; confirm #0; refund #0; confirm #0; refund #0
```

Phase 0 との違い:
- `Op.create` の引数が `Nat` から `Seats` になった。入力の検証は JSON の decode で両側 (Lean の `FromJson` と Go の `NewSeats`) が同じ規則で行い、`step` には検証済みの値しか来ない。不正な値は `invalidInput` になる (決まり 3)
- id はリストの位置を手で扱うのをやめ、`Table` / `Ref` に任せる (決まり 1・2)
- `Response` の直和型をやめ、`Op.Resp` で操作ごとの返り値の型を書く (判断が要る点 Q4)
- `violations` や `Decidable` の instance は書かない。不変条件は最初から `Bool` で書き、名前は `inv "I1"` で付ける

### 例 2: compose の予約 + 決済
compose の `lean/Payment.lean` + `lean/Compose.lean` (約 390 行) を書き直したもの。合成の部分 (送信中のメッセージ、故障のイベント、`deliver` など) は利用者が書かず、ライブラリの `System` が持つ。

```lean
namespace Payment

structure Amount where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ 100
  deriving Api

/-- 冪等キー。呼ぶ側が決める。 -/
structure Key where
  res : Nat
  attempt : Nat
  deriving Api

inductive EntryStatus | charged | refunded | voided
  deriving Api

structure Entry where
  key : Key
  amount : Nat          -- voided の行は 0
  status : EntryStatus
  deriving Api

/-- 台帳: 行を消さない (Table には削除が無い)。 -/
structure State where
  entries : Table Entry

inductive ApiError | invalidInput | voided
  deriving Api

inductive RefundOutcome | refunded | voided
  deriving Api

inductive Op
  | charge (key : Key) (amount : Amount)
  | refund (key : Key)
  | ledger                         -- 状態を読む操作 (決まり 4)
  deriving Api

abbrev Op.Resp : Op → Type
  | .charge .. => Nat
  | .refund _ => RefundOutcome
  | .ledger => List Entry

def step (s : State) : (op : Op) → Except ApiError (State × op.Resp) := ...

@[api_service]
def service : Service where
  name := "payment"
  Config := Unit
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step

end Payment

namespace Shop.Reservation

inductive Status | pending | paying | confirmed | refunding | refunded | cancelled
  deriving Api

structure Res where
  amount : Payment.Amount
  status : Status
  attempt : Nat

structure State where
  reservations : Table Res

-- Op / Op.Resp / ApiError / ResView は例 1 と同じ形なので略

def key (id : Ref Res) (r : Res) : Payment.Key := ⟨id.idx, r.attempt⟩

/-- 利用者の操作。相手に送る要求を 3 つ目の値で返す (送る形)。 -/
def step (s : State) : (op : Op) → Except ApiError (State × op.Resp × List Payment.Op)
  | .confirm id => do
    let r ← s.reservations.find id |>.toExcept .notFound
    match r.status with
    | .pending =>
      return (s.setRes id { r with status := .paying }, (), [.charge (key id r) r.amount])
    | .paying => return (s, (), [.charge (key id r) r.amount])   -- 再送は同じキー
    | _ => throw .invalidTransition
  | ...

/-- 相手の返事を受ける形。返事には元の要求が付いてくるので、それで照合する。 -/
def onReply (s : State) : (out : Payment.Op) → Except Payment.ApiError out.Resp →
    State × List Payment.Op
  | .charge k _, .ok _ => (s.whenStatus k.res .paying (·.status := .confirmed), [])
  | .charge k _, .error _ => (s.whenStatus k.res .paying (·.status := .pending), [])
  | .refund k, .ok _ => (s.whenStatus k.res .refunding (·.status := .refunded), [])
  | _, _ => (s, [])

/-- 返事を待っている要求がタイムアウトした。再送するかどうかを決める。 -/
def onTimeout (s : State) (out : Payment.Op) : State × List Payment.Op := ...

/-- 再起動で何が残るか (決まり 6)。直した版は全部残る。
穴 (b) は `paying` を `pending` に戻す関数で書ける。 -/
def restart (s : State) : State := s

@[api_service]
def service : Service where
  name := "reservation"
  Config := Unit
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  calls := .rpc Payment.service          -- 同期の呼び出し (決まり 9)
  step := step
  onReply := onReply
  onTimeout := onTimeout
  restart := restart

end Shop.Reservation

namespace Shop

/-- 全体の不変条件を書く「観測できる状態」。Go のテストでも同じ値を集められるものだけを置く。 -/
structure Obs where
  reservations : List ResView      -- 予約の get を全部の id に
  ledger : List Payment.Entry      -- 決済の ledger を 1 回
  deriving Api

def atMostOneCharge (o : Obs) : Bool := ...
def chargedOnlyIfPaid (o : Obs) : Bool := ...
def confirmedIsCharged (o : Obs) : Bool := ...

@[api_system]
def shop : System where
  services := [Reservation.service, Payment.service]
  Obs := Obs
  observe := [.getAll Reservation.service .get, .query Payment.service .ledger]
  invariants := [
    inv "J1" atMostOneCharge, inv "J2" chargedOnlyIfPaid, inv "J3" confirmedIsCharged ]

end Shop

#hunt Shop.shop (cases := 1000)
-- 利用者の操作に加えて、deliver / drop / dup / timeout / restart のイベントを混ぜたシナリオを作る
```

compose との違い:
- 合成モデル (`Compose.lean` の `Msg` / `Event` / `deliver` / `drop` / `dup` / `crash`) は利用者が書かない。`LeanGoSpec.System` が、`step` が返した要求を送信中のメッセージに積み、`onReply` / `onTimeout` / `restart` を呼ぶ
- 金額を `Amount` (1 以上) にしたので、`invalidAmount` は `invalidInput` にまとまる。compose の証明で `sinv` が帰納的でなかった原因 (金額 0 の要求) は、型で起きなくなる
- 全体の不変条件は `State` ではなく `Obs` の上に書く。Lean の穴探しは「合成した状態 → `Obs`」を通して評価し、Go のテストは Handler と相手のアダプタから `Obs` を集めて評価する。**同じ定義が両側で使われる**
- `Obs` で書けない性質 (ghost state の上の性質) は、各サービスの `invariants` に書く (Lean の穴探しだけで使う)

## 決まり

### 1. 参照の印: `Ref α`
- `Ref α` は「`Table α` の中の 1 行への参照」。中身は `idx : Nat`
- 操作の引数や返り値で、既存のエンティティを指すものは `Ref α` にする (生の `Nat` にしない)
- 生成器 (Plausible と rapid) は `Ref α` を「既存の id + 存在しない id を 1 つ」から選ぶ。Phase 0・compose で検出率を分けた情報で、ここから機械的に取れる
  - Lean (Plausible): 状態を見ずに `0..refRange` (既定 3) から選ぶ。シナリオの生成を状態に依存させないほうが縮めが安定するため
  - Go (rapid): 返り値で受け取った `Ref` を覚えておき、そこから選ぶ (+ 存在しない id)
- Go では `<α>ID` (`type ReservationID uint32`) になる

### 2. id は連番: `Table α`
- `Table α` は行のリストで、`insert` が末尾に足して `Ref α` (= 位置) を返す。`find` / `set` / `rows` を持つ。**削除は無い**
- id が位置なので、Phase 0 の証明で使った `List.set` / `getElem?` の補題がそのまま使える。Go の実装も連番にすれば JSON で一致する
- 1 つの状態の中で、同じ `α` の `Table` は 1 つだけ (`Ref α` がどの Table を指すかを型で決めるため)
- 削除したいときは、状態の名前 (`cancelled` など) で表す。これが台帳の決まり (5) にもなる

### 3. 操作の引数はエンティティ型
- `Op` の構築子の引数に使えるのは: エンティティ (Prop のフィールドを持つ structure)、`Ref α`、`deriving Api` した structure / inductive、`String` / `Bool`、それらの `List` / `Option`
- **生の `Nat` / `Int` は引数に使えない** (codegen がエラーにする)。範囲のある値はエンティティにする。範囲の無い数 (冪等キーの `attempt` など) は、範囲の無いフィールドだけを持つ structure に包む
- `ApiError` には `invalidInput` という構築子が必須。CLI は、`Op` の JSON の形は合っているがエンティティの検証で落ちたときに `invalidInput` を返す。`step` には検証済みの値しか来ない
- Go の Handler は検証済みの型 (`Seats`) を受ける。不正な値は `NewSeats` が弾き、テストは「`NewSeats` が弾く ⇔ Lean が `invalidInput` を返す」を確かめる (Phase 0 の補足と同じ分担)

### 4. 状態を読む操作
- `Table α` を持つサービスは、`get (id : Ref α)` のように 1 行を読む操作を持つことを推奨する。codegen は、`Ref α` を引数に取り `Ref α` 以外を返す操作が無い Table を警告する
- 理由: Phase 0 の `refundToCancelled` は get が無いと見つけにくかった。合成では、全体の不変条件を Go 側で確かめるのに要る (`Obs` の材料)
- 返り値は View (状態の一部を写した structure) にする。ghost のフィールド (`payments`) は View に入れない

### 5. 台帳
- お金 (や個数) の動きは、回数のカウンタではなく **`Table` の行** として持つ。行の状態を変えてもよいが、行は消さない (`Table` に削除が無いので自然にそうなる)
- 台帳は読む操作 (`ledger`) で見せる。見せれば全体の不変条件を `Obs` で書け、Go のテストで直接確かめられる (compose の J1〜J3)。見せない台帳 (Phase 0 の `payments` / `refunds`) は Lean の穴探しだけで確かめる
- これは型で強制しない指針。文書と例で示す

### 6. 永続化の印
- サービスの状態は **既定で全部残る** (再起動しても変わらない)
- 残らないものは `restart : State → State` で書く (既定は `id`)。compose の穴 (b) のように「`paying` だけが失われて `pending` に戻る」といった値ごとの規則もこれで書ける
- よくある形 (フィールドごとメモリにしか無い) のために `Volatile α` を用意し、`restart` を省略すると `Volatile` のフィールドを `default` に戻す
- Lean の合成モデルでは `restart svc` がイベントの 1 つになる。Go のテストでの再起動 (Handler を作り直して永続層を引き継ぐ) は MVP では作らない

### 7. メッセージの id
- 合成モデルの送信中のメッセージに `MsgId = { call : Nat, dir : req | resp }` を振る。`call` は送った順の連番で、返事は要求と同じ `call` を持つ
- 故障のイベントは id で指す: `deliver m` / `drop m` / `dup m` / `timeout call`。指す先が無いイベントは何もしない (compose と同じ)
- compose では送信中のリストの位置で指していて、Go 側で位置を数える必要があった。id にすれば Go の故障の層が呼び出しごとに連番を振るだけで済む。l の Go 側 (合成モデルとの比較) を後で足すときにも、この対応がそのまま使える
- Plausible の生成器は、メッセージの id を「シナリオを作りながら送信中の id から選ぶ」。エンティティの `Ref` と違い、ネットワークの状態は操作の列から決まるので、状態を見て選ばないとほとんどが空振りになる (compose の naive の結果)

### 8. 送る / onReply の形
- 他のサービスを呼ぶサービスの `step` は `State × op.Resp × List Out` を返す (`Out` は相手の `Op`)。モデルは相手を直接呼ばない。送った要求の行方は `System` が決める
- 返事は `onReply : State → (out : Out) → Except E out.Resp → State × List Out` で受ける。返事に元の要求が付いてくるので、冪等キーなどで照合する
- タイムアウトは `onTimeout : State → Out → State × List Out` (再送するなら同じ要求を返す)。compose の `retry id` を、「どの要求がタイムアウトしたか」で受ける形に一般化した
- 結果が分からない間の状態 (`paying` / `refunding`) は、状態の名前として持たせる。持たせないと全体の不変条件が書けない (compose の J2)
- **同期 API と非同期のモデルのずれ**: Go の Handler は相手の返事を待って戻るが、モデルの `step` は「送った」で終わる。利用者の操作の返り値は「受け付けた」までにして、結果は読む操作で見る (compose の決め方)
- 呼ぶ先が 1 つのサービスなら `calls := .rpc Payment.service`。複数なら `Out` を「呼び先ごとに 1 構築子」の inductive にする (判断が要る点 Q5)

### 9. 非同期を後から足せる余地
- `calls` の値を、通信の種類を表す inductive にしておく: 今は `rpc` だけ。後で `queue (props : ChannelProps)` を足す
- `ChannelProps` は「少なくとも 1 回届く」「キーごとの順序」などの性質。`System` はこの性質から、生成する故障のイベントを決める (返事が無い / `dup` を出す / キーごとに `deliver` の順を守る)
- メッセージは `req` / `resp` の 2 方向で表しているので、キューは「`resp` の無い `req`」として同じ仕組みに乗る。`onReply` の代わりに、受ける側の `onMessage` を足す
- outbox / saga は、永続化 (6) と `restart` のイベントで表せる見込み (design.md の論点)。MVP では作らない

## 印と、codegen が読むもの

| 印 | 書く場所 | Lean 側で起きること | codegen (Go) が読むもの |
|---|---|---|---|
| `deriving Api` | structure / inductive | `ToJson` / `FromJson` (決めた形、エンティティは検証つき) / `DecidableEq` / `Repr` / エンティティなら `X.mk?` | 型の形 (フィールド・構築子・引数の型)、Prop のフィールドの式、doc comment |
| `Ref α` / `Table α` | 型として | 参照を選ぶ生成器 | `Ref α` → `<α>ID` 型、参照の情報 (rapid の生成器) |
| `Volatile α` | 状態のフィールドの型 | 既定の `restart` | 読まない (Go の状態は利用者のもの) |
| `@[api_service]` | `Service` の値 | 登録だけ (codegen が見つけるため) | `name`、`Config` / `Op` / `Resp` / `Error` の型、`calls` (呼び先)、`invariants` の名前 |
| `@[api_system]` | `System` の値 | 登録だけ | `services`、`Obs` の型、`observe` (Obs のフィールドをどの読む操作で集めるか)、`invariants` の名前 |
| `#hunt` | 穴探しのモジュール | Plausible の `Arbitrary` / `Shrinkable` を作って回し、破れた不変条件の名前と縮めた反例を出す | 読まない |

codegen が辿る順: `@[api_service]` / `@[api_system]` の値 → その型のフィールド → そこから届く型 (`Op` の引数、`Op.Resp` の各値、View、Config)。**`Op` と `Op.Resp` から届かない型 (状態や ghost の値) は Go に出ない**。属性を型ごとに付けさせないのは、付け忘れと付けすぎを防ぐため。

### 型の変換
| Lean | Go |
|---|---|
| `Nat` (エンティティの中で上限がある) | 上限が入る最小の幅 (`uint32` / `uint64`) |
| `Nat` (上限が無い) | `uint64` (判断が要る点 Q6) |
| `Int` | `int64` |
| `String` / `Bool` | `string` / `bool` |
| `List α` / `Option α` | `[]T` / `*T` |
| `Ref α` | `<α>ID` (`uint32`) |
| エンティティ | 非公開フィールドの struct + `NewX(...) (X, error)` + 値を読むメソッド |
| 引数の無い構築子だけの inductive | `string` の型 + 定数 |
| 引数のある構築子を含む inductive | sealed interface (非公開メソッドを持つ interface) + 構築子ごとの struct |
| `Unit` (`Op.Resp` の値として) | 返り値なし (`error` だけ) |

### エンティティの命題 (部品 c)
Go に訳せる形: `≤ < = ≠ ∧ ∨ ¬`、数のリテラル、数を返す定数の `def` (Go の定数になる)、`String.length` (`utf8.RuneCountInString`)、`List.length` (`len`)。Prop のフィールド 1 つが Go の検証 1 つになり、破れた規則の名前 (フィールド名と式) をエラーに入れる (Phase 0 の `ValidationError` と同じ)。これ以外の形は codegen がエラーにして、どのフィールドかを示す。

### JSON の形 (部品 e)
`deriving Api` が Lean 側に、codegen が Go 側に、同じ形を作る。
- 引数の無い構築子だけの inductive: 文字列 (`"pending"`)
- 引数のある構築子を含む inductive: 常にオブジェクト `{"$tag":"charge","key":{...},"amount":3}`。引数の無い構築子も `{"$tag":"ledger"}`
- structure: フィールド名をキーにしたオブジェクト。エンティティはフィールドが 1 つなら値そのもの (`3`)、2 つ以上ならオブジェクト
- `Ref α`: 数 (`2`)
- `Option`: `null` か値
- Phase 0 の derive の形 (`{"created":{"id":2}}` と `"ok"` が同じ型に混ざる、`{"reservation":{"r":{...}}}` のように引数名が出る) は使わない。Go 側の decode が型ごとの手書き (約 40 行 / 型) にならず、`$tag` を見て分けるだけになる

## 生成物の一覧

### Lean 側 (テキストを出さない。ライブラリとコマンド)
| 生成物 | 作り方 | 部品 |
|---|---|---|
| `LeanGoSpec` ライブラリ | `Ref` / `Table` / `Volatile` / `Service` / `System` / `inv`、`System` の合成の意味 (送信中のメッセージ、`deliver` / `drop` / `dup` / `timeout` / `restart`) | n, l |
| JSON の instance・`X.mk?` | `deriving Api` の handler | e, c |
| 参照モデル CLI | `LeanGoSpec.serve service` / `LeanGoSpec.serveSystem shop` (JSON Lines、Phase 0 のプロトコルに仕様のハッシュの確認と、`System` 用の `check` を足す) | f, m |
| Plausible の生成器 | `#hunt` が `Arbitrary` / `Shrinkable` を作る。シナリオ (Config + 操作・イベントの列) を 1 つの値で作り、参照を知った生成器で値を選び、どの不変条件が破れたかを出す | h, i |

CLI の要求 (Phase 0 の形を引き継ぐ):
- `{"hello":{}}` → `{"ok":{"specHash":"..."}}`。Go の生成物に埋めたハッシュと違えば、テストを止めて「`lake build` を忘れていないか」と出す (Phase 0 の気づき)
- `{"reset":<Config>}` / `<Op>` → `{"ok":<Resp>}` / `{"error":<ApiError>}` / `{"protocolError":"..."}`
- System の CLI は加えて `{"check":<Obs>}` → `{"ok":{"violations":["J2 chargedOnlyIfPaid"]}}`

### Go 側 (codegen が出す)
サービス `reservation` について (`go/examples/reservation/` など、出力先は codegen の引数):
| ファイル | 中身 | 部品 |
|---|---|---|
| `types_gen.go` | エンティティ (`NewX`)、enum の定数、View、`<α>ID`、`ValidationError` | b, c |
| `json_gen.go` | sealed interface の `MarshalJSON` / `UnmarshalJSON` (`$tag` で分ける) | e |
| `api_gen.go` | `APIError` (定数、`errors.Is` が効く)、`Handler` interface (操作ごとに 1 メソッド、返り値は `Op.Resp`)、呼び先ごとの `<Dep>Client` interface | d |
| `reservationtest/model_gen.go` | Lean の参照モデルを `Handler` として見せるアダプタ。自分の差分テストの正解役と、このサービスを呼ぶ側のテストの相手役を兼ねる (compose の `paymenttest.Model`) | j |
| `reservationtest/faults_gen.go` | `Handler` を包む故障の層 (`Faulty(t, h) Handler`)。呼ぶ側のテストが `<Dep>Client` として使う。故障の種類はライブラリ | k |
| `spec_gen_test.go` | rapid の状態機械。呼び先が無ければ Phase 0 の差分テスト。呼び先があれば、相手のアダプタを故障の層つきでつなぎ、毎操作の後に `Obs` を集めて System の CLI で不変条件を確かめる | g, m |
| `shoptest/obs_gen.go` | System の `observe` に従って `Obs` を集める関数 (予約の Get を全 id に、決済の Ledger を 1 回) | m |

固定のライブラリ (`go/lgs/`、生成しない):
- `lgs/leanproc`: Lean CLI のプロセス管理と JSON Lines (compose の `internal/leanproc` を出したもの)
- `lgs/fault`: 故障の種類 (なし / 適用前のタイムアウト / 適用後のタイムアウト / 遅延 / 重複) と、rapid で選ぶ関数、遅延した要求を後で流す操作。故障 → 合成モデルのイベントの訳は l の Go 側と一緒に後で足す

利用者が書くもの: 実装 (`handler.go`) と、テストの接点 `newTestHandler(...) Handler` の 1 関数 (呼び先があれば `newTestHandler(pay PaymentClient) Handler`)。Phase 0・compose と同じ。

### codegen の動かし方
```
lake build Examples                     # 利用者の仕様をビルド (.olean)
lake exe lean-go-spec gen Examples.Reservation --out ../go/examples/reservation --go-package reservation
```
`lean-go-spec` は Lean の実行ファイルで、引数のモジュールを `importModules` し、`@[api_service]` / `@[api_system]` の値を見つけて Go を書く。Go の import path は `go.mod` から決める。

## 部品ごとの実装順と見積もり

見積もりは人間 1 人 + LLM 支援の人日 (design.md と同じ基準)。出発点は compose 後の見積もり (単体 12.5〜21.5 + 合成 j・k・m 3.5〜5.5)。

| 順 | 部品 | 内容 | compose 後 | 今回 | 理由 |
|---|---|---|---|---|---|
| 1 | n. ライブラリの土台 (新規) | `Ref` / `Table` / `Service` / `inv` と、`@[api_service]` の登録 | なし | 1〜2 | 印を型と 1 つの値に寄せたので、その型を先に作る |
| 2 | a. 宣言の収集 | `Service` の値から型を辿る。`Op.Resp` を構築子ごとに簡約して返り値の型を得る | 1〜2 | 1〜2 | |
| 3 | e. JSON の一致 | `deriving Api` の handler (Lean) と `json_gen.go` | 2〜3 | 2〜3 | Go 側は軽くなるが、Lean の deriving handler を書く分が増える |
| 4 | b. 型の変換 | 上の表 | 2〜3 | 2〜3 | |
| 5 | c. エンティティ → `NewX` | 命題の許可形 | 1〜2 | 1〜2 | |
| 6 | d. 操作 → Handler | `Op.Resp` から返り値、`invalidInput` の決まり | 1.5〜2.5 | 1.5〜2.5 | |
| 7 | i. 参照の印 | `Ref` を選ぶ生成器 (Lean / Go の両方の材料) | 0.5〜1 | 0.5〜1 | |
| 8 | f. 参照モデル CLI | `serve` (ライブラリ) + 仕様のハッシュ | 0.5〜1 | 0.5 | 生成せず、ライブラリ関数 1 つ |
| 9 | g. rapid テスト | 状態機械、`leanproc` を `lgs` に出す | 3〜4 | 3〜4 | |
| 10 | h. Lean 側の生成器 | `#hunt`、シナリオ、参照を知った縮め、破れた不変条件の表示 | 2〜3 | 2〜3 | |
| | **単体の小計** | | 12.5〜21.5 | **14.5〜23** | n が増え、f が減った分 |
| 11 | l. 合成の枠組み (Lean 側) | `System`、送る / `onReply` / `onTimeout` / `restart`、メッセージの id、故障のイベント、メッセージを選ぶ生成器 | 2〜3 (Go 側込み) | 1.5〜2.5 | Q1 で入れるなら。Go 側 (合成モデルとの比較) は後回し |
| 12 | j. 相手のアダプタ | `<svc>test/model_gen.go` | 1〜1.5 | 1〜1.5 | |
| 13 | k. 故障の層 | `faults_gen.go` + `lgs/fault` | 1.5〜2.5 | 1〜1.5 | 故障 → 合成モデルのイベントの訳は l の Go 側に回す |
| 14 | m. 全体の不変条件 | `Obs` を集める Go + System の CLI の `check` | 1〜1.5 | 0.5〜1 | Go に訳さず Lean で評価する (Q2) |
| | **合成の小計** | | 3.5〜5.5 (+ l 2〜3) | **4〜6.5** | |
| | **合計** | | | **18.5〜29.5 人日** | |

LLM の壁時計: Phase 0 (見積もり 3〜5 人日) と compose (2〜3 人日) はどちらも約 40 分だった。生成器は Lean のメタプログラミング (deriving handler、`Expr` の簡約、命題の解析) が中心で、Phase 0・compose より試行錯誤が多いと見る。1〜2 日程度を見込み、節目ごとに報告する。

### 節目と確かめ方
各節目で、生成物を Phase 0・compose の手書きの見本と diff し、Phase 0・compose で測った検出率を、生成したコードで再現する。

| 節目 | 部品 | 確かめること |
|---|---|---|
| M1 | n, a, e, b | 例 1 から `types_gen.go` / `json_gen.go` が出て、`go/reservation/types_gen.go` (手書き) と意味が同じ |
| M2 | c, d, i | `NewSeats` / `Handler` が出る。命題の許可形の外をエラーにする |
| M3 | f, g | 例 1 の差分テストが生成でき、Phase 0 のバグ 4 種 (`offByOne` など) を 20/20 で見つける |
| M4 | h | `#hunt` で Phase 0 の穴 H1〜H3 を手書きの tuned 生成器と同じくらい (1000 件で 50/50) 見つける |
| M5 | (単体の 2 つ目) | 例 2 の決済を単体で生成し、compose の決済のバグ 2 種を見つける |
| M6 | l | 例 2 の `System` を `#hunt` にかけ、compose の穴 (a)(b)(c) を見つける |
| M7 | j, k, m | 予約の Go のテストが、相手のアダプタ + 故障 + 不変条件で compose の予約のバグ 4 種を 20/20 で見つける |

最後に docs/phase1-report.md に結果と、Phase 2 (2 つ目の題材) に向けた気づきを書く。

### repo の置き方
- Lean: `lean/LeanGoSpec/` (ライブラリ)、`lean/LeanGoSpecGen.lean` (codegen の実行ファイル)、`lean/Examples/` (例 1・例 2 の DSL 版と CLI)
- Go: `go/lgs/` (固定のライブラリ)、`go/examples/` (生成先と、利用者が書く実装・バグの見本)
- Phase 0・compose の手書き (`lean/Reservation*`, `lean/Compose*`, `go/reservation`, `go/compose`) は、diff の見本として残す (Q3)

## 技術的なリスク
| リスク | 内容 | 対策 |
|---|---|---|
| `Service` に型を持たせる | `Service` が `Op : Type` などをフィールドに持つと `Type 1` になり、`System` の `services` のリストや、呼び先の `Op` と自分の `Out` が同じ型であることの扱いが重くなるかもしれない | 最初は `calls := .rpc Payment.service` で `Out := Payment.service.Op` を定義から決める。重ければ `System` を「呼ぶ側 + 呼ばれる側」の組で作る |
| `Op.Resp` の簡約 | 依存型の返り値は、codegen が構築子ごとに `whnf` して型を得る必要がある。証明でも `step` の展開が少し増える | M1 で最初に確かめる。だめなら Q4 の代替 (直和の `Response` + 構築子の対応表) に戻す |
| deriving handler の習得 | Lean のメタプログラミング API の学習コスト (design.md の a の難所) | Lean 本体の `ToJson` の deriving handler を下敷きにする |
| 縮めと参照 | 前の `create` を消すと後の参照がずれて反例でなくなる (Phase 0・compose) | 縮めで `create` を消したら、それより後の同じ Table への参照を 1 つずつ詰める。モデルを走らせてどの操作が Table を伸ばしたかを知る |
| Lean のバージョン追従 | メタプログラミング API が毎月変わる | toolchain は v4.36.0 に固定 |

## 判断が要る点

**Q1. l の Lean 側 (合成の枠組み: `System`・送る / onReply・メッセージの id・永続化・故障のイベント) を Phase 1 に入れてよいか**
- 推奨: 入れる (+1.5〜2.5 人日)。「l の Go 側は後回し」は「Lean 側は入れる」と読んだ。入れないと、例 2 の全体の不変条件を Lean で探すには compose のように合成モデルを手で書くことになり、決まり 6〜9 を DSL で確かめられない
- 入れない場合: 合成の DSL は決まりだけを文書に残し、j・k・m は Go 側だけで作る (m の `Obs` の不変条件を評価する CLI は要る)

**Q2. 全体の不変条件 (m) を Go に訳さず、Go が集めた `Obs` を Lean の CLI に送って Lean の定義で評価する形でよいか**
- 推奨: よい。訳せる命題の形を決める必要が無く (c のような制限が要らない)、Lean の穴探しと Go のテストが同じ定義を使う。毎操作に 1 往復増えるが、Phase 0 の速さ (1000 ケース 0.38 秒) なら問題にならない見込み
- 欠点: Go のテストが不変条件を確かめるのに Lean の CLI が要る (差分テストでもともと要るので、新しい依存ではない)。Go のコードとして不変条件が読めない

**Q3. 例 1・例 2 の DSL 版は新しいディレクトリ (`lean/Examples/`・`go/examples/`) に置き、Phase 0・compose の手書き版は diff の見本として残してよいか**
- 推奨: 残す。生成物の確かめに使う。Phase 1 の最後に消すかどうかを決める

**Q4. 操作の返り値を、直和の `Response` ではなく、操作ごとの型 `Op.Resp : Op → Type` で書かせてよいか**
- 推奨: よい。Go の Handler のメソッドの返り値 (`Create` は `ReservationID`、`Get` は `View`) を型から決められる。直和の `Response` だと、どの操作がどの構築子を返すかが `step` の本体にしか無く、codegen が知れない (Phase 0 の見本は手で決めていた)
- 欠点: 依存型が出てくるので、Lean に慣れていない利用者には少し難しい。`step` の型が `(op : Op) → Except E (State × op.Resp)` になる
- 代替: 直和の `Response` のまま、`Service` に「操作の構築子 → 返す構築子」の対応表を書かせる

**Q5. 1 つのサービスが複数のサービスを呼ぶ場合の書き方を、MVP では「呼び先は 1 つまで」に絞ってよいか**
- 推奨: 絞る。例 2 は呼び先が 1 つで、複数にすると `Out` と `onReply` の型 (呼び先ごとに返事の型が違う) の設計が要る。決まり 8 に「`Out` を呼び先ごとの構築子にする」方向だけ書いておき、Phase 2 で 3 つ目のサービスを足すときに作る
- 絞らない場合: +1〜2 人日

**Q6. 範囲の無い `Nat` を Go の `uint64` に訳してよいか (エンティティで上限があれば幅を絞る)**
- 推奨: よい。design.md のリスク表は「`Nat` はエラーにするか、上限チェック付きで訳す」としていたが、決まり 3 で操作の引数の `Nat` はエンティティを通すので、範囲の無い `Nat` が出るのは返り値 (台帳の金額など) だけになる。返り値は Lean 側の値が Go に届くだけなので、`uint64` を超えたら decode のエラーにすれば足りる
