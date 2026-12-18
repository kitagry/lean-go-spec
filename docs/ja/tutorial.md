# チュートリアル: 予約サービス

> この文書は [英語版](../tutorial.md) の翻訳です。英語版が正で、内容がずれている場合は英語版に従ってください。

空のディレクトリから小さなサービスを作ります。Lean で仕様を書き、仕様の穴を hunt で探し、Go のコードを生成して実装を書き、生成されたテストでその実装を確かめます。続けて、どの結果を返すかを実装に任せる操作と、独自のルートを持つサーバーのテストを扱います。所要時間は 30 分ほどです。

[elan](https://github.com/leanprover/elan) (プロジェクトが指定するバージョンの Lean を入れるツール) と Go 1.27 が必要です。

## 1. プロジェクト

1 つのディレクトリに Lean のパッケージと Go のモジュールの両方を置きます。Go のパッケージ `tickets` と Lean のライブラリ `Tickets` は、同じディレクトリ `tickets/` を使います。

```
tickets-demo/
  lean-toolchain
  lakefile.toml
  go.mod
  .gitignore              .lake/ (lake's clones and builds)
  tickets/
    Tickets.lean          the spec
    Tickets/Main.lean     the spec as a reference model (a command the Go tests run)
    Tickets/Hunt.lean     the hole hunt
    gen.go                go:generate
    memory.go             your implementation
    handler_test.go       one line that hands the implementation to the tests
```

`lean-toolchain`:

```
leanprover/lean4:v4.36.0
```

`lakefile.toml`:

```toml
name = "tickets"
defaultTargets = ["Tickets", "tickets-model"]

[[require]]
name = "lean-go-spec"
git = "https://github.com/kitagry/lean-go-spec"
subDir = "lean"
rev = "main"

[[lean_lib]]
name = "Tickets"
srcDir = "tickets"

[[lean_exe]]
name = "tickets-model"
srcDir = "tickets"
root = "Tickets.Main"
```

(lean-go-spec をローカルに clone したものを使う場合は、`git`・`subDir`・`rev` の代わりに、その場所を `path = "../lean-go-spec/lean"` のように書きます。)

`.gitignore` で、lake が clone したものとビルドの成果物を git の管理から外します:

```
.lake/
```

## 2. 仕様

`tickets/Tickets.lean` に仕様を書きます。会場には定員があり、サービスは起動時の config として定員を受け取ります。1 件の予約で 1〜4 席を確保でき、予約は取り消せます。invariant (不変条件) は「空席数と予約済みの席数の合計が定員に等しい」です。

ファイルは、API が使う型、状態、エラー、操作 (`Op`) とその結果の型 (`Op.Resp`)、各操作で状態がどう変わるか (`step`)、invariant (`seatsAddUp`)、それらをまとめるサービスの順に並んでいます。

```lean
import LeanGoSpec

namespace Tickets

open LeanGoSpec

/-- How many seats one booking takes. -/
structure Seats where
  val : Nat
  pos : 1 ≤ val
  max : val ≤ 4
  deriving Api

/-- How many seats the venue has. -/
structure Capacity where
  val : Nat
  max : val ≤ 100
  deriving Api

inductive Status where
  | booked
  | cancelled
  deriving Api, DecidableEq

structure Booking where
  seats : Seats
  status : Status

structure State where
  capacity : Capacity
  free : Nat
  bookings : Table Booking

inductive ApiError where
  | invalidInput
  | notFound
  | soldOut
  deriving Api

structure BookingView where
  id : Ref Booking
  seats : Seats
  status : Status
  deriving Api

inductive Op where
  | book (seats : Seats)
  | cancel (id : Ref Booking)
  | get (id : Ref Booking)
  deriving Api

abbrev Op.Resp : Op → Type
  | .book _ => Ref Booking
  | .cancel _ => Unit
  | .get _ => BookingView

def step (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .book seats => do
    if seats.val > s.free then throw .soldOut
    let (t, id) := s.bookings.insert ⟨seats, .booked⟩
    return ({ s with free := s.free - seats.val, bookings := t }, id)
  | .cancel id => do
    let b ← (s.bookings.find id).orThrow .notFound
    return ({ s with free := s.free + b.seats.val,
                     bookings := s.bookings.set id { b with status := .cancelled } }, ())
  | .get id => do
    let b ← (s.bookings.find id).orThrow .notFound
    return (s, ⟨id, b.seats, b.status⟩)

/-- The free seats and the booked ones add up to the capacity. -/
def seatsAddUp (s : State) : Bool :=
  s.free + (s.bookings.rows.filter (·.status = .booked) |>.map (·.seats.val)).sum == s.capacity.val

@[api_service]
def service : Service where
  name := "tickets"
  Config := Capacity
  State := State
  init c := ⟨c, c.val, .empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step
  invariants := [inv "seatsAddUp" seatsAddUp]

end Tickets
```

ポイント:

- API に出てくる型にはすべて `deriving Api` を付けます。`Seats` の `pos : 1 ≤ val` のように制約 (`Prop`) をフィールドに持つ structure は *entity* になります。その制約は Go のコンストラクタ (`NewSeats`) と、Lean と Go の両方の JSON デコードでのチェックになります。
- `Table Booking` が予約の行を保持し、`Ref Booking` がその 1 行を指します。ID は行の位置で、0 から始まります。
- `Op.Resp` で操作ごとの返り値の型を決めます。`Unit` の操作は、`error` だけを返す Go のメソッドになります。
- エラーの型には `invalidInput` が必要です。entity の制約を破る引数を受け取ったときに返すエラーです。
- `@[api_service]` は codegen の対象となるサービスに付ける印です。状態 (`State`) は Lean の中だけで使われ、Go のコードには現れません。

## 3. 穴を探す

書いた仕様に invariant を破る抜け道がないかを、`#hunt` がランダムな操作列を試して探します。`tickets/Tickets/Hunt.lean`:

```lean
import Tickets
import LeanGoSpec.Hunt

derive_hunt_gens Tickets.service
#hunt Tickets.service
```

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: seatsAddUp breaks after 3 operation(s)
  config: 13
  book seats=1
  cancel id=0
  cancel id=0
```

2 回取り消すと、席が 2 回戻ってしまいます。`tickets/Tickets.lean` の `step` を直し、すでに取り消した予約の取り消しは、状態を変えずに成功するようにします。

```lean
  | .cancel id => do
    let b ← (s.bookings.find id).orThrow .notFound
    if b.status = .cancelled then return (s, ())
    return ({ s with free := s.free + b.seats.val,
                     bookings := s.bookings.set id { b with status := .cancelled } }, ())
```

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: no invariant broke in 1000 scenarios
```

## 4. 参照モデル

参照モデルは、仕様をそのままコマンドとして動かしたものです。`tickets/Tickets/Main.lean` が、標準入出力で仕様を動かします。生成された Go のテストは参照モデルを起動し、実装に送るのと同じ操作を送って、両者の結果を比べます。

```lean
import Tickets
import LeanGoSpec.Serve

def main : IO UInt32 := LeanGoSpec.serve Tickets.service (spec_hash% Tickets)
```

`spec_hash%` は、コマンドがどの版の仕様からビルドされたかを記録します。Go のコードを生成したときの仕様と版が違うと、生成されたテストは「... was built from another version of the spec than the generated Go code; run `go generate`」というメッセージで止まります。

## 5. Go のコードを生成する

codegen は仕様から Go の型、`Handler` interface、テストを生成します。まず Go のモジュールを用意します。`go.mod`:

```
module example.com/tickets

go 1.27
```

生成されたテストは、ライブラリ `github.com/kitagry/lean-go-spec/go` と、property-based testing のライブラリ [rapid](https://github.com/flyingmutant/rapid) を使います。生成のあとに `go mod tidy` を実行すると、両方が追加されます。(ローカルに clone したものを使う場合は、`require github.com/kitagry/lean-go-spec/go v0.0.0` と `replace github.com/kitagry/lean-go-spec/go => ../lean-go-spec/go` を追加します。)

`tickets/gen.go` (`cd ..` で、1 つ上の lake のパッケージに移ります):

```go
// Package tickets is generated from Tickets.lean.
package tickets

//go:generate sh -c "cd .. && lake build Tickets tickets-model lean-go-spec && lake exe lean-go-spec gen Tickets --out tickets --go-package tickets"
```

```
$ go generate ./... && go mod tidy
wrote tickets/types_gen.go
wrote tickets/api_gen.go
wrote tickets/spec_gen_test.go
wrote tickets/http_gen.go
wrote tickets/http_gen_test.go
wrote tickets/ticketstest/model_gen.go
wrote tickets/ticketstest/faults_gen.go
```

`api_gen.go` に、実装する interface があります:

```go
type Handler interface {
	Book(ctx context.Context, seats Seats) (BookingID, error)
	Cancel(ctx context.Context, id BookingID) error
	Get(ctx context.Context, id BookingID) (BookingView, error)
}
```

`types_gen.go` には `Seats`、`BookingID`、`Status`、`BookingView`、`APIError` (`ErrSoldOut` など) があります。`Seats` は `NewSeats` でしか作れないので、`Seats` の値は必ず制約を満たします。

## 6. 実装する

生成された `Handler` interface を満たす、メモリ上の実装を書き、生成されたテストを実行します。`tickets/memory.go`:

```go
package tickets

import (
	"context"
	"sync"
)

// Memory keeps the bookings in memory.
type Memory struct {
	mu       sync.Mutex
	free     uint32
	bookings []BookingView
}

func NewMemory(c Capacity) *Memory { return &Memory{free: c.Val()} }

func (m *Memory) Book(_ context.Context, seats Seats) (BookingID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if seats.Val() > m.free {
		return 0, ErrSoldOut
	}
	m.free -= seats.Val()
	id := BookingID(len(m.bookings))
	m.bookings = append(m.bookings, BookingView{ID: id, Seats: seats, Status: StatusBooked})
	return id, nil
}

func (m *Memory) Cancel(_ context.Context, id BookingID) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(id) >= len(m.bookings) {
		return ErrNotFound
	}
	b := &m.bookings[id]
	if b.Status == StatusCancelled {
		return nil
	}
	b.Status = StatusCancelled
	m.free += b.Seats.Val()
	return nil
}

func (m *Memory) Get(_ context.Context, id BookingID) (BookingView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(id) >= len(m.bookings) {
		return BookingView{}, ErrNotFound
	}
	return m.bookings[id], nil
}
```

生成されたテストは、ケースごとに `newTestHandler` を呼んで新しい実装を受け取ります。引数にはそのケース (`*lgs.Case`。時計、乱数、一時ディレクトリを持ちます) が渡されますが、この実装では使いません。`tickets/handler_test.go` に定義します:

```go
package tickets

import "github.com/kitagry/lean-go-spec/go/lgs"

func newTestHandler(_ *lgs.Case, c Capacity) Handler { return NewMemory(c) }
```

```
$ go test ./...
ok  	example.com/tickets/tickets	0.186s
```

## 7. バグを見つける

テストがバグを見つけることを確かめるため、わざとバグを入れます。`Book` が、空席とちょうど同じ数の席を取る予約を断るようにします:

```go
	if seats.Val() >= m.free {
```

```
$ go test -run TestSpec ./tickets/
--- FAIL: TestSpec (0.08s)
    spec_gen_test.go:24: [rapid] failed after 2 tests: map[$tag:book seats:2]: model answered 0, handler answered "soldOut"
        ...
    model.go:146: [rapid] draw config.val: 0x2
    spec_gen_test.go:62: [rapid] draw action: "book"
    spec_gen_test.go:73: [rapid] draw seats.val: 0x2
```

反例は最小まで縮められ (shrink)、定員 2 で 2 席を予約する操作 1 つだけになっています。`TestHTTP` も、HTTP 層を通して同じバグを見つけます。先に進む前に `>` に戻してください。

## 8. HTTP で公開する

生成された `NewHTTPHandler` で `Handler` を包むと、HTTP サーバーとして公開できます。起動して `curl` で確かめます:

```go
capacity, err := tickets.NewCapacity(10)
if err != nil {
	panic(err)
}
log.Fatal(http.ListenAndServe("127.0.0.1:8080", tickets.NewHTTPHandler(tickets.NewMemory(capacity))))
```

```
$ curl -s -X POST localhost:8080/book -d '{"seats":2}'
{"ok":0}
$ curl -s -X POST localhost:8080/book -d '{"seats":9}'
{"error":"invalidInput"}
$ curl -s -X POST localhost:8080/book -d '{"seat":2}'
{"protocolError":"json: cannot unmarshal JSON object into Go tickets.bookRequest: bookRequest: unknown key \"seat\""}
$ curl -s -X POST localhost:8080/book -d '{"seats":4}'
{"ok":1}
$ curl -s -X POST localhost:8080/book -d '{"seats":4}'
{"ok":2}
$ curl -s -i -X POST localhost:8080/book -d '{"seats":4}' | head -1
HTTP/1.1 422 Unprocessable Entity
```

各操作は `POST /<operation>` で、引数を JSON のオブジェクトとして送ります。HTTP ステータスコードは [リファレンス](../reference.md#http) にあります。

## 9. どの結果を返すかを実装に任せる

抽選を例にします。`draw` は予約の中から当選者を 1 件選びますが、どれを選ぶかを仕様は決めません。予約済みならどれが当選してもよいので、実装は乱数で選べます。そのため、テストでは実装の返り値を 1 つの期待値と比べられません。代わりに仕様が許容する結果を列挙し、実装の返り値がその中に含まれるかを確かめます。

`tickets/Tickets.lean` を更新し、`State` に当選者のリスト (`winners`)、`Op` と `Op.Resp` に抽選の操作 (`draw`)、抽選できる予約を求める関数 `drawable` を追加します:

```lean
structure State where
  capacity : Capacity
  free : Nat
  bookings : Table Booking
  winners : List (Ref Booking)
```

```lean
  | get (id : Ref Booking)
  /-- Draw a winner among the bookings: the implementation picks which. -/
  | draw
  deriving Api

abbrev Op.Resp : Op → Type
  | .book _ => Ref Booking
  | .cancel _ => Unit
  | .get _ => BookingView
  | .draw => Ref Booking

/-- The bookings a draw may pick. -/
def drawable (s : State) : List (Ref Booking) :=
  (List.range s.bookings.size).map (⟨·⟩) |>.filter fun id =>
    (s.bookings.find id).any (·.status = .booked)
```

`step` にも case を追加します。`step` はこれまでどおり結果を 1 つ (抽選できる最初の予約) だけ返します。そのうえで、`stepWith` が仕様の許容する結果をすべて与えます。引数の `Choice` が `some id` なら `id` を当選させ、`none` なら抽選できる予約がない場合に限って `notFound` エラーを返します。仕様が許さない `Choice` が渡された場合は、`stepWith` 自体が返り値として `none` を返します。

```lean
  | .draw => do
    let id ← (drawable s).head?.orThrow .notFound
    return ({ s with winners := id :: s.winners }, id)

/-- `draw` chooses a booking (`none` when there is none to choose); the other
operations choose nothing. -/
abbrev Op.Choice : Op → Type
  | .draw => Option (Ref Booking)
  | _ => Unit

/-- The answers the spec allows: `draw` may answer any drawable booking. -/
def stepWith (s : State) : (op : Op) → op.Choice → Option (Except ApiError (State × op.Resp))
  | .draw, some id =>
    if id ∈ drawable s then some (.ok ({ s with winners := id :: s.winners }, id)) else none
  | .draw, none => if drawable s = [] then some (.error .notFound) else none
  | .book seats, () => some (step s (.book seats))
  | .cancel id, () => some (step s (.cancel id))
  | .get id, () => some (step s (.get id))
```

新しい invariant `winOnce` を追加し、`service` の定義を更新します:

```lean
/-- No booking wins twice. -/
def winOnce (s : State) : Bool := s.winners.Nodup

@[api_service]
def service : Service where
  name := "tickets"
  Config := Capacity
  State := State
  init c := ⟨c, c.val, .empty, []⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step
  Choice := Op.Choice
  stepWith := some stepWith
  candidates s
    | .draw => none :: (drawable s).map some
    | .book _ => [()]
    | .cancel _ => [()]
    | .get _ => [()]
  reveal
    | .draw, id => some (some id)
    | _, _ => none
  invariants := [inv "seatsAddUp" seatsAddUp, inv "winOnce" winOnce]
```

- `candidates` は、ある状態で試す `Choice` の一覧を返します。テストはそれらを順に試して、実装の返り値を確かめます。
- `reveal` は、実装の返り値から `Choice` を逆に求めます。`draw` では返り値の予約 ID がそのまま当選者です。

これで hunt は操作だけでなく、各操作の `Choice` もランダムに生成して試します:

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: winOnce breaks after 4 operation(s)
  config: 18
  book seats=1 [choice null]
  book seats=1 [choice null]
  draw [choice 0]
  draw [choice 0]
```

同じ予約が 2 回当選してしまいます。`drawable` を直し、一度当選した予約は選ばないようにします。

```lean
    (s.bookings.find id).any (·.status = .booked) && !s.winners.contains id
```

テストは `candidates` と `reveal` を使って実装の返り値を確かめます。この判定が仕様 (`stepWith`) と一致すると証明されているかを、`#check_spec` で確かめられます。`tickets/Tickets/Hunt.lean` に `#check_spec Tickets.service` を追加します:

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: no invariant broke in 1000 scenarios
info: tickets/Tickets/Hunt.lean:6:0: Tickets.service: checked by the library (reveal, then the candidates); not proved to agree with the spec
```

`candidates` が許容される結果をすべて網羅していれば、ライブラリの判定は `stepWith` が許容する結果だけを過不足なく受け入れます。これを証明するのが `@[check_iff]` を付けた定理です (証明の大部分は `Service.checkBuiltin_iff` が担います)。証明は任意で、証明がない間は codegen が警告を出します。

```
$ go generate ./...
lean-go-spec: warning: the check of Tickets.service is not proved to agree with its spec (no @[check_iff] theorem; see #check_spec)
wrote tickets/types_gen.go
...
```

`Handler` に `Draw(ctx context.Context) (BookingID, error)` が加わります。`tickets/memory.go` に、乱数で選ぶ実装を書きます。`math/rand/v2` を import し、`Memory` に当選者を持たせ、`NewMemory` で map を作ります (nil の map に書き込むと panic します):

```go
type Memory struct {
	mu       sync.Mutex
	free     uint32
	bookings []BookingView
	won      map[BookingID]bool
}

func NewMemory(c Capacity) *Memory {
	return &Memory{free: c.Val(), won: map[BookingID]bool{}}
}
```

続けて `Draw`:

```go
// Draw picks a winner at random among the booked bookings that have not won.
func (m *Memory) Draw(context.Context) (BookingID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	var drawable []BookingID
	for _, b := range m.bookings {
		if b.Status == StatusBooked && !m.won[b.ID] {
			drawable = append(drawable, b.ID)
		}
	}
	if len(drawable) == 0 {
		return 0, ErrNotFound
	}
	id := drawable[rand.IntN(len(drawable))]
	m.won[id] = true
	return id, nil
}
```

```
$ go test ./...
ok  	example.com/tickets/tickets	0.166s
```

テストは実装の返り値を 1 つずつ参照モデルに送ります。参照モデルは返り値を仕様と照らし合わせ、その結果に対応する状態に進みます。`!m.won[b.ID]` を書き忘れると、同じ予約が 2 回当選します:

```
$ go test -run TestSpec ./tickets/
--- FAIL: TestSpec (0.15s)
    spec_gen_test.go:24: [rapid] failed after 0 tests: map[$tag:draw]: the spec does not allow the handler's answer {"ok":0}: no answer the spec allows; it allows [{"error":"notFound"}]
        ...
    model.go:146: [rapid] draw config.val: 0x1
    spec_gen_test.go:70: [rapid] draw action: "book"
    spec_gen_test.go:81: [rapid] draw seats.val: 0x1
    spec_gen_test.go:70: [rapid] draw action: "draw"
    spec_gen_test.go:70: [rapid] draw action: "draw"
```

## 10. 独自のルートを持つサーバーをテストする

既存のサービスには、ルート・HTTP ステータスコード・ID の形が `NewHTTPHandler` と異なる、独自の HTTP API があることがあります。そのルートを仕様と同じファイルに宣言すると、テストはそのルートを通して実際のサーバーにリクエストを送ります。`tickets/Tickets.lean` の `end Tickets` の前に書きます:

```lean
/-- The same API as a REST service of its own: ids from 1, a booking answered
with 201, and its own status for each error. -/
@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "book", path := "/bookings", ok := 201 },
    { op := "cancel", method := .delete, path := "/bookings/{id}" },
    { op := "get", method := .get, path := "/bookings/{id}" },
    { op := "draw", path := "/draws" } ]
  errors := [("invalidInput", 400), ("notFound", 404), ("soldOut", 409)]
  idBase := 1
  lenient := true
  alsoHandler := true
```

パスの中の `{id}` は引数 `id` に対応し、ほかの引数は JSON のリクエストボディになります。`idBase := 1` はサーバーの ID が 1 から始まることを、`lenient := true` はサーバーが未知のキーを無視することを表します。ルートを宣言すると、テストはサーバーだけを対象にします。このチュートリアルには `newTestHandler` があるので、`alsoHandler := true` で `TestSpec` と `TestHTTP` も残します。

このルートに従うサーバーを `tickets/server.go` に書きます:

```go
package tickets

import (
	"encoding/json/v2"
	"errors"
	"net/http"
	"strconv"
)

// NewServer serves h as a REST API: ids count from 1, a booking is answered
// with 201, and each error has a status of its own.
func NewServer(h Handler) http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /bookings", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Seats uint32 `json:"seats"`
		}
		if err := json.UnmarshalRead(r.Body, &req); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		seats, err := NewSeats(req.Seats)
		if err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		id, err := h.Book(r.Context(), seats)
		if err != nil {
			writeError(w, err)
			return
		}
		w.WriteHeader(http.StatusCreated)
		_ = json.MarshalWrite(w, uint64(id)+1)
	})
	mux.HandleFunc("DELETE /bookings/{id}", func(w http.ResponseWriter, r *http.Request) {
		if id, ok := pathID(w, r); ok {
			if err := h.Cancel(r.Context(), id); err != nil {
				writeError(w, err)
			}
		}
	})
	mux.HandleFunc("GET /bookings/{id}", func(w http.ResponseWriter, r *http.Request) {
		if id, ok := pathID(w, r); ok {
			b, err := h.Get(r.Context(), id)
			if err != nil {
				writeError(w, err)
				return
			}
			_ = json.MarshalWrite(w, map[string]any{"id": uint64(b.ID) + 1, "seats": b.Seats.Val(), "status": b.Status})
		}
	})
	mux.HandleFunc("POST /draws", func(w http.ResponseWriter, r *http.Request) {
		id, err := h.Draw(r.Context())
		if err != nil {
			writeError(w, err)
			return
		}
		_ = json.MarshalWrite(w, uint64(id)+1)
	})
	return mux
}

func pathID(w http.ResponseWriter, r *http.Request) (BookingID, bool) {
	n, err := strconv.ParseUint(r.PathValue("id"), 10, 32)
	if err != nil || n == 0 {
		http.Error(w, "no such booking", http.StatusNotFound)
		return 0, false
	}
	return BookingID(n - 1), true
}

func writeError(w http.ResponseWriter, err error) {
	status := http.StatusInternalServerError
	switch {
	case errors.Is(err, ErrNotFound):
		status = http.StatusNotFound
	case errors.Is(err, ErrSoldOut):
		status = http.StatusConflict
	case errors.Is(err, ErrInvalidInput):
		status = http.StatusBadRequest
	}
	http.Error(w, err.Error(), status)
}
```

`tickets/server_test.go` で、テストケースごとに新しいサーバーを起動し、その URL を返します (認証情報など、リクエストに必要なヘッダーも返せます。ここでは不要です):

```go
package tickets

import (
	"net/http/httptest"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

func newTestServer(t *lgs.Case, c Capacity) lgs.Server {
	srv := httptest.NewServer(NewServer(NewMemory(c)))
	t.Cleanup(srv.Close)
	return lgs.Server{URL: srv.URL}
}
```

```
$ go generate ./...
...
wrote tickets/http_client_gen_test.go
wrote tickets/server_gen_test.go
$ go test -v -run 'TestServer' ./tickets/
--- PASS: TestServer (0.35s)
--- PASS: TestServerRequests (0.41s)
ok  	example.com/tickets/tickets	0.761s
```

`TestServer` は `TestSpec` と同じ操作を、ルートを通して実行します。`TestServerRequests` は、一部をわざと壊したリクエストを送り、参照モデルがリクエストを拒むかどうかと、サーバーが 400 を返すかどうかが一致することを確かめます。

次に、`writeError` の `ErrSoldOut` の case を書き忘れてみます。`TestSpec` では見つからないバグです:

```
$ go test -run 'TestServer$' ./tickets/
--- FAIL: TestServer (1.00s)
    server_gen_test.go:25: [rapid] failed after 0 tests: handler returned an error outside the spec: POST /bookings: unexpected status 500: soldOut
        ...
    model.go:146: [rapid] draw config.val: 0x0
    server_gen_test.go:72: [rapid] draw action: "book"
    spec_gen_test.go:81: [rapid] draw seats.val: 0x1
```

`go test -run TestServer ./tickets/ -args -base-url=http://host:port` とすると、すでに起動しているサーバー (実装言語は問いません) をテストします。その場合、ルートに `reset` のパスが必要です ([リファレンス](../reference.md#an-existing-http-api) を参照してください)。認証情報は `-header 'Authorization: Bearer $TOKEN'` で渡せます。

## 次に読むもの

- 他のサービスを呼び出すサービスの例: `examples/shop` (決済サービスを呼び出す予約サービス) と `examples/store` (在庫と決済を呼び出す注文サービス)。`CallingService` と `System` は [リファレンス](../reference.md#systems) で説明しています。
- 結果を列挙できない仕様の例: `examples/search` (検索結果の並び順を実装に任せる検索 API) は、実装の返り値を手書きの判定 (`checkWith`) で確かめ、その判定が仕様と一致することを証明しています。出典: https://www.m3tech.blog/entry/lean-api-verification
- 動いている既存の API (データベース、認証、CI) に当てる方法は [Testing an existing service](../existing-service.md) (英語) にあります。
- DSL の規則と codegen のオプションは [リファレンス](../reference.md) にあります。
