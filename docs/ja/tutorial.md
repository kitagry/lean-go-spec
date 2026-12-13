# チュートリアル: 予約サービス

> この文書は [英語版](../tutorial.md) の翻訳です。英語版が正で、内容がずれている場合は英語版に従ってください。

空のディレクトリから小さなサービスを作ります。Lean で仕様を書き、仕様の穴を hunt で探し、Go のコードを生成して、生成されたテストが確かめる実装を書きます。続けて、答えを実装に任せる操作と、独自のルートを持つサーバーに対するテストを扱います。所要時間は 30 分ほどです。

[elan](https://github.com/leanprover/elan) (プロジェクトが指定する Lean のバージョンを入れてくれます) と Go 1.27 が必要です。

## 1. プロジェクト

1 つのディレクトリに Lean のパッケージと Go のモジュールの両方を置きます。Go のパッケージ `tickets` と Lean のライブラリ `Tickets` は、同じディレクトリ `tickets/` を使います。

```
tickets-demo/
  lean-toolchain
  lakefile.toml
  go.mod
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

(ローカルに clone したものを使う場合は、`git`・`subDir`・`rev` の代わりに `path = "../lean-go-spec/lean"` と書きます。)

## 2. 仕様

`tickets/Tickets.lean` です。会場には定員があります (新しいサービスが最初に受け取る config です)。1 件の予約は 1〜4 席を取り、予約は取り消せます。不変条件は「空席と予約済みの席を足すと定員になる」です。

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

要点:

- API に出てくる型にはすべて `deriving Api` を付けます。`Prop` のフィールドを持つ structure は *エンティティ* になり、その規則は Go の検査 (`NewSeats`) と、両側の JSON のデコードでの検査になります。
- `Table Booking` が行を持ち、`Ref Booking` がその 1 行を指します。id は位置で、0 から数えます。
- `Op.Resp` で操作ごとの結果の型を決めます。`Unit` は `error` だけを返す Go のメソッドになります。
- エラーの型には `invalidInput` の constructor が必要です。エンティティの規則を破る引数への答えになります。
- `@[api_service]` は codegen の対象となるサービスの印です。状態 (State) が Go に出ることはありません。

## 3. 穴を探す

`tickets/Tickets/Hunt.lean`:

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

2 回取り消すと、席が 2 回戻ってしまいます。仕様を直し、取り消し済みの予約はそのままにします。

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

`tickets/Tickets/Main.lean` は、仕様を標準入出力で動かします。生成された Go のテストはこれを起動し、実装に送るのと同じ操作を送ります。

```lean
import Tickets
import LeanGoSpec.Serve

def main : IO UInt32 := LeanGoSpec.serve Tickets.service (spec_hash% Tickets)
```

`spec_hash%` は、コマンドがどの版の仕様からビルドされたかを記録します。生成したコードと版が食い違うと、生成されたテストは「`go generate` を実行してください」という旨で止まります。

## 5. Go のコードを生成する

`go.mod`:

```
module example.com/tickets

go 1.27.3
```

生成のあとに `go mod tidy` を実行すると、生成されたテストが使うライブラリ (`github.com/kitagry/lean-go-spec/go`) と rapid が追加されます。(ローカルに clone したものを使う場合は、`require github.com/kitagry/lean-go-spec/go v0.0.0` と `replace github.com/kitagry/lean-go-spec/go => ../lean-go-spec/go` を追加します。)

`tickets/gen.go`:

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

`types_gen.go` には `Seats` (`NewSeats` でしか作れないので、`Seats` はいつも規則を満たします)、`BookingID`、`Status`、`BookingView`、`APIError` (`ErrSoldOut` など) があります。

## 6. 実装する

`tickets/memory.go`:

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

`tickets/handler_test.go` で、実装を生成されたテストに渡します:

```go
package tickets

func newTestHandler(c Capacity) Handler { return NewMemory(c) }
```

```
$ go test ./...
ok  	example.com/tickets/tickets	0.162s
```

## 7. バグを見つける

`Book` が、空席とちょうど同じ数の席を取る予約を断るようにしてみます:

```go
	if seats.Val() >= m.free {
```

```
$ go test -run TestSpec ./tickets/
--- FAIL: TestSpec (0.02s)
    spec_gen_test.go:24: [rapid] failed after 0 tests: map[$tag:book seats:2]: model answered 0, handler answered "soldOut"
        ...
    model.go:141: [rapid] draw config.val: 0x2
    spec_gen_test.go:32: [rapid] draw action: "book"
    spec_gen_test.go:71: [rapid] draw seats.val: 0x2
```

反例は縮められて、定員 2 と 2 席の予約 1 件になっています。`TestHTTP` も、HTTP 層を通して同じバグを見つけます。

## 8. HTTP で提供する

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

各操作は `POST /<operation>` で、引数を JSON のオブジェクトで送ります。状態コードは [リファレンス](../reference.md#http) にあります。

## 9. 選択を実装に任せる

抽選を考えます。`draw` は予約の中から当選者を 1 件選びますが、どれを選ぶかを仕様は決めません。予約済みならどれが当たってもよいので、実装は乱数で選んで構いません。そのため、テストは実装の答えを決まった 1 つの答えと比べられません。代わりに仕様が許す答えを並べ、テストは実装の答えがその中にあるかを確かめます。

`tickets/Tickets.lean` に、状態の当選者、操作、抽選で選べる予約を追加します:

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

`step` にも case を追加します。`step` は相変わらず答えを 1 つ (抽選で選べる最初の予約) だけ返します。そのうえで `stepWith` が、仕様が許す答えをすべて与えます。選択 `some id` は `id` を当選にし、選択 `none` は抽選できる予約がないときに `notFound` を答えます。仕様が許さない選択には `none` を返します。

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

新しい不変条件と、サービス:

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

- `candidates` は、ある状態で試す選択を並べます。テストはそれらを試して答えを確かめます。
- `reveal` は答えから選択を読み戻します。当選者は答えそのものです。

hunt は選択も引くようになります:

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: winOnce breaks after 4 operation(s)
  config: 18
  book seats=1 [choice null]
  book seats=1 [choice null]
  draw [choice 0]
  draw [choice 0]
```

同じ予約が 2 回当たってしまいます。`drawable` を直し、一度当たった予約はもう選ばないようにします。

```lean
    (s.bookings.find id).any (·.status = .booked) && !s.winners.contains id
```

`tickets/Tickets/Hunt.lean` に `#check_spec Tickets.service` を追加します:

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: no invariant broke in 1000 scenarios
info: tickets/Tickets/Hunt.lean:6:0: Tickets.service: checked by the library (reveal, then the candidates); not proved to agree with the spec
```

候補が許される結果をすべて覆っていれば、ライブラリの判定は `stepWith` が許す答えをちょうど受け入れます。それを証明するのが `@[check_iff]` を付けた定理です (ほとんどは `Service.checkBuiltin_iff` が済ませてくれます)。証明は任意で、ない間は codegen が警告を出します。

```
$ go generate ./...
lean-go-spec: warning: the check of Tickets.service is not proved to agree with its spec (no @[check_iff] theorem; see #check_spec)
wrote tickets/types_gen.go
...
```

`Handler` に `Draw(ctx context.Context) (BookingID, error)` が加わります。`tickets/memory.go` に乱数で実装します (`Memory` に `won map[BookingID]bool` を持たせて `NewMemory` で作り、`math/rand/v2` を import します):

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
ok  	example.com/tickets/tickets	0.203s
```

テストは答えをそれぞれ参照モデルに送ります。参照モデルは答えを仕様と照らし合わせ、その答えが導く状態に進みます。`!m.won[b.ID]` を書き忘れると、同じ予約が 2 回当たります:

```
$ go test -run TestSpec ./tickets/
--- FAIL: TestSpec (0.14s)
    spec_gen_test.go:24: [rapid] failed after 3 tests: map[$tag:draw]: the spec does not allow the handler's answer {"ok":0}: no answer the spec allows; it allows [{"error":"notFound"}]
        ...
    model.go:141: [rapid] draw config.val: 0x1
    spec_gen_test.go:32: [rapid] draw action: "book"
    spec_gen_test.go:79: [rapid] draw seats.val: 0x1
    spec_gen_test.go:32: [rapid] draw action: "draw"
    spec_gen_test.go:32: [rapid] draw action: "draw"
```

## 10. 独自のルートを持つサーバーをテストする

サービスがすでに独自の HTTP API を持っていて、ルート・状態コード・id が `NewHTTPHandler` と違うことがあります。そのルートを仕様の横に宣言すると、テストはそのルートを通して本物のサーバーを動かします。`tickets/Tickets.lean` の `end Tickets` の前に書きます:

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
```

パスの中の `{id}` は引数 `id` で、ほかの引数は JSON の本文になります。`idBase := 1` はサーバーの id が 1 から数えることを、`lenient := true` は知らないキーを無視することを表します。

`tickets/server.go` が、そういうサーバーです:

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

`tickets/server_test.go` で、ケースごとに新しいサーバーを立てます:

```go
package tickets

import (
	"net/http/httptest"

	"pgregory.net/rapid"
)

func newTestServer(t *rapid.T, c Capacity) string {
	srv := httptest.NewServer(NewServer(NewMemory(c)))
	t.Cleanup(srv.Close)
	return srv.URL
}
```

```
$ go generate ./...
...
wrote tickets/http_client_gen_test.go
wrote tickets/server_gen_test.go
$ go test -v -run 'TestServer' ./tickets/
--- PASS: TestServer (0.26s)
--- PASS: TestServerRequests (0.28s)
ok  	example.com/tickets/tickets	0.551s
```

`TestServer` は `TestSpec` と同じ操作を、ルートを通して行います。`TestServerRequests` は、わざと壊したものを混ぜたリクエストを送り、モデルがリクエストを拒むときに限ってサーバーが 400 を返すことを確かめます。`writeError` の `ErrSoldOut` の case を書き忘れてみます。これは `TestSpec` では見えないバグです:

```
$ go test -run 'TestServer$' ./tickets/
--- FAIL: TestServer (0.14s)
    server_gen_test.go:25: [rapid] failed after 1 tests: handler returned an error outside the spec: POST /bookings: unexpected status 500: soldOut
        ...
    model.go:141: [rapid] draw config.val: 0x0
    server_gen_test.go:33: [rapid] draw action: "book"
    spec_gen_test.go:79: [rapid] draw seats.val: 0x1
```

`go test -run TestServer ./tickets/ -args -base-url=http://host:port` とすると、すでに動いているサーバー (言語は問いません) に対してテストします。その場合、ルートに `reset` のパスが必要です ([リファレンス](../reference.md#an-existing-http-api) を参照してください)。

## 次に読むもの

- ほかのサービスを呼ぶサービス: `examples/shop` (決済サービスを呼ぶ予約) と `examples/store` (在庫と決済を呼ぶ注文)。`CallingService` と `System` は [リファレンス](../reference.md#systems) で説明しています。
- 答えを並べられない仕様: `examples/search` (ヒットをどんな順に並べてもよい検索 API) は、答えを手書きの判定 (`checkWith`) で確かめ、その判定が仕様と一致することを証明しています。出典: https://www.m3tech.blog/entry/lean-api-verification
- DSL の規則と codegen のオプションは [リファレンス](../reference.md) にあります。
