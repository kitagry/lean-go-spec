import LeanGoSpec.Core

/-!
How a service's existing HTTP API maps to its spec, so the generated tests can
run against a real server instead of a Go `Handler`.

The codegen reads an `@[api_routes]` value and generates an HTTP client that is
the service's `Handler` (`newHTTPClient`, in a test file of the package): each operation calls its
route, and the answer's status tells an error of the spec from success. The
tests then drive a server the user starts (`newTestServer`), through its own
routes, status codes and field names.
-/

namespace LeanGoSpec

inductive Method where
  | get
  | post
  | put
  | patch
  | delete
  deriving Repr, DecidableEq

/-- The route of one operation (by its tag). `{arg}` in the path stands for the
argument named `arg`; the other arguments are the JSON body (a `GET` or a
`DELETE` takes none). -/
structure Route where
  op : String
  method : Method := .post
  path : String
  /-- The status of a success. Its body is the answer, or nothing for `Unit`. -/
  ok : Nat := 200
  /-- For an `Option` answer: the status, with no body, that answers `none`
  (a 204, say). Without it, `none` is `null` with the `ok` status. -/
  empty : Option Nat := none

/-- A service's HTTP API. -/
structure Routes where
  service : Service
  routes : List Route
  /-- The status of each error of the spec, by its constructor's name. Each status
  must name one error, so the tests can tell which. -/
  errors : List (String × Nat)
  /-- Added to every id on the wire: 1 for ids that count from 1 (database rows). -/
  idBase : Nat := 0
  /-- JSON keys that differ on the wire: (the Lean name, the server's name). -/
  renames : List (String × String) := []
  /-- The server ignores keys it does not know, so the tests do not send unknown
  keys to it as broken requests. -/
  lenient : Bool := false
  /-- A path that puts the server back to the start: `POST` with the config (in
  the spec's JSON form) as the body. Needed only to point the tests at a running
  server (`-base-url`), which they reset before each case. -/
  reset : Option String := none
  /-- Keys of the server's answers the spec does not have (a link, a field
  that never varies): dropped, at any depth, before an answer is read. -/
  ignoreKeys : List String := []
  /-- The server reads a `null` as a key that is not there, and may answer one
  so: the tests read a `null` as an absent `Optional` on both sides. -/
  nullAsAbsent : Bool := false
  /-- The tests drive the server only (`TestServer`, `TestServerRequests`). With
  `alsoHandler`, the package also gets `TestSpec` and `TestHTTP`, which drive a
  `Handler` of its own (`newTestHandler`). -/
  alsoHandler : Bool := false
  /-- A path that moves the server's clock: `POST` with `{"seconds": n}` moves it
  n seconds, and with `{"now": "<RFC 3339>"}` (after each reset) sets it. With
  `-base-url`, the tests move a spec's clock only on a server that has one. -/
  advance : Option String := none

open Lean in
initialize apiRoutesAttr : TagAttribute ←
  registerTagAttribute `api_routes "the HTTP routes of a service, for the codegen"

end LeanGoSpec
