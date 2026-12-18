# Testing an existing service

The [tutorial](tutorial.md) starts from an empty directory. This page is for a
service that already runs: a Go module with an HTTP API, a database and
configuration of its own. The spec is written next to it, and the generated
tests drive the real server through its own routes.

## Where the files go

Put the lake package and the generated Go package inside the service's Go
module, beside the server's code. The test that starts the server usually
needs the service's `internal` packages, which only packages under the
service's module path can import.

```
service/                  the service's Go module
  internal/api/           the server
  spec/
    lean-toolchain
    lakefile.toml         requires lean-go-spec (rev = a tag, or a full commit hash)
    .gitignore            .lake/
    myapi/
      MyApi.lean          the spec and its routes
      MyApi/Main.lean     the reference model
      MyApi/Hunt.lean     the hole hunt
      gen.go              go:generate
      server_test.go      newTestServer: starts the real server for each case
```

The generated tests add `github.com/kitagry/lean-go-spec/go` and
`pgregory.net/rapid` to the service's `go.mod`, as test dependencies (they need
Go 1.27). A build that vendors or hashes its dependencies (a vendor directory, a
hash of the modules) changes with them.

To keep the service's module untouched, put the generated package in a nested
module instead, and give it the server through an exported constructor (for
example `api.NewTestServer(db)`) that `newTestServer` calls.

## The spec

Write what the API promises, not how the server does it. Each part of a real API
has a form:

| The API | The spec |
|---|---|
| Routes, statuses, field names, ids from 1 | `@[api_routes]` ([reference](reference.md#an-existing-http-api)) |
| A key a request or an answer may leave out | `Optional α` |
| A key the spec does not care about in answers (`self`, `created_at`) | `ignoreKeys` |
| `null` and a missing key are the same to the server | `nullAsAbsent := true` |
| 204 with no body when there is nothing | an `Option` answer with `empty := some 204` |
| A random pick, a time after now | a `Choice`, read from the answer by `reveal` ([reference](reference.md#answers-the-spec-does-not-fix)) |
| Behaviour over time: due again later, a day that begins at 04:00 | `Time` in the state and `Service.clock` ([reference](reference.md#time)) |
| A token or a version the client sends back | `Echo` ([reference](reference.md#values-the-server-makes)) |
| Input checks: trimmed, no comma, at most N | entity rules with `Str.trim`, `Str.NoneOf`, `length` |
| A behaviour the hunt found that you keep for now | `inv ... (huntOnly := true)`: still hunted, not failed in Go |

```lean
@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "addTask", path := "/api/tasks", ok := 201 },
    { op := "next", method := .get, path := "/api/next", empty := some 204 },
    { op := "complete", path := "/api/tasks/{id}/complete" } ]
  errors := [("invalidInput", 400), ("notFound", 404), ("staleToken", 409)]
  idBase := 1
  renames := [("id", "task_id")]
  lenient := true
  ignoreKeys := ["self"]
  reset := some "/api/test/reset"
```

## Starting the server for each case

`newTestServer` starts a fresh server for each case, with its own database, and
returns its URL and the headers its requests need:

```go
func newTestServer(t *lgs.Case, config Config) lgs.Server {
	db, err := store.Open(filepath.Join(t.TempDir(), "test.db"))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = db.Close() })
	// The config is whatever a fresh service starts with: here, rows of settings.
	if err := db.SetMaxOpen(t.Context(), config.MaxOpen.Val()); err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(api.NewServer(db, api.WithClock(t.Clock().Now), api.WithRand(t.Rand())))
	t.Cleanup(srv.Close)
	return lgs.Server{URL: srv.URL, Header: http.Header{"Authorization": {"Bearer " + testKey}}}
}
```

`t.TempDir()` is removed when the case ends; rapid runs many cases in one test,
so each needs its own database. A server that picks at random (the next item,
a token) should take its randomness from `t.Rand()` (a `*rand.Rand` seeded
from the case), so that a failing case shrinks and runs again the same way.

**Time.** A server that reads the clock takes `t.Clock().Now` (above) in place
of `time.Now`. For a spec with a clock ([reference](reference.md#time)) the
tests set it to the spec's time and move it with the spec's: a second review
the same day, a day that begins again, an item due again are tested. For a
spec without one it stands still.

**Rate limits** are what a spec cannot hold yet. Every request of a case counts.
Raise the limit for the test server, or build the server so a test can turn it
off.

## CI

The generated tests need the reference model, which `go generate` builds with
Lean. In a job with Go only, they skip ("no reference model"). In a job with
Lean, set `LGS_REQUIRE_MODEL=1` so a missing model fails instead:

```sh
cd spec && go generate ./... && cd ..
LGS_REQUIRE_MODEL=1 go test ./spec/...
```

The generated Go files can be committed (the job then checks that
`go generate` leaves them unchanged) or generated in the job.

## Against a deployed server

The same tests drive a server that is already running, in any language:

```sh
go test ./spec/myapi -run 'TestServer' -args \
  -base-url=https://staging.example.com -header 'Authorization: Bearer $API_TOKEN'
```

`$API_TOKEN` is read from the environment. Before each case the tests `POST` the
config to the routes' `reset` path, which must put the server back to the
start, so point them only at a server whose data may be thrown away.

For a spec with a clock, the server's clock must follow the spec's too: the
routes' `advance` path takes `{"now": "<RFC 3339>"}` after each reset and
`{"seconds": n}` when the tests move it. Without an `advance` path the server
keeps its own time; the tests then do not move the clock, and say so, but
answers that depend on the time may differ from the spec's.

## Reading the failures

rapid's flags go after the package: `go test ./spec/myapi -rapid.checks=1000`,
`-rapid.seed=N` to run a failing case again. rapid saves a failing case under
`testdata/rapid/` and runs it first the next time; `-rapid.nofailfile` stops
it saving one, and removing `testdata/rapid/` stops it running the saved ones
(both when measuring how often a bug is found, say).

The operations in a failure are the spec's: ids count from 0, whatever the
routes' `idBase` (the server saw `id + idBase`), and keys have the spec's
names. A failure of `TestServerRequests`, and an `unexpected status` of
`TestServer`, also show the request as sent: the server's path, ids and key
names.

- `the spec does not allow the handler's answer`: the server answered something
  the spec rules out. The message lists what the spec allows.
- `unexpected status 500` (`TestServer`), `a status the routes do not name`
  (`TestServerRequests`): a status outside `ok`, `empty` and `errors` (a 500,
  a 401 from missing credentials).
- `the model rejects the request, the server does not answer invalidInput's status`
  (`TestServerRequests`): the server took a request the spec calls malformed or
  invalid. Either the server misses a check, or the spec is stricter than the
  API (a key the server lets you leave out wants `Optional`).
