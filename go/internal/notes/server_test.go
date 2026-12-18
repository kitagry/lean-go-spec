package notes

import (
	"encoding/json/v2"
	"flag"
	"math/rand/v2"
	"net/http"
	"net/http/httptest"
	"sync"
	"testing"
	"time"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

// testKey is the key of the servers the tests start.
const testKey = "test-key"

func newTestServer(t *lgs.Case, prefs Prefs) lgs.Server {
	srv := httptest.NewServer(newServer(testKey, t.Rand(), prefs, t.Clock().Now))
	t.Cleanup(srv.Close)
	return lgs.Server{URL: srv.URL, Header: http.Header{"Authorization": {"Bearer " + testKey}}}
}

// TestServerBaseURL drives one running server as -base-url and -header do,
// the key from the environment.
func TestServerBaseURL(t *testing.T) {
	// The flags are the run's: this test would replace a -base-url given to
	// it, and could not take its -header back out.
	if flag.Lookup("base-url").Value.String() != "" {
		t.Skip("-base-url is given")
	}
	srv := httptest.NewServer(resettable(testKey))
	t.Cleanup(srv.Close)
	t.Setenv("NOTES_KEY", testKey)
	for name, value := range map[string]string{"base-url": srv.URL, "header": "Authorization: Bearer $NOTES_KEY"} {
		if err := flag.Set(name, value); err != nil {
			t.Fatal(err)
		}
	}
	t.Cleanup(func() { _ = flag.Set("base-url", "") })
	TestServer(t)
}

// resettable is newServer with POST /reset, which starts it over, and POST
// /test/clock, which moves its clock ({"seconds": n}) or sets it ({"now": t}).
// Each start has its own source, seeded alike, so a case's versions do not hang
// on the cases before it.
func resettable(key string) http.Handler {
	var clock lgs.Clock
	start := func(prefs Prefs) http.Handler {
		return newServer(key, rand.New(rand.NewPCG(1, 2)), prefs, clock.Now)
	}
	var mu sync.Mutex
	cur := start(Prefs{})
	mux := http.NewServeMux()
	// The body is the config, in the spec's JSON form.
	mux.HandleFunc("POST /reset", func(w http.ResponseWriter, r *http.Request) {
		var prefs Prefs
		if err := json.UnmarshalRead(r.Body, &prefs); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		mu.Lock()
		cur = start(prefs)
		mu.Unlock()
	})
	mux.HandleFunc("POST /test/clock", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Seconds int        `json:"seconds"`
			Now     *time.Time `json:"now"`
		}
		if err := json.UnmarshalRead(r.Body, &req); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		if req.Now != nil {
			clock.Set(*req.Now)
		}
		clock.Advance(time.Duration(req.Seconds) * time.Second)
	})
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		h := cur
		mu.Unlock()
		h.ServeHTTP(w, r)
	})
	return requireKey(key, mux)
}
