package notes

import (
	"flag"
	"math/rand/v2"
	"net/http"
	"net/http/httptest"
	"sync"
	"testing"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

// testKey is the key of the servers the tests start.
const testKey = "test-key"

func newTestServer(t *lgs.Case) lgs.Server {
	srv := httptest.NewServer(newServer(testKey, t.Rand()))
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

// resettable is newServer with POST /reset, which starts it over. Each start
// has its own source, seeded alike, so a case's versions do not hang on the
// cases before it.
func resettable(key string) http.Handler {
	start := func() http.Handler { return newServer(key, rand.New(rand.NewPCG(1, 2))) }
	var mu sync.Mutex
	cur := start()
	mux := http.NewServeMux()
	mux.HandleFunc("POST /reset", func(http.ResponseWriter, *http.Request) {
		mu.Lock()
		cur = start()
		mu.Unlock()
	})
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		h := cur
		mu.Unlock()
		h.ServeHTTP(w, r)
	})
	return requireKey(key, mux)
}
