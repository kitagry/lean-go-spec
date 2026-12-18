package reservation

import (
	"flag"
	"net/http/httptest"
	"testing"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

// newTestServer starts a fresh REST server for each case of TestServer.
func newTestServer(t *lgs.Case, config Capacity) lgs.Server {
	srv := httptest.NewServer(NewServer(NewMemoryHandler(config)))
	t.Cleanup(srv.Close)
	return lgs.Server{URL: srv.URL}
}

// TestServerBaseURL runs TestServer against one running server, as -base-url
// does, so the reset path of NewResettableServer and lgs.ServerAt is tested.
func TestServerBaseURL(t *testing.T) {
	// The flag is the run's: this test would replace a -base-url given to it.
	if flag.Lookup("base-url").Value.String() != "" {
		t.Skip("-base-url is given")
	}
	srv := httptest.NewServer(NewResettableServer(func(c Capacity) Handler { return NewMemoryHandler(c) }))
	t.Cleanup(srv.Close)
	if err := flag.Set("base-url", srv.URL); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = flag.Set("base-url", "") })
	TestServer(t)
}
