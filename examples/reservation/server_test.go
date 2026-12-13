package reservation

import (
	"flag"
	"net/http/httptest"
	"testing"

	"pgregory.net/rapid"
)

// newTestServer starts a fresh REST server for each case of TestServer.
func newTestServer(t *rapid.T, config Capacity) string {
	srv := httptest.NewServer(NewServer(NewMemoryHandler(config)))
	t.Cleanup(srv.Close)
	return srv.URL
}

// TestServerBaseURL runs TestServer against one running server, as -base-url
// does, so the reset path of NewResettableServer and lgs.ServerURL is tested.
func TestServerBaseURL(t *testing.T) {
	srv := httptest.NewServer(NewResettableServer(func(c Capacity) Handler { return NewMemoryHandler(c) }))
	t.Cleanup(srv.Close)
	if err := flag.Set("base-url", srv.URL); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = flag.Set("base-url", "") })
	TestServer(t)
}
