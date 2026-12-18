package notes

import (
	"net/http/httptest"

	"pgregory.net/rapid"
)

func newTestHandler() Handler { return &memory{} }

func newTestServer(t *rapid.T) string {
	srv := httptest.NewServer(newServer())
	t.Cleanup(srv.Close)
	return srv.URL
}
