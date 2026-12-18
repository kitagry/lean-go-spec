package lgs

import (
	"path/filepath"
	"runtime"
	"testing"
)

// Without a built model the test is skipped, and with RequireModelEnv=1 it fails.
func TestStartWithoutModel(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "no-model")

	t.Setenv(RequireModelEnv, "")
	if got := startOutcome(t, missing); got != "skipped" {
		t.Errorf("Start without a model and without %s: %s, want skipped", RequireModelEnv, got)
	}

	t.Setenv(RequireModelEnv, "1")
	if got := startOutcome(t, missing); got != "failed" {
		t.Errorf("Start without a model and with %s=1: %s, want failed", RequireModelEnv, got)
	}
}

// startOutcome runs Start on a testing.TB that records whether it skipped or
// failed, so the failure does not fail this test.
func startOutcome(t *testing.T, path string) string {
	r := &outcomeTB{TB: t, outcome: "started"}
	done := make(chan struct{})
	go func() {
		defer close(done)
		Start(r, path)
	}()
	<-done
	return r.outcome
}

type outcomeTB struct {
	testing.TB
	outcome string
}

func (r *outcomeTB) Helper()              {}
func (r *outcomeTB) Skipf(string, ...any) { r.outcome = "skipped"; runtime.Goexit() }
func (r *outcomeTB) Fatal(...any)         { r.outcome = "failed"; runtime.Goexit() }
func (r *outcomeTB) Fatalf(string, ...any) {
	r.outcome = "failed"
	runtime.Goexit()
}
