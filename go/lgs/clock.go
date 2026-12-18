package lgs

import (
	"encoding/json/v2"
	"log"
	"strings"
	"sync"
	"time"

	"github.com/google/go-cmp/cmp"
	"pgregory.net/rapid"
)

// Clock is a clock a test moves. Its Now is safe to call from the server's
// goroutines.
type Clock struct {
	mu  sync.Mutex
	now time.Time
}

// Now is the time the clock is at.
func (c *Clock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.now
}

// Set puts the clock at t.
func (c *Clock) Set(t time.Time) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = t
}

// Advance moves the clock by d.
func (c *Clock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

// UseClock draws times (DrawTime) near the clock's now.
func (r *Refs) UseClock(c *Clock) { r.clock = c }

// SyncClock puts the case's clock at the model's time, after a reset.
func (m *Model) SyncClock(t *rapid.T, c *Case) {
	r, err := m.p.Call(map[string]any{"$now": map[string]any{}})
	if err != nil {
		t.Fatal(err)
	}
	var now time.Time
	if err := json.Unmarshal(r.OK, &now); err != nil {
		t.Fatalf("$now: %s: %v", r.OK, err)
	}
	c.Clock().Set(now)
}

// Advance moves a spec's clock by seconds: the model's, the case's, and with
// -base-url the server's, by POSTing {"seconds": n} to advancePath. It fails t
// if the model's new state breaks an invariant (time alone may: an item left
// overdue).
func Advance(t *rapid.T, m *Model, c *Case, srv Server, advancePath string, seconds int) {
	r, err := m.p.Call(map[string]any{"$advance": seconds})
	if err != nil {
		t.Fatal(err)
	}
	var out struct {
		Broken []string `json:"broken"`
	}
	if err := json.Unmarshal(r.OK, &out); err != nil {
		t.Fatalf("$advance: %s: %v", r.OK, err)
	}
	if len(out.Broken) > 0 {
		t.Fatalf("advance %ds: invariants broken: %v", seconds, out.Broken)
	}
	c.Clock().Advance(time.Duration(seconds) * time.Second)
	if *baseURL == "" || advancePath == "" {
		return
	}
	postClock(t, srv, advancePath, map[string]any{"seconds": seconds})
}

// SyncServerClock puts the clock of the server at -base-url at the case's time,
// after a reset, by POSTing {"now": <RFC 3339>} to advancePath. A server the
// tests start takes the case's clock itself (Case.Clock).
func SyncServerClock(t *rapid.T, c *Case, srv Server, advancePath string) {
	if *baseURL == "" || advancePath == "" {
		return
	}
	postClock(t, srv, advancePath, map[string]any{"now": c.Clock().Now().UTC().Format(time.RFC3339)})
}

func postClock(t *rapid.T, srv Server, path string, body any) {
	postJSON(t, strings.TrimSuffix(srv.URL, "/")+path, srv.Header, body, "the clock")
}

var noAdvance sync.Once

// CanAdvance says whether the tests may move the clock: always on a server
// they start, and with -base-url only on one whose routes have an advance
// path. Without one, it says once that the clock stands still.
func CanAdvance(advancePath string) bool {
	if *baseURL == "" || advancePath != "" {
		return true
	}
	noAdvance.Do(func() {
		log.Printf("-base-url: the routes declare no advance path, so the clock stands still")
	})
	return false
}

// timeSteps are the offsets from the case's time a drawn time takes.
var timeSteps = []time.Duration{0, -time.Second, time.Second, -time.Minute, time.Minute,
	-time.Hour, time.Hour, -24 * time.Hour, 24 * time.Hour}

// defaultNow is the case's time for a spec without a clock: the clock stands
// there, and drawn times are near it.
var defaultNow = time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)

// DrawTime draws a time near the case's now (Refs.UseClock; a fixed day for a
// spec without a clock): the same second, one second, a minute, an hour or a
// day either side, so a time just before and just after now both come up.
func DrawTime(t *rapid.T, r *Refs, label string) (time.Time, any, bool) {
	now := defaultNow
	if r.clock != nil {
		now = r.clock.Now()
	}
	at := now.Add(rapid.SampledFrom(timeSteps).Draw(t, label)).Truncate(time.Second)
	if at.Before(time.Unix(0, 0)) {
		at = time.Unix(0, 0)
	}
	at = at.UTC()
	return at, at.Format(time.RFC3339), true
}

// timeToSecond compares times to the second, as the spec writes them: an
// implementation's nanoseconds are not a difference.
var timeToSecond = cmp.Comparer(func(a, b time.Time) bool {
	return a.Truncate(time.Second).Equal(b.Truncate(time.Second))
})
