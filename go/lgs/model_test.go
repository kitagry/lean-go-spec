package lgs

import (
	"testing"
	"time"
)

// A failure shows the handler's answer as the model writes one: JSON, and
// null for an operation without an answer.
func TestAnswerText(t *testing.T) {
	for _, c := range []struct {
		got  any
		want string
	}{
		{struct{}{}, "null"},
		{struct {
			N uint64 `json:"n"`
		}{3}, `{"n":3}`},
		{time.Date(2027, 1, 1, 14, 0, 0, 0, time.UTC), `"2027-01-01T14:00:00Z"`},
	} {
		if got := answerText(c.got); got != c.want {
			t.Errorf("answerText(%#v) = %s, want %s", c.got, got, c.want)
		}
	}
}
