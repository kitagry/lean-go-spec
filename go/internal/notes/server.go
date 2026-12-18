package notes

import (
	"context"
	"encoding/json/v2"
	"errors"
	"math/rand/v2"
	"net/http"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
)

// memory keeps the notes in memory. Each version is a random string, so a
// test can only learn it from an answer. bug is NOTES_BUG.
type memory struct {
	mu    sync.Mutex
	notes []NoteView
	bug   string
	// rnd makes the versions: the test seeds it from the case.
	rnd *rand.Rand
	// muted are the config's tags: their notes never come up in Next.
	muted []string
	// now is the server's clock; Next answers perDay notes a day at most.
	now    func() time.Time
	perDay int
	shown  int
	day    int64
}

// tokyo is the zone the notes' days are counted in.
var tokyo = time.FixedZone("JST", 9*3600)

// dayOf is the day t falls in: days begin at 04:00 in Tokyo.
// Bug "dayAtMidnight": they begin at midnight.
func (m *memory) dayOf(t time.Time) int64 {
	start := 4 * time.Hour
	if m.bug == "dayAtMidnight" {
		start = 0
	}
	local := t.In(tokyo).Add(-start)
	return time.Date(local.Year(), local.Month(), local.Day(), 0, 0, 0, 0, time.UTC).Unix() / 86400
}

func (m *memory) newVersion() Echo { return Echo("v-" + strconv.FormatUint(m.rnd.Uint64(), 36)) }

func (m *memory) Add(_ context.Context, text Text, title Optional[string], tags Optional[Tags]) (NoteID, error) {
	return m.add(strings.TrimSpace(text.Val()), title, tags), nil
}

// add stores text as it is given: Add trims it, the bug "noTrim" does not.
func (m *memory) add(text string, title Optional[string], tags Optional[Tags]) NoteID {
	m.mu.Lock()
	defer m.mu.Unlock()
	id := NoteID(len(m.notes))
	var names []string
	for _, tag := range tags.Val.Val() {
		names = append(names, tag.Val())
	}
	m.notes = append(m.notes, NoteView{ID: id, Text: text, Title: title, Tags: names, Version: m.newVersion()})
	return id
}

func (m *memory) Edit(_ context.Context, id NoteID, text Text, version Echo) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(id) >= len(m.notes) {
		return ErrNotFound
	}
	n := &m.notes[id]
	// Bug "noVersionCheck": any version is taken.
	if version != n.Version && m.bug != "noVersionCheck" {
		return ErrConflict
	}
	n.Text = strings.TrimSpace(text.Val())
	// Bug "sameVersion": an edit keeps the version.
	if m.bug != "sameVersion" {
		n.Version = m.newVersion()
	}
	return nil
}

func (m *memory) Get(_ context.Context, id NoteID) (NoteView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(id) >= len(m.notes) {
		return NoteView{}, ErrNotFound
	}
	return m.notes[id], nil
}

func (m *memory) Next(context.Context) (*NoteID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	now := m.now()
	day := m.dayOf(now)
	if day != m.day {
		m.day, m.shown = day, 0
	}
	if m.shown >= m.perDay {
		return nil, nil
	}
	for i := range m.notes {
		n := &m.notes[i]
		// Bug "remindStrict": a note comes back only after its time, not at it.
		due := !n.RemindAt.Set || !n.RemindAt.Val.After(now)
		if m.bug == "remindStrict" {
			due = !n.RemindAt.Set || n.RemindAt.Val.Before(now)
		}
		// Bug "mutedIgnored": the muted tags are not looked at.
		muted := m.bug != "mutedIgnored" && slices.ContainsFunc(n.Tags, func(tag string) bool {
			return slices.Contains(m.muted, tag)
		})
		if !n.Read && due && !muted {
			n.Read = true
			m.shown++
			id := n.ID
			return &id, nil
		}
	}
	return nil, nil
}

func (m *memory) Snooze(_ context.Context, id NoteID, minutes Minutes) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(id) >= len(m.notes) {
		return ErrNotFound
	}
	n := &m.notes[id]
	n.RemindAt = Optional[time.Time]{Val: m.now().Add(time.Duration(minutes.Val()) * time.Minute).UTC(), Set: true}
	// Bug "snoozeForever": a note already read stays read, so it never comes back.
	if m.bug != "snoozeForever" {
		n.Read = false
	}
	return nil
}

// newServer serves the notes as a REST API: ids count from 1, a new note is
// answered with 201, and no unread note with 204. A title and tags may be left
// out or null; an answer leaves out a title that is not there, and links the
// note ("self"). It checks its input by hand, as a server does: the text is
// trimmed and not blank, a tag has 2 to 20 runes, no comma and no space, at
// most ten tags. Every request needs "Authorization: Bearer <key>", else 401.
// NOTES_BUG plants a bug in it.
func newServer(key string, rnd *rand.Rand, prefs Prefs, now func() time.Time) http.Handler {
	bug := os.Getenv("NOTES_BUG")
	var muted []string
	for _, tag := range prefs.Muted {
		muted = append(muted, tag.Val())
	}
	h := &memory{bug: bug, rnd: rnd, muted: muted, now: now, perDay: int(prefs.PerDay.Val())}
	h.day = h.dayOf(now())
	mux := http.NewServeMux()
	mux.HandleFunc("POST /notes", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Text  *string   `json:"text"`
			Title *string   `json:"title"`
			Tags  *[]string `json:"tags"`
		}
		if err := json.UnmarshalRead(r.Body, &req); err != nil || req.Text == nil {
			http.Error(w, "text is required", http.StatusBadRequest)
			return
		}
		// Bug "tagsRequired": a note without tags is refused.
		if bug == "tagsRequired" && req.Tags == nil {
			http.Error(w, "tags are required", http.StatusBadRequest)
			return
		}
		if why := checkInput(bug, *req.Text, req.Title, req.Tags, h); why != "" {
			http.Error(w, why, http.StatusBadRequest)
			return
		}
		var title Optional[string]
		if req.Title != nil {
			title = Optional[string]{Val: *req.Title, Set: true}
		}
		var tags Optional[Tags]
		if req.Tags != nil {
			var list []Tag
			for _, name := range *req.Tags {
				// Checked by checkInput, so built directly (NewTag would refuse a
				// comma that a bug let through).
				list = append(list, Tag{val: name})
			}
			tags = Optional[Tags]{Val: Tags{val: list}, Set: true}
		}
		var id NoteID
		if bug == "noTrim" {
			// Stored as sent, not trimmed.
			id = h.add(*req.Text, title, tags)
		} else {
			id, _ = h.Add(r.Context(), Text{val: *req.Text}, title, tags)
		}
		w.WriteHeader(http.StatusCreated)
		_ = json.MarshalWrite(w, uint64(id)+1)
	})
	mux.HandleFunc("GET /notes/{id}", func(w http.ResponseWriter, r *http.Request) {
		n, err := strconv.ParseUint(r.PathValue("id"), 10, 32)
		if err != nil || n == 0 {
			http.Error(w, "no such note", http.StatusNotFound)
			return
		}
		v, err := h.Get(r.Context(), NoteID(n-1))
		if errors.Is(err, ErrNotFound) {
			http.Error(w, err.Error(), http.StatusNotFound)
			return
		}
		tags := v.Tags
		if tags == nil {
			tags = []string{}
		}
		out := map[string]any{"id": uint64(v.ID) + 1, "text": v.Text, "tags": tags, "read": v.Read, "version": v.Version,
			"self": "/notes/" + strconv.FormatUint(uint64(v.ID)+1, 10)}
		// Bug "titleAlways": a note without a title answers an empty one.
		if v.Title.Set || bug == "titleAlways" {
			out["title"] = v.Title.Val
		}
		if v.RemindAt.Set {
			out["remindAt"] = v.RemindAt.Val.Format(time.RFC3339)
		}
		_ = json.MarshalWrite(w, out)
	})
	mux.HandleFunc("POST /notes/next", func(w http.ResponseWriter, r *http.Request) {
		id, _ := h.Next(r.Context())
		if id == nil {
			// Bug "emptyAs200": nothing to read answers 200 with an empty body.
			if bug == "emptyAs200" {
				return
			}
			w.WriteHeader(http.StatusNoContent)
			return
		}
		_ = json.MarshalWrite(w, uint64(*id)+1)
	})
	mux.HandleFunc("POST /notes/{id}/snooze", func(w http.ResponseWriter, r *http.Request) {
		n, err := strconv.ParseUint(r.PathValue("id"), 10, 32)
		if err != nil || n == 0 {
			http.Error(w, "no such note", http.StatusNotFound)
			return
		}
		// Minutes reads a number as the spec does (1e2 is 100) and checks 1 to 1440.
		var req struct {
			Minutes *Minutes `json:"minutes"`
		}
		if err := json.UnmarshalRead(r.Body, &req); err != nil || req.Minutes == nil {
			http.Error(w, "minutes: 1 to 1440", http.StatusBadRequest)
			return
		}
		if err := h.Snooze(r.Context(), NoteID(n-1), *req.Minutes); errors.Is(err, ErrNotFound) {
			http.Error(w, err.Error(), http.StatusNotFound)
		}
	})
	mux.HandleFunc("PUT /notes/{id}", func(w http.ResponseWriter, r *http.Request) {
		n, err := strconv.ParseUint(r.PathValue("id"), 10, 32)
		if err != nil || n == 0 {
			http.Error(w, "no such note", http.StatusNotFound)
			return
		}
		var req struct {
			Text    *string `json:"text"`
			Version *string `json:"version"`
		}
		if err := json.UnmarshalRead(r.Body, &req); err != nil || req.Text == nil || req.Version == nil {
			http.Error(w, "text and version are required", http.StatusBadRequest)
			return
		}
		if why := checkInput(bug, *req.Text, nil, nil, h); why != "" {
			http.Error(w, why, http.StatusBadRequest)
			return
		}
		switch err := h.Edit(r.Context(), NoteID(n-1), Text{val: *req.Text}, Echo(*req.Version)); {
		case errors.Is(err, ErrNotFound):
			http.Error(w, err.Error(), http.StatusNotFound)
		case errors.Is(err, ErrConflict):
			http.Error(w, err.Error(), http.StatusConflict)
		}
	})
	return requireKey(key, mux)
}

// requireKey answers 401 to a request without "Authorization: Bearer <key>".
func requireKey(key string, h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Header.Get("Authorization") != "Bearer "+key {
			http.Error(w, "unauthorized", http.StatusUnauthorized)
			return
		}
		h.ServeHTTP(w, r)
	})
}

// checkInput is the server's own input check: "" when the input is fine.
func checkInput(bug, text string, title *string, tags *[]string, h *memory) string {
	if strings.TrimSpace(text) == "" {
		return "text is blank"
	}
	maxText := 200
	if bug == "textLimit199" {
		maxText = 199
	}
	if utf8.RuneCountInString(strings.TrimSpace(text)) > maxText {
		return "text is too long"
	}
	maxTags := 10
	if bug == "tagLimit9" {
		maxTags = 9
	}
	if tags != nil {
		if len(*tags) > maxTags {
			return "too many tags"
		}
		for _, tag := range *tags {
			if n := utf8.RuneCountInString(tag); n < 2 || n > 20 {
				return "a tag has 2 to 20 characters"
			}
			if strings.ContainsAny(tag, " \t\u3000") {
				return "a tag is one word"
			}
			if bug != "commaTag" && strings.Contains(tag, ",") {
				return "a tag has no comma"
			}
		}
	}
	// Bug "uniqueTitle": a title another note has is refused.
	if bug == "uniqueTitle" && title != nil {
		h.mu.Lock()
		defer h.mu.Unlock()
		for _, n := range h.notes {
			if n.Title.Set && n.Title.Val == *title {
				return "the title is taken"
			}
		}
	}
	return ""
}
