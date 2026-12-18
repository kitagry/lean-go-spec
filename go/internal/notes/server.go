package notes

import (
	"context"
	"encoding/json/v2"
	"errors"
	"net/http"
	"os"
	"strconv"
	"sync"
)

// memory keeps the notes in memory.
type memory struct {
	mu    sync.Mutex
	notes []NoteView
}

func (m *memory) Add(_ context.Context, text string, title Optional[string], tags Optional[[]string]) (NoteID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	id := NoteID(len(m.notes))
	m.notes = append(m.notes, NoteView{ID: id, Text: text, Title: title, Tags: tags.Val})
	return id, nil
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
	for i := range m.notes {
		if !m.notes[i].Read {
			m.notes[i].Read = true
			id := m.notes[i].ID
			return &id, nil
		}
	}
	return nil, nil
}

// newServer serves the notes as a REST API: ids count from 1, a new note is
// answered with 201, and no unread note with 204. A title and tags may be left
// out or null; an answer leaves out a title that is not there, and links the
// note ("self"). NOTES_BUG plants a bug in it.
func newServer() http.Handler {
	h := &memory{}
	bug := os.Getenv("NOTES_BUG")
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
		var title Optional[string]
		if req.Title != nil {
			title = Optional[string]{Val: *req.Title, Set: true}
		}
		var tags Optional[[]string]
		if req.Tags != nil {
			tags = Optional[[]string]{Val: *req.Tags, Set: true}
		}
		id, _ := h.Add(r.Context(), *req.Text, title, tags)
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
		out := map[string]any{"id": uint64(v.ID) + 1, "text": v.Text, "tags": tags, "read": v.Read,
			"self": "/notes/" + strconv.FormatUint(uint64(v.ID)+1, 10)}
		// Bug "titleAlways": a note without a title answers an empty one.
		if v.Title.Set || bug == "titleAlways" {
			out["title"] = v.Title.Val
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
	return mux
}
