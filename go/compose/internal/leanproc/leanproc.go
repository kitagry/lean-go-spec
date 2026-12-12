// Package leanproc runs a Lean reference model CLI as a child process and talks
// JSON Lines to it. In phase 0 this was inlined in the generated test; with two
// models it is the fixed part a generator would ship as a library.
package leanproc

import (
	"bufio"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
)

// Path returns $env if set, otherwise the lake build output for exe.
func Path(env, exe string) string {
	if p := os.Getenv(env); p != "" {
		return p
	}
	// Resolved from this file rather than the test's working directory, so a
	// caller package at any depth finds the same build output.
	_, file, _, _ := runtime.Caller(0)
	return filepath.Join(filepath.Dir(file), "../../../../lean/.lake/build/bin", exe)
}

// Proc is one model process. It serves every rapid run of a test, so process
// start-up is paid once.
type Proc struct {
	in  io.WriteCloser
	out *bufio.Scanner
}

func Start(t testing.TB, path string) *Proc {
	t.Helper()
	cmd := exec.Command(path)
	cmd.Stderr = os.Stderr
	in, err := cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatalf("start %s (run `lake build` in lean/): %v", path, err)
	}
	t.Cleanup(func() {
		_ = in.Close()
		_ = cmd.Wait()
	})
	sc := bufio.NewScanner(out)
	// A ledger or state dump can exceed the default 64KiB line limit.
	sc.Buffer(nil, 16<<20)
	return &Proc{in: in, out: sc}
}

// Reply is one line from the model. Exactly one field is set.
type Reply struct {
	OK            jsontext.Value `json:"ok"`
	Error         *string        `json:"error"`
	ProtocolError *string        `json:"protocolError"`
	State         jsontext.Value `json:"state"`
}

// Call sends one request and reads one reply. A protocol error is returned as an error.
func (p *Proc) Call(req any) (Reply, error) {
	b, err := json.Marshal(req)
	if err != nil {
		return Reply{}, err
	}
	if _, err := p.in.Write(append(b, '\n')); err != nil {
		return Reply{}, err
	}
	if !p.out.Scan() {
		if err := p.out.Err(); err != nil {
			return Reply{}, err
		}
		return Reply{}, io.ErrUnexpectedEOF
	}
	var r Reply
	if err := json.Unmarshal(p.out.Bytes(), &r); err != nil {
		return Reply{}, fmt.Errorf("decode %s: %w", p.out.Bytes(), err)
	}
	if r.ProtocolError != nil {
		return Reply{}, fmt.Errorf("model %s: protocol error: %s", b, *r.ProtocolError)
	}
	return r, nil
}

// Ctor is a Lean constructor with arguments in derived ToJson form:
// {"<ctor>":{"<arg>":<value>,...}}.
func Ctor(name string, args map[string]any) map[string]any {
	return map[string]any{name: args}
}

// Variant splits a derived ToJson value of a sum type into the constructor name
// and its arguments. A constructor without arguments is a bare string.
func Variant(raw jsontext.Value) (string, jsontext.Value, error) {
	var s string
	if err := json.Unmarshal(raw, &s); err == nil {
		return s, nil, nil
	}
	var obj map[string]jsontext.Value
	if err := json.Unmarshal(raw, &obj); err != nil {
		return "", nil, err
	}
	if len(obj) != 1 {
		return "", nil, fmt.Errorf("sum type value must have one constructor: %s", raw)
	}
	for k, v := range obj {
		return k, v, nil
	}
	panic("unreachable")
}
