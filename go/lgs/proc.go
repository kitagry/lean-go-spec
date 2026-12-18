// Package lgs is the fixed runtime of the tests lean-go-spec generates: it runs
// the Lean reference model CLI of a service and compares a Handler with it.
package lgs

import (
	"bufio"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
)

// ModelPath returns $env if set, otherwise exe in bin, a directory relative to
// the file that calls it (the generated code knows where its lake package builds).
func ModelPath(env, bin, exe string) string {
	if p := os.Getenv(env); p != "" {
		return p
	}
	// bin is relative to the generated file that calls this, so a test finds
	// the build output of its spec's lake package whatever its working directory.
	_, file, _, _ := runtime.Caller(1)
	return filepath.Join(filepath.Dir(file), bin, exe)
}

// Proc is one model process. It serves every rapid run of a test, so process
// start-up is paid once.
type Proc struct {
	in  io.WriteCloser
	out *bufio.Scanner
}

// RequireModelEnv, set to 1, makes a test fail instead of skipping when the
// reference model is not built: for CI that has Lean.
const RequireModelEnv = "LGS_REQUIRE_MODEL"

// Start runs the model at path. Without the model (a CI job with Go only) the
// test is skipped, unless RequireModelEnv is 1.
func Start(t testing.TB, path string) *Proc {
	t.Helper()
	// LookPath, as exec.Command does: <NAME>_MODEL may name a command on PATH.
	_, err := exec.LookPath(path)
	missing := errors.Is(err, fs.ErrNotExist) || errors.Is(err, exec.ErrNotFound)
	if missing && os.Getenv(RequireModelEnv) != "1" {
		t.Skipf("no reference model at %s: run `go generate` (which runs `lake build`) to test against it; %s=1 fails instead", path, RequireModelEnv)
	}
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
		t.Fatalf("start %s (run `go generate`, which runs `lake build`): %v", path, err)
	}
	t.Cleanup(func() {
		_ = in.Close()
		_ = cmd.Wait()
	})
	sc := bufio.NewScanner(out)
	// A list of views can exceed the default 64KiB line limit.
	sc.Buffer(nil, 16<<20)
	return &Proc{in: in, out: sc}
}

// Reply is one line from the model. Exactly one field is set.
type Reply struct {
	OK            jsontext.Value `json:"ok"`
	Error         *string        `json:"error"`
	ProtocolError *string        `json:"protocolError"`
	// Rejected is the model's answer to $observe when the spec does not allow
	// the implementation's answer.
	Rejected *string `json:"rejected"`
}

// Call sends one request and reads one reply. A protocol error is returned as an error.
func (p *Proc) Call(req any) (Reply, error) {
	r, err := p.CallRaw(req)
	if err == nil && r.ProtocolError != nil {
		b, _ := json.Marshal(req)
		return Reply{}, fmt.Errorf("model %s: protocol error: %s", b, *r.ProtocolError)
	}
	return r, err
}

// CallRaw is Call that returns a protocol error as the reply it is: the HTTP
// test expects one for a malformed request.
func (p *Proc) CallRaw(req any) (Reply, error) {
	b, err := json.Marshal(StripAbsent(req))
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
	return r, nil
}
