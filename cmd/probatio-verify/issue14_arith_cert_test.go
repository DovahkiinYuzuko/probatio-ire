package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func locateVerifyLeanKernel(t *testing.T) string {
	t.Helper()
	if env := strings.TrimSpace(os.Getenv("PROBATIO_LEAN_KERNEL")); env != "" {
		if _, err := os.Stat(env); err == nil {
			return env
		}
		if os.Getenv("PROBATIO_REQUIRE_LEAN") == "1" {
			t.Fatalf("PROBATIO_LEAN_KERNEL=%q does not exist", env)
		}
	}
	exe := "probatio-lean-kernel"
	if runtime.GOOS == "windows" {
		exe += ".exe"
	}
	cand := filepath.Join("..", "..", "formal", "lean", ".lake", "build", "bin", exe)
	if _, err := os.Stat(cand); err == nil {
		abs, err := filepath.Abs(cand)
		if err != nil {
			t.Fatalf("abs path %s: %v", cand, err)
		}
		return abs
	}
	if os.Getenv("PROBATIO_REQUIRE_LEAN") == "1" {
		t.Fatalf("probatio-lean-kernel not found at %s (PROBATIO_REQUIRE_LEAN=1)", cand)
	}
	return ""
}

func TestArithCertEndToEndAndTampering(t *testing.T) {
	tmp := t.TempDir()
	ireCLI := filepath.Join(tmp, "probatio-ire")
	if runtime.GOOS == "windows" {
		ireCLI += ".exe"
	}
	buildCmd := exec.Command("go", "build", "-o", ireCLI, "probatio-ire/cmd/probatio-ire")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("build probatio-ire: %v\n%s", err, out)
	}

	srcPath := filepath.Join(tmp, "main.ire")
	src := `fn count_up() -> int {
  var i: int = 0
  while i < 10 {
    i = i + 1
  }
  return i
}

fn bounded_add(x: int) -> int {
  if x >= 0 {
    if x <= 100 {
      let y: int = x + 1
      return y
    } else {
      return 0
    }
  } else {
    return 0
  }
}
`
	if err := os.WriteFile(srcPath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}

	modDir := filepath.Join(tmp, "mod")
	manifestPath := filepath.Join(tmp, "manifest.json")
	certPath := filepath.Join(tmp, "arith-cert.json")

	mCmd := exec.Command(ireCLI, "manifest", "--json", srcPath)
	var mOut, mErr bytes.Buffer
	mCmd.Stdout = &mOut
	mCmd.Stderr = &mErr
	if err := mCmd.Run(); err != nil {
		t.Fatalf("probatio-ire manifest failed: %v\nstdout: %s\nstderr: %s", err, mOut.String(), mErr.String())
	}
	if err := os.WriteFile(manifestPath, mOut.Bytes(), 0644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(ireCLI, "emit-go", "--out-dir", modDir, "--arith-cert-out", certPath, srcPath).CombinedOutput(); err != nil {
		t.Fatalf("probatio-ire emit-go failed: %v\n%s", err, out)
	}

	// 1. Valid certificate passes Go 1-pass verifier.
	var stdout, stderr bytes.Buffer
	code := run([]string{"--json", "--arith-cert", certPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitPass {
		t.Fatalf("expected PASS (0) for valid arith-cert, got %d\nstdout: %s\nstderr: %s", code, stdout.String(), stderr.String())
	}

	// 2. If Lean kernel is built (or required), verify double-check passes.
	kernelPath := locateVerifyLeanKernel(t)
	if kernelPath != "" {
		stdout.Reset()
		stderr.Reset()
		code = run([]string{"--json", "--arith-cert", certPath, "--lean-kernel", kernelPath, modDir, manifestPath}, &stdout, &stderr)
		if code != exitPass {
			t.Fatalf("expected PASS (0) with --lean-kernel, got %d\nstdout: %s\nstderr: %s", code, stdout.String(), stderr.String())
		}
	}

	certRaw, err := os.ReadFile(certPath)
	if err != nil {
		t.Fatal(err)
	}

	// 3. Tampered manifest_sha256 -> FAIL.
	var doc arithCertDocJSON
	if err := json.Unmarshal(certRaw, &doc); err != nil {
		t.Fatal(err)
	}
	badHash := doc
	badHash.ManifestSHA256 = strings.Repeat("0", 64)
	badHashPath := filepath.Join(tmp, "bad_hash.json")
	writeJSONTestFile(t, badHashPath, badHash)
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", badHashPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitFail || !strings.Contains(stdout.String(), "ARITH_CERT_HASH_MISMATCH") {
		t.Fatalf("expected FAIL ARITH_CERT_HASH_MISMATCH, got %d\nstdout: %s", code, stdout.String())
	}

	// 4. Tampered loop head invariant (narrowed upper bound -> not a post-fixpoint) -> FAIL.
	var badLoop arithCertDocJSON
	if err := json.Unmarshal(certRaw, &badLoop); err != nil {
		t.Fatal(err)
	}
	narrowed := false
	var shrinkLoop func(s *arithCertStmtJSON)
	shrinkLoop = func(s *arithCertStmtJSON) {
		if s == nil || narrowed {
			return
		}
		if s.Kind == "while_cmp" && s.HeadInv != nil {
			for i := range s.HeadInv.Vals {
				if s.HeadInv.Vals[i].IV.Hi == "10" && s.HeadInv.Vals[i].IV.Lo == "0" {
					s.HeadInv.Vals[i].IV.Hi = "5"
					narrowed = true
					return
				}
			}
		}
		shrinkLoop(s.S1)
		shrinkLoop(s.S2)
		shrinkLoop(s.Then)
		shrinkLoop(s.Else)
		shrinkLoop(s.Body)
	}
	for i := range badLoop.Funcs {
		if badLoop.Funcs[i].Name == "count_up" {
			shrinkLoop(badLoop.Funcs[i].Body)
		}
	}
	if !narrowed {
		t.Fatalf("could not locate count_up loop head bound [0,10] in cert: %s", string(certRaw))
	}
	badLoopPath := filepath.Join(tmp, "bad_loop.json")
	writeJSONTestFile(t, badLoopPath, badLoop)
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", badLoopPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitFail || !strings.Contains(stdout.String(), "ARITH_CERT_INVALID") {
		t.Fatalf("expected FAIL ARITH_CERT_INVALID for narrowed loop invariant, got %d\nstdout: %s", code, stdout.String())
	}
	if kernelPath != "" {
		stdout.Reset()
		stderr.Reset()
		// Also verify Lean kernel directly rejects the tampered cert body.
		var countUp arithCertFuncJSON
		for _, fn := range badLoop.Funcs {
			if fn.Name == "count_up" {
				countUp = fn
			}
		}
		reqBytes, err := json.Marshal(leanCertReq{Cmd: "verify_cert", Entry: countUp.Entry, Body: countUp.Body})
		if err != nil {
			t.Fatalf("marshal lean request: %v", err)
		}
		cmd := exec.Command(kernelPath)
		cmd.Stdin = bytes.NewReader(reqBytes)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("lean kernel rejected badly: %v\n%s", err, out)
		}
		var resp leanCertResp
		if err := json.Unmarshal(bytes.TrimSpace(out), &resp); err != nil {
			t.Fatalf("parse lean resp: %v (%s)", err, out)
		}
		if !resp.OK || resp.Valid {
			t.Fatalf("expected lean kernel valid=false for tampered loop invariant, got %s", out)
		}
	}

	// 5. Duplicate JSON key -> FAIL.
	dupPath := filepath.Join(tmp, "dup.json")
	if err := os.WriteFile(dupPath, []byte(`{"version":1,"version":1,"manifest_sha256":"","funcs":[]}`), 0644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", dupPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitFail || !strings.Contains(stdout.String(), "ARITH_CERT_INVALID") {
		t.Fatalf("expected FAIL for duplicate JSON key, got %d\nstdout: %s", code, stdout.String())
	}

	// 6. Fail-closed when --lean-kernel path does not exist -> FAIL.
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", certPath, "--lean-kernel", filepath.Join(tmp, "missing-kernel"), modDir, manifestPath}, &stdout, &stderr)
	if code != exitFail || !strings.Contains(stdout.String(), "ARITH_CERT_LEAN_KERNEL_FAILED") {
		t.Fatalf("expected FAIL ARITH_CERT_LEAN_KERNEL_FAILED for missing kernel, got %d\nstdout: %s", code, stdout.String())
	}

	// 7. --lean-kernel without --arith-cert -> USAGE (3).
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--lean-kernel", filepath.Join(tmp, "x"), modDir, manifestPath}, &stdout, &stderr)
	if code != exitUsage {
		t.Fatalf("expected USAGE (3) for --lean-kernel without --arith-cert, got %d", code)
	}

	// 8. Unsupported function -> INCONCLUSIVE (2), never silently PASS.
	var unsup arithCertDocJSON
	if err := json.Unmarshal(certRaw, &unsup); err != nil {
		t.Fatal(err)
	}
	unsup.Funcs[0].Supported = false
	unsup.Funcs[0].UnsupportedReason = "simulated unsupported construct"
	unsupPath := filepath.Join(tmp, "unsup.json")
	writeJSONTestFile(t, unsupPath, unsup)
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", unsupPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitInconclusive || !strings.Contains(stdout.String(), "ARITH_CERT_UNSUPPORTED") {
		t.Fatalf("expected INCONCLUSIVE (2) ARITH_CERT_UNSUPPORTED, got %d\nstdout: %s", code, stdout.String())
	}

	// 9. Missing go_sources binding (forged skip cert) -> FAIL ARITH_CERT_SOURCE_MISMATCH.
	var noSrc arithCertDocJSON
	if err := json.Unmarshal(certRaw, &noSrc); err != nil {
		t.Fatal(err)
	}
	noSrc.GoSources = nil
	for i := range noSrc.Funcs {
		noSrc.Funcs[i].Body = &arithCertStmtJSON{Kind: "skip"}
	}
	noSrcPath := filepath.Join(tmp, "forged_skip.json")
	writeJSONTestFile(t, noSrcPath, noSrc)
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", noSrcPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitFail || !strings.Contains(stdout.String(), "ARITH_CERT_SOURCE_MISMATCH") {
		t.Fatalf("expected FAIL ARITH_CERT_SOURCE_MISMATCH for forged skip cert, got %d\nstdout: %s", code, stdout.String())
	}

	// 10. Tampered main.go (1 byte appended comment) invalidates go_sources binding -> FAIL.
	mainGoPath := filepath.Join(modDir, "main.go")
	origMainGo, err := os.ReadFile(mainGoPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(mainGoPath, append(append([]byte{}, origMainGo...), []byte("\n// tampered\n")...), 0644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", certPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitFail || !strings.Contains(stdout.String(), "ARITH_CERT_SOURCE_MISMATCH") {
		t.Fatalf("expected FAIL ARITH_CERT_SOURCE_MISMATCH for tampered main.go, got %d\nstdout: %s", code, stdout.String())
	}
	if err := os.WriteFile(mainGoPath, origMainGo, 0644); err != nil {
		t.Fatal(err)
	}

	// 11. Duplicate var id in entry vals -> FAIL ARITH_CERT_INVALID.
	var dupVar arithCertDocJSON
	if err := json.Unmarshal(certRaw, &dupVar); err != nil {
		t.Fatal(err)
	}
	dupVar.Funcs[0].Entry.Vals = append(dupVar.Funcs[0].Entry.Vals,
		arithCertValJSON{Var: 99, IV: arithCertIVJSON{Lo: "0", Hi: "1"}},
		arithCertValJSON{Var: 99, IV: arithCertIVJSON{Lo: "0", Hi: "2"}},
	)
	dupVarPath := filepath.Join(tmp, "dup_var.json")
	writeJSONTestFile(t, dupVarPath, dupVar)
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--json", "--arith-cert", dupVarPath, modDir, manifestPath}, &stdout, &stderr)
	if code != exitFail || !strings.Contains(stdout.String(), "ARITH_CERT_INVALID") {
		t.Fatalf("expected FAIL ARITH_CERT_INVALID for duplicate var id, got %d\nstdout: %s", code, stdout.String())
	}
}

func writeJSONTestFile(t *testing.T, path string, v any) {
	t.Helper()
	b, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, b, 0644); err != nil {
		t.Fatal(err)
	}
}
