package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestStep2StdlibOpaqueAndLiftingEndToEnd(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	src := `
import "std/bytes"
import "std/math"
import "std/math/big"
import "std/math/bits"
import "std/path"
import "std/strconv"
import "std/strings"
import "std/unicode/utf8"

type Port = int where 1..65535

extern pure fn strconv.Atoi(s: string) -> Result<Port, Error> from error as parsePort
extern fn os.LookupEnv(key: string) -> Option<string> from bool as lookupEnv

fn computeSummary() -> string {
	let parts = strSplit("alpha,beta,gamma", ",")
	let joined = strJoin(parts, "-")
	let upBytes = bytesToUpper(bytesFromString("hello"))
	let bLen = len(upBytes)
	let ones = bitsOnesCount64(uint64FromInt(15))
	let f64 = strconvFormatInt(9000000000000, 10)
	let rOk = utf8ValidString("日本語")
	let rRune = utf8ValidRune(65)
	let cleaned = pathClean("/a/b/../c")
	let sq = mathSqrt(16.0)
	let a = bigNewInt(9000000000000000000)
	let b = a.mul(a)
	let p1 = match strconvAtoi("42") {
		Ok(v) => toString(v),
		Err(e) => "err:" + toString(e),
	}
	let p2 = match parsePort("8080") {
		Ok(v) => toString(v),
		Err(e) => "err:" + toString(e),
	}
	let p3 = match parsePort("70000") {
		Ok(_) => "bad-ok",
		Err(_) => "rejected",
	}
	return joined + "|" + bytesToString(upBytes) + ":" + toString(bLen) + "|ones=" + toString(ones) + "|i64=" + f64 + "|utf8=" + toString(rOk) + "," + toString(rRune) + "|path=" + cleaned + "|sq=" + toString(sq) + "|a=" + a.string() + "|b=" + b.string() + "|" + p1 + "|" + p2 + "|" + p3
}

entry flow main() -> Result<Unit, Error> {
	let ev = match lookupEnv("PIRE_STEP2_TOKEN") {
		Some(v) => v,
		None => "missing",
	}
	let evMissing = match lookupEnv("PIRE_STEP2_ABSENT_XYZ") {
		Some(v) => v,
		None => "none",
	}
	print(computeSummary() + "|env=" + ev + "," + evMissing)
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	modDir, manifestPath := emitExample(t, compiler, srcDir)

	// Generated sealed.go must deep-clone *big.Int on both Wrap and Unwrap.
	sealedRaw, err := os.ReadFile(filepath.Join(modDir, "internal/sealed/sealed.go"))
	if err != nil {
		t.Fatal(err)
	}
	sealedStr := string(sealedRaw)
	if !strings.Contains(sealedStr, "clone_BigInt") || !strings.Contains(sealedStr, "Wrap_BigInt") || !strings.Contains(sealedStr, "Unwrap_BigInt") {
		t.Fatalf("expected clone_BigInt/Wrap_BigInt/Unwrap_BigInt in sealed.go:\n%s", sealedStr)
	}
	// Generated main.go must copy slice/bytes arguments defensively.
	mainRaw, err := os.ReadFile(filepath.Join(modDir, "main.go"))
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(mainRaw), "rt.CopyListToSlice") || !strings.Contains(string(mainRaw), "rt.CopyBytes") {
		t.Fatalf("expected defensive rt.Copy* wrappers in main.go:\n%s", string(mainRaw))
	}

	// Verify cleanly with probatio-verify.
	code, rep := runVerifyJSON(t, modDir, manifestPath)
	if code != exitPass || rep.Verdict != "PASS" {
		t.Fatalf("expected PASS, got exit=%d verdict=%s findings=%+v", code, rep.Verdict, rep.Findings)
	}

	// Build and run generated binary.
	binPath := filepath.Join(t.TempDir(), exeName("app"))
	bcmd := exec.Command("go", "build", "-o", binPath, ".")
	bcmd.Dir = modDir
	if out, err := bcmd.CombinedOutput(); err != nil {
		t.Fatalf("go build generated module failed: %v\n%s", err, out)
	}
	rcmd := exec.Command(binPath)
	rcmd.Env = append(os.Environ(), "PIRE_STEP2_TOKEN=ok-token")
	out, err := rcmd.CombinedOutput()
	if err != nil {
		t.Fatalf("run generated binary failed: %v\n%s", err, out)
	}
	got := strings.TrimSpace(string(out))
	want := "alpha-beta-gamma|HELLO:5|ones=4|i64=9000000000000|utf8=true,true|path=/a/c|sq=4|a=9000000000000000000|b=81000000000000000000000000000000000000|42|8080|rejected|env=ok-token,none"
	if got != want {
		t.Fatalf("runtime output mismatch:\ngot:  %s\nwant: %s", got, want)
	}

	// Tamper main.go by stripping rt.CopyBytes(...) -> verifier must FAIL with UNCOPIED_FFI_ARG.
	mainStr := string(mainRaw)
	anchor := strings.Index(mainStr, ".ToUpper(rt.CopyBytes(")
	if anchor < 0 {
		t.Fatalf("failed to locate .ToUpper(rt.CopyBytes( for tamper check")
	}
	idx := anchor + len(".ToUpper(")
	startArg := idx + len("rt.CopyBytes(")
	depth := 1
	endArg := -1
	for i := startArg; i < len(mainStr); i++ {
		if mainStr[i] == '(' {
			depth++
		} else if mainStr[i] == ')' {
			depth--
			if depth == 0 {
				endArg = i
				break
			}
		}
	}
	if endArg < 0 {
		t.Fatalf("failed to match parentheses for rt.CopyBytes call")
	}
	tampered := mainStr[:idx] + mainStr[startArg:endArg] + mainStr[endArg+1:]
	if err := os.WriteFile(filepath.Join(modDir, "main.go"), []byte(tampered), 0o644); err != nil {
		t.Fatal(err)
	}
	tcode, trep := runVerifyJSON(t, modDir, manifestPath)
	if tcode != exitFail || !hasFinding(trep, "FAIL", "UNCOPIED_FFI_ARG") {
		t.Fatalf("expected FAIL/UNCOPIED_FFI_ARG after stripping rt.CopyBytes, got exit=%d findings=%+v", tcode, trep.Findings)
	}
}

func TestStep2RejectsUncloneableOpaquePointer(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	src := `
opaque type Buf = *"bytes".Buffer
entry flow main() -> Result<Unit, Error> {
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "bad.ire"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(compiler, "check", srcDir).CombinedOutput()
	if err == nil || !strings.Contains(string(out), "E_FFI_OPAQUE_PTR") {
		t.Fatalf("expected E_FFI_OPAQUE_PTR, err=%v out=%s", err, out)
	}
}

func TestStep2PurityLockVerifyAndTamperFailClosed(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	// unicode/utf8.FullRuneInString is transitively init-pure and deliberately outside curated knownPureStdlib.
	src := `
extern pure fn unicode/utf8.FullRuneInString(s: string) -> bool as fullRune

fn checkText(s: string) -> bool {
	return fullRune(s)
}

entry flow main() -> Result<Unit, Error> {
	print(toString(checkText("hello")))
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	modDir, manifestPath := emitExample(t, compiler, srcDir)

	// Without lockfile -> INCONCLUSIVE / UNVERIFIED_EFFECT.
	code0, rep0 := runVerifyJSON(t, modDir, manifestPath)
	if code0 != exitInconclusive || !hasFinding(rep0, "INCONCLUSIVE", "UNVERIFIED_EFFECT") {
		t.Fatalf("expected INCONCLUSIVE/UNVERIFIED_EFFECT without lockfile, got exit=%d findings=%+v", code0, rep0.Findings)
	}

	// Scan real GOROOT strconv via CLI.
	lockPath := filepath.Join(t.TempDir(), "purity.lock.json")
	if out, err := exec.Command(compiler, "scan-purity", "--pkg", "unicode/utf8", "--out", lockPath).CombinedOutput(); err != nil {
		t.Fatalf("scan-purity failed: %v\n%s", err, out)
	}

	// With valid lockfile -> PASS + recorded in proof_summary.proved.
	repOK := verifyModuleWithOptions(modDir, manifestPath, lockPath)
	if repOK.Verdict != "PASS" {
		t.Fatalf("expected PASS with valid purity lock, got verdict=%s findings=%+v", repOK.Verdict, repOK.Findings)
	}
	foundProof := false
	for _, item := range repOK.ProofSummary.Proved {
		if strings.Contains(item, "unicode/utf8.FullRuneInString") {
			foundProof = true
		}
	}
	if !foundProof {
		t.Fatalf("expected unicode/utf8.FullRuneInString in proof_summary.proved, got %+v", repOK.ProofSummary.Proved)
	}

	// Tamper a file digest -> FAIL / PURITY_LOCK_MISMATCH.
	rawLock, err := os.ReadFile(lockPath)
	if err != nil {
		t.Fatal(err)
	}
	orig := string(rawLock)
	idx := strings.Index(orig, `"utf8.go": "`)
	if idx < 0 {
		t.Fatalf("utf8.go digest not found in purity.lock.json")
	}
	pos := idx + len(`"utf8.go": "`)
	repl := "0"
	if orig[pos] == '0' {
		repl = "1"
	}
	tamperedDigest := orig[:pos] + repl + orig[pos+1:]
	badDigestPath := filepath.Join(t.TempDir(), "bad_digest.lock.json")
	if err := os.WriteFile(badDigestPath, []byte(tamperedDigest), 0o644); err != nil {
		t.Fatal(err)
	}
	repBad := verifyModuleWithOptions(modDir, manifestPath, badDigestPath)
	if repBad.Verdict != "FAIL" || !hasFinding(repBad, "FAIL", "PURITY_LOCK_MISMATCH") {
		t.Fatalf("expected FAIL/PURITY_LOCK_MISMATCH on tampered digest, got verdict=%s findings=%+v", repBad.Verdict, repBad.Findings)
	}

	// Tamper go_version -> FAIL / PURITY_LOCK_MISMATCH.
	badVer := strings.Replace(orig, `"go_version": "`, `"go_version": "tampered-`, 1)
	badVerPath := filepath.Join(t.TempDir(), "bad_ver.lock.json")
	if err := os.WriteFile(badVerPath, []byte(badVer), 0o644); err != nil {
		t.Fatal(err)
	}
	repBadVer := verifyModuleWithOptions(modDir, manifestPath, badVerPath)
	if repBadVer.Verdict != "FAIL" || !hasFinding(repBadVer, "FAIL", "PURITY_LOCK_MISMATCH") {
		t.Fatalf("expected FAIL/PURITY_LOCK_MISMATCH on tampered go_version, got verdict=%s findings=%+v", repBadVer.Verdict, repBadVer.Findings)
	}

	// strconv transitively imports runtime/internal/bytealg init() -> FAIL / PURITY_LOCK_REJECTED under --purity-lock.
	scDir := t.TempDir()
	scSrc := `
extern pure fn strconv.CanBackquote(s: string) -> bool as canBQ
entry flow main() -> Result<Unit, Error> {
	print(toString(canBQ("hello")))
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(scDir, "app.ire"), []byte(scSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	scMod, scManifest := emitExample(t, compiler, scDir)
	scLock := filepath.Join(t.TempDir(), "strconv.lock.json")
	if out, err := exec.Command(compiler, "scan-purity", "--pkg", "strconv", "--out", scLock).CombinedOutput(); err != nil {
		t.Fatalf("scan-purity strconv failed: %v\n%s", err, out)
	}
	repSC := verifyModuleWithOptions(scMod, scManifest, scLock)
	if repSC.Verdict != "FAIL" || !hasFinding(repSC, "FAIL", "PURITY_LOCK_REJECTED") {
		t.Fatalf("expected FAIL/PURITY_LOCK_REJECTED for strconv under strict transitive init, got verdict=%s findings=%+v", repSC.Verdict, repSC.Findings)
	}
}
