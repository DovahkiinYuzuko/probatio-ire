package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func init() {
	if os.Getenv("GO_WANT_CLI_MOCK_SOLVER") == "1" {
		if len(os.Args) >= 2 && os.Args[1] == "--version" {
			fmt.Println("mock-z3 1.0.0")
			os.Exit(0)
		}
		reader := bufio.NewReader(os.Stdin)
		buf := make([]byte, 0, 4096)
		tmp := make([]byte, 1024)
		for {
			n, err := reader.Read(tmp)
			if n > 0 {
				buf = append(buf, tmp[:n]...)
				for {
					s := string(buf)
					idxCheck := strings.Index(s, "(check-sat)")
					idxExit := strings.Index(s, "(exit)")
					if idxExit >= 0 && (idxCheck < 0 || idxExit < idxCheck) {
						os.Exit(0)
					}
					if idxCheck >= 0 {
						fmt.Println("unsat")
						buf = buf[idxCheck+len("(check-sat)"):]
						continue
					}
					break
				}
			}
			if err != nil {
				os.Exit(0)
			}
		}
	}
}

func installCLIMockZ3(t *testing.T) string {
	t.Helper()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(exe)
	if err != nil {
		t.Fatal(err)
	}
	name := "z3"
	if runtime.GOOS == "windows" {
		name = "z3.exe"
	}
	p := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(p, data, 0755); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestCLIDiagnoseAndBaselineManifestAndDiffFailOnRelax(t *testing.T) {
	dir := t.TempDir()
	baseSrc := `
type Amount = int where 0..1000
schema Ledger @ "ledger.json" {
  balance: Amount
  secret: string
}
tag Positive(x: Amount) proves (x > 0)
terminal Positive
flow ensurePositive(x: Amount) -> Result<Unit, Error> produces Positive(x) {
  if x <= 0 {
    return Err(error("must be positive"))
  }
  return Ok(unit())
}
entry flow main() -> Result<Unit, Error> {
  ensurePositive(10)?
  return Ok(unit())
}
`
	baseIRE := filepath.Join(dir, "base.ire")
	if err := os.WriteFile(baseIRE, []byte(baseSrc), 0644); err != nil {
		t.Fatal(err)
	}
	code, manOut, stderr := captureCLI(t, "manifest", "--format", "json", baseIRE)
	if code != 0 {
		t.Fatalf("manifest failed (%d): %s", code, stderr)
	}
	baseManPath := filepath.Join(dir, "base.manifest.json")
	if err := os.WriteFile(baseManPath, []byte(manOut), 0644); err != nil {
		t.Fatal(err)
	}

	// 1. Clean diagnose against baseline -> exit 0.
	code, out, stderr := captureCLI(t, "diagnose", "--baseline", baseManPath, "--json", baseIRE)
	if code != 0 {
		t.Fatalf("expected diagnose exit 0, got %d (out=%s err=%s)", code, out, stderr)
	}
	var cleanPayload struct {
		OK      bool   `json:"ok"`
		Verdict string `json:"verdict"`
	}
	if err := json.Unmarshal([]byte(out), &cleanPayload); err != nil {
		t.Fatalf("invalid diagnose json: %v\n%s", err, out)
	}
	if !cleanPayload.OK || cleanPayload.Verdict != "PASS" {
		t.Fatalf("expected PASS, got %+v", cleanPayload)
	}

	// 2. Relaxed contract: read added (MEDIUM privilege expansion) + widened range + dummy gate.
	relaxedSrc := `
type Amount = int where 0..5000
schema Ledger @ "ledger.json" {
  balance: Amount
  secret: string
}
tag Positive(x: Amount) proves (x > 0)
terminal Positive
flow ensurePositive(x: Amount) -> Result<Unit, Error> produces Positive(x) {
  return Ok(unit())
}
entry flow main() -> Result<Unit, Error> read Ledger.secret {
  let _ = Ledger.secret.get()
  ensurePositive(0)?
  return Ok(unit())
}
`
	relaxedIRE := filepath.Join(dir, "relaxed.ire")
	if err := os.WriteFile(relaxedIRE, []byte(relaxedSrc), 0644); err != nil {
		t.Fatal(err)
	}

	// diagnose --json returns exit 1 with structured items.
	code, out, _ = captureCLI(t, "diagnose", "--baseline", baseManPath, "--json", relaxedIRE)
	if code != 1 {
		t.Fatalf("expected diagnose exit 1 for relaxed+broken program, got %d (%s)", code, out)
	}
	if !strings.Contains(out, `"manifest_diff"`) || !strings.Contains(out, `"audit_gaps"`) || !strings.Contains(out, `"code_fix"`) || !strings.Contains(out, `"contract_change"`) {
		t.Fatalf("expected unified diagnose JSON fields, got:\n%s", out)
	}

	// emit-go --baseline-manifest blocks relaxation.
	code, out, _ = captureCLI(t, "emit-go", "--baseline-manifest", baseManPath, "--json", relaxedIRE)
	if code != 1 || !strings.Contains(out, "E_CONTRACT_RELAXED") {
		t.Fatalf("expected emit-go --baseline-manifest to fail with E_CONTRACT_RELAXED, got code=%d out=%s", code, out)
	}

	// manifest --baseline-manifest blocks relaxation.
	code, out, _ = captureCLI(t, "manifest", "--format", "json", "--baseline-manifest", baseManPath, "--json", relaxedIRE)
	if code != 1 || !strings.Contains(out, "E_CONTRACT_RELAXED") {
		t.Fatalf("expected manifest --baseline-manifest to fail with E_CONTRACT_RELAXED, got code=%d out=%s", code, out)
	}

	// diff --fail-on-relax blocks MEDIUM read_added even when there are no HIGH entries.
	mediumOnlySrc := strings.Replace(baseSrc, `entry flow main() -> Result<Unit, Error> {`, `entry flow main() -> Result<Unit, Error> read Ledger.secret {`, 1)
	mediumOnlySrc = strings.Replace(mediumOnlySrc, `  ensurePositive(10)?`, "  let _ = Ledger.secret.get()\n  ensurePositive(10)?", 1)
	mediumIRE := filepath.Join(dir, "medium.ire")
	if err := os.WriteFile(mediumIRE, []byte(mediumOnlySrc), 0644); err != nil {
		t.Fatal(err)
	}
	// Legacy --fail-on-expand stays exit 0 (HIGH-only backward compat).
	code, out, _ = captureCLI(t, "diff", "--fail-on-expand", "--json", baseManPath, mediumIRE)
	if code != 0 {
		t.Fatalf("expected legacy diff --fail-on-expand exit 0 for MEDIUM-only read_added, got %d (%s)", code, out)
	}
	// New --fail-on-relax returns exit 1.
	code, out, _ = captureCLI(t, "diff", "--fail-on-relax", "--json", baseManPath, mediumIRE)
	if code != 1 || !strings.Contains(out, `"has_relaxation": true`) {
		t.Fatalf("expected diff --fail-on-relax exit 1 with has_relaxation=true, got code=%d out=%s", code, out)
	}
}

func TestCLIProofLockSignAndVerifyE2E(t *testing.T) {
	dir := t.TempDir()
	priv := filepath.Join(dir, "signer.priv.json")
	pub := filepath.Join(dir, "signer.pub.json")
	otherPriv := filepath.Join(dir, "other.priv.json")
	otherPub := filepath.Join(dir, "other.pub.json")
	signedLock := filepath.Join(dir, "signed.proof.lock.json")
	unsignedLock := filepath.Join(dir, "unsigned.proof.lock.json")

	if code, _, stderr := captureCLI(t, "witness", "keygen", "--priv-out", priv, "--pub-out", pub); code != 0 {
		t.Fatalf("keygen failed (%d): %s", code, stderr)
	}
	if code, _, stderr := captureCLI(t, "witness", "keygen", "--priv-out", otherPriv, "--pub-out", otherPub); code != 0 {
		t.Fatalf("other keygen failed (%d): %s", code, stderr)
	}

	src := `
fn midpoint(a: int, b: int) -> int {
  if a >= 0 && b >= 0 && a <= b {
    return a + (b - a) / 2
  }
  return 0
}
entry flow main() -> Result<Unit, Error> {
  let _ = midpoint(1, 3)
  return Ok(unit())
}
`
	irePath := filepath.Join(dir, "mid.ire")
	if err := os.WriteFile(irePath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}

	mockZ3 := installCLIMockZ3(t)
	t.Setenv("GO_WANT_CLI_MOCK_SOLVER", "1")

	// Signed lock generation via prove --proof-lock-sign-key.
	if code, out, stderr := captureCLI(t, "prove", "--solver", mockZ3, "--proof-lock-out", signedLock, "--proof-lock-sign-key", priv, irePath); code != 0 {
		t.Fatalf("prove signed lock failed (%d): out=%s err=%s", code, out, stderr)
	}
	// Unsigned lock generation.
	if code, out, stderr := captureCLI(t, "prove", "--solver", mockZ3, "--proof-lock-out", unsignedLock, irePath); code != 0 {
		t.Fatalf("prove unsigned lock failed (%d): out=%s err=%s", code, out, stderr)
	}

	// Valid signature -> emit-go exits 0 and omits rt.SafeAdd.
	code, out, stderr := captureCLI(t, "emit-go", "--proof-lock", signedLock, "--proof-lock-pub", pub, irePath)
	if code != 0 {
		t.Fatalf("emit-go with valid signed proof lock failed (%d): out=%s err=%s", code, out, stderr)
	}
	if strings.Contains(out, "rt.SafeAdd") {
		t.Fatalf("expected rt.SafeAdd omitted with signed proof lock:\n%s", out)
	}

	// Wrong public key -> exit 1.
	code, out, _ = captureCLI(t, "emit-go", "--proof-lock", signedLock, "--proof-lock-pub", otherPub, "--json", irePath)
	if code != 1 {
		t.Fatalf("expected wrong --proof-lock-pub to fail with 1, got %d (%s)", code, out)
	}

	// Unsigned lock with --proof-lock-pub -> exit 1.
	code, out, _ = captureCLI(t, "emit-go", "--proof-lock", unsignedLock, "--proof-lock-pub", pub, "--json", irePath)
	if code != 1 {
		t.Fatalf("expected unsigned lock with --proof-lock-pub to fail with 1, got %d (%s)", code, out)
	}
}
