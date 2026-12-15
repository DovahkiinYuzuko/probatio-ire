package main

import (
	"crypto/sha256"
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIssue7CmdManifestPolicyFlags(t *testing.T) {
	dir := t.TempDir()
	irePath := filepath.Join(dir, "app.ire")
	src := `
schema Flags @ "flags.json" {
  freeze: bool
  rollout: int
}

tag GateChecked proves (Flags.freeze == false)
tag ExtraTag

invariant Safe (
  new(Flags.rollout) >= 0
)

flow checkGate() -> Result<Unit, Error>
  read Flags.freeze
  produces GateChecked
{
  let _ = Flags.freeze.get()?
  return Ok(unit())
}

flow main() -> Result<Unit, Error>
  read Flags.freeze
{
  checkGate()?
  return Ok(unit())
}
`
	if err := os.WriteFile(irePath, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	binPath := filepath.Join(dir, "fake.bin")
	binBytes := []byte("probatio-ire-test-binary-payload")
	if err := os.WriteFile(binPath, binBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(binBytes)
	binSHA := hex.EncodeToString(sum[:])

	// Valid combinations: --binary, --binary=, --binary-sha256, --binary-sha256=, --require-tag, --require-tag=
	if code := cmdManifest([]string{"--format", "policy", "--binary", binPath, "--require-tag", "GateChecked,ExtraTag", irePath}); code != 0 {
		t.Fatalf("cmdManifest --binary --require-tag exited %d, want 0", code)
	}
	if code := cmdManifest([]string{"--format=policy", "--binary=" + binPath, "--binary-sha256=" + binSHA, "--require-tag=GateChecked,GateChecked", irePath}); code != 0 {
		t.Fatalf("cmdManifest --binary= --binary-sha256= --require-tag= exited %d, want 0", code)
	}
	if code := cmdManifest([]string{"--format", "policy", "--binary-sha256", binSHA, irePath}); code != 0 {
		t.Fatalf("cmdManifest --binary-sha256 exited %d, want 0", code)
	}

	// Error paths: missing args, non-policy format, malformed sha, mismatch, missing file, directory, undeclared tag.
	errorCases := []struct {
		name string
		args []string
		want int
	}{
		{"missing_binary_arg", []string{"--format", "policy", "--binary"}, 2},
		{"missing_binary_sha_arg", []string{"--format", "policy", "--binary-sha256"}, 2},
		{"missing_require_tag_arg", []string{"--format", "policy", "--require-tag"}, 2},
		{"policy_flag_with_text_format", []string{"--format", "text", "--binary", binPath, irePath}, 2},
		{"bad_binary_sha_len", []string{"--format", "policy", "--binary-sha256", "abcd", irePath}, 2},
		{"bad_binary_sha_upper", []string{"--format", "policy", "--binary-sha256", strings.ToUpper(binSHA), irePath}, 2},
		{"missing_binary_file", []string{"--format", "policy", "--binary", filepath.Join(dir, "nope.bin"), irePath}, 1},
		{"binary_is_dir", []string{"--format", "policy", "--binary", dir, irePath}, 1},
		{"binary_sha_mismatch", []string{"--format", "policy", "--binary", binPath, "--binary-sha256", strings.Repeat("0", 64), irePath}, 1},
		{"undeclared_require_tag", []string{"--format", "policy", "--require-tag", "NoSuchTag", irePath}, 1},
	}
	for _, tc := range errorCases {
		t.Run(tc.name, func(t *testing.T) {
			if got := cmdManifest(tc.args); got != tc.want {
				t.Fatalf("cmdManifest(%v) = %d, want %d", tc.args, got, tc.want)
			}
		})
	}
}
