package testutil

import (
	"os"
	"os/exec"
	"runtime"
	"strings"
	"testing"
)

// EnvRequireZ3 controls whether missing Z3 fails tests instead of skipping them.
const EnvRequireZ3 = "PROBATIO_REQUIRE_Z3"

// unixFallbackZ3Path mirrors the historical /usr/local/bin/z3 fallback on Unix.
var unixFallbackZ3Path = "/usr/local/bin/z3"

// IsZ3Required reports whether PROBATIO_REQUIRE_Z3 is enabled.
func IsZ3Required() bool {
	switch strings.ToLower(strings.TrimSpace(os.Getenv(EnvRequireZ3))) {
	case "1", "true", "yes":
		return true
	default:
		return false
	}
}

// FindZ3 locates the z3 CLI binary on PATH (or /usr/local/bin/z3 on Unix).
func FindZ3() (string, error) {
	p, err := exec.LookPath("z3")
	if err == nil {
		return p, nil
	}
	if runtime.GOOS != "windows" && unixFallbackZ3Path != "" {
		if st, stErr := os.Stat(unixFallbackZ3Path); stErr == nil && !st.IsDir() {
			return unixFallbackZ3Path, nil
		}
	}
	return "", err
}

// RequireZ3 returns the path to the z3 CLI binary.
// When z3 is missing, it calls t.Fatalf if PROBATIO_REQUIRE_Z3 is enabled,
// and t.Skip otherwise.
func RequireZ3(t testing.TB) string {
	t.Helper()
	p, err := FindZ3()
	if err == nil {
		return p
	}
	if IsZ3Required() {
		t.Fatalf("%s is set but z3 binary was not found: %v", EnvRequireZ3, err)
		return ""
	}
	t.Skip("z3 not installed")
	return ""
}

// OptionalZ3 returns the path to the z3 CLI binary if available.
// When z3 is missing, it calls t.Fatalf if PROBATIO_REQUIRE_Z3 is enabled,
// and returns "" otherwise so non-Z3 portions of a test still execute.
func OptionalZ3(t testing.TB) string {
	t.Helper()
	p, err := FindZ3()
	if err == nil {
		return p
	}
	if IsZ3Required() {
		t.Fatalf("%s is set but z3 binary was not found: %v", EnvRequireZ3, err)
		return ""
	}
	return ""
}
