package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestVerifyRejectsTamperedMintWitnessOrderAndArity(t *testing.T) {
	t.Parallel()
	tmp := t.TempDir()
	compiler := buildCompiler(t)
	verifier := buildVerifier(t)

	src := `
tag Approved(a: string, b: string)

flow mint(a: string, b: string) -> Result<Unit, Error>
  produces Approved(a, b)
{
  return Ok(unit())
}

flow use(a: string, b: string) -> Result<Unit, Error>
  requires Approved(a, b)
{
  return Ok(unit())
}

entry flow main() -> Result<Unit, Error> {
  mint("x", "y")?
  use("x", "y")?
  return Ok(unit())
}
`
	irePath := filepath.Join(tmp, "app.ire")
	modDir := filepath.Join(tmp, "mod")
	manifestPath := filepath.Join(tmp, "manifest.json")
	if err := os.WriteFile(irePath, []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(compiler, "emit-go", irePath, "--out-dir", modDir).CombinedOutput(); err != nil {
		t.Fatalf("emit-go: %v\n%s", err, out)
	}
	manOut, err := exec.Command(compiler, "manifest", "--format", "json", irePath).CombinedOutput()
	if err != nil {
		t.Fatalf("manifest: %v\n%s", err, manOut)
	}
	if err := os.WriteFile(manifestPath, manOut, 0644); err != nil {
		t.Fatal(err)
	}

	// Unmodified output must pass.
	if out, err := exec.Command(verifier, modDir, manifestPath).CombinedOutput(); err != nil {
		t.Fatalf("expected clean module to pass: %v\n%s", err, out)
	}

	mainGoPath := filepath.Join(modDir, "main.go")
	origMain, err := os.ReadFile(mainGoPath)
	if err != nil {
		t.Fatal(err)
	}
	lineIdx := strings.Index(string(origMain), "Mint_Approved(rt.CanonicalTagKey(")
	if lineIdx < 0 {
		t.Fatalf("could not locate Mint_Approved call in generated main.go:\n%s", origMain)
	}
	endIdx := strings.Index(string(origMain[lineIdx:]), "))")
	if endIdx < 0 {
		t.Fatalf("malformed Mint_Approved call in generated main.go")
	}
	origCall := string(origMain[lineIdx : lineIdx+endIdx+2])
	inner := strings.TrimSuffix(strings.TrimPrefix(origCall, "Mint_Approved(rt.CanonicalTagKey("), "))")
	parts := strings.Split(inner, ", ")
	if len(parts) != 2 {
		t.Fatalf("expected 2 args in %q", origCall)
	}

	for _, tc := range []struct {
		name    string
		replace string
	}{
		{"swapped_order", "Mint_Approved(rt.CanonicalTagKey(" + parts[1] + ", " + parts[0] + "))"},
		{"dropped_second_arg", "Mint_Approved(rt.CanonicalTagKey(" + parts[0] + "))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tampered := strings.Replace(string(origMain), origCall, tc.replace, 1)
			if err := os.WriteFile(mainGoPath, []byte(tampered), 0644); err != nil {
				t.Fatal(err)
			}
			t.Cleanup(func() { _ = os.WriteFile(mainGoPath, origMain, 0644) })
			out, err := exec.Command(verifier, modDir, manifestPath).CombinedOutput()
			if err == nil {
				t.Fatalf("expected %s to fail verification, got PASS:\n%s", tc.name, out)
			}
			if !strings.Contains(string(out), "FLOW_BAD_MINT_WITNESS") {
				t.Fatalf("expected FLOW_BAD_MINT_WITNESS for %s, got:\n%s", tc.name, out)
			}
		})
	}
}
