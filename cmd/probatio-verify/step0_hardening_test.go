package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestStep0VerifierHardening(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	t.Run("tampered_runtime_byte_change_rejected", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		rtFile := filepath.Join(modDir, "rt", "types.go")
		raw, err := os.ReadFile(rtFile)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(rtFile, append(raw, []byte("\n// tampered\n")...), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "TAMPERED_RUNTIME") {
			t.Fatalf("expected FAIL/TAMPERED_RUNTIME, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("extra_runtime_file_rejected", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		extra := filepath.Join(modDir, "rt", "evil.go")
		if err := os.WriteFile(extra, []byte("package rt\nfunc Evil() {}\n"), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "TAMPERED_RUNTIME") {
			t.Fatalf("expected FAIL/TAMPERED_RUNTIME for extra file, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("empty_mint_token_struct_rejected", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		mintFile := filepath.Join(modDir, "internal", "sealed", "internal", "mint", "mint.go")
		src := `package mint
type Token struct{}
func New() Token { return Token{} }
func (t Token) Valid() bool { return true }
`
		if err := os.WriteFile(mintFile, []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "INVALID_MINT_TOKEN") {
			t.Fatalf("expected FAIL/INVALID_MINT_TOKEN, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("discarded_tok_valid_call_in_sealed_rejected", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		sealedFile := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		raw, err := os.ReadFile(sealedFile)
		if err != nil {
			t.Fatal(err)
		}
		old := "if !tok.Valid() {\n\t\tpanic(\"Probatio Ire security error: invalid mint token for GateChecked\")\n\t}"
		patched := strings.Replace(string(raw), old, `_ = tok.Valid()`, 1)
		if patched == string(raw) {
			t.Fatalf("failed to find mint guard in sealed.go")
		}
		if err := os.WriteFile(sealedFile, []byte(patched), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNAUTHENTICATED_TAG_MINT") {
			t.Fatalf("expected FAIL/UNAUTHENTICATED_TAG_MINT, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("exported_method_returning_tag_in_sealed_rejected", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		sealedFile := filepath.Join(modDir, "internal", "sealed", "sealed.go")
		raw, err := os.ReadFile(sealedFile)
		if err != nil {
			t.Fatal(err)
		}
		extra := "\nfunc (t Tag_GateChecked) Forge() Tag_GateChecked { return Tag_GateChecked{ok: true} }\n"
		if err := os.WriteFile(sealedFile, append(raw, []byte(extra)...), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNAUTHENTICATED_TAG_MINT") {
			t.Fatalf("expected FAIL/UNAUTHENTICATED_TAG_MINT, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("witness_reassignment_in_prologue_rejected", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		mainFile := filepath.Join(modDir, "main.go")
		raw, err := os.ReadFile(mainFile)
		if err != nil {
			t.Fatal(err)
		}
		needle := "wreq_GateChecked.AssertValid()"
		patched := strings.Replace(string(raw), needle, "wreq_GateChecked = sealed.ZeroTag_GateChecked()\n\t"+needle, 1)
		if patched == string(raw) {
			t.Fatalf("failed to locate %s in main.go", needle)
		}
		if err := os.WriteFile(mainFile, []byte(patched), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FLOW_UNCHECKED_WITNESS") {
			t.Fatalf("expected FAIL/FLOW_UNCHECKED_WITNESS, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("cap_allows_hierarchical_dot_prefix", func(t *testing.T) {
		if !capAllows([]string{"Service.release"}, "Service", "release.version") {
			t.Fatalf("expected Service.release to allow Service.release.version")
		}
		if capAllows([]string{"Service.release"}, "Service", "release_notes") {
			t.Fatalf("expected Service.release NOT to allow Service.release_notes")
		}
		if capAllows([]string{"Service.release.version"}, "Service", "release") {
			t.Fatalf("expected child grant NOT to allow parent")
		}
	})
}
