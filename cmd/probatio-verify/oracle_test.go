package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestOracleVerifierHardening(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	t.Run("PV-01_usage_exit_code_3_and_fail_inside_funclit", func(t *testing.T) {
		var out, errBuf bytes.Buffer
		if code := run([]string{"--bogus"}, &out, &errBuf); code != exitUsage {
			t.Fatalf("expected exit %d for unknown flag, got %d", exitUsage, code)
		}
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		mainPath := filepath.Join(modDir, "main.go")
		raw, _ := os.ReadFile(mainPath)
		idx := strings.Index(string(raw), "func wf_writeAudit(")
		brace := strings.Index(string(raw[idx:]), "{")
		inject := "\n\tfunc() { _ = os.WriteFile(\"x\", nil, 0644) }()\n"
		_ = os.WriteFile(mainPath, []byte(string(raw[:idx+brace+1])+inject+string(raw[idx+brace+1:])), 0644)
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNDECLARED_EXTERN_CALL") {
			t.Fatalf("expected FAIL overriding FuncLit INCONCLUSIVE, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("PV-02_dot_import_rejected", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/theme_app")
		extra := filepath.Join(modDir, "extra.go")
		_ = os.WriteFile(extra, []byte("package main\nimport . \"os\"\nvar _ = WriteFile\n"), 0644)
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "FORBIDDEN_IMPORT") {
			t.Fatalf("expected FAIL/FORBIDDEN_IMPORT for dot import, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("PV-03_test_file_and_syso_and_gomod_replace_rejected", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			path string
			body string
			code string
		}{
			{"test_file", filepath.Join("internal", "sealed", "x_test.go"), "package sealed\n", "UNEXPECTED_FILE"},
			{"syso_file", filepath.Join("rt", "evil.syso"), "bin", "FORBIDDEN_FILE"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				modDir, manifestPath := emitExample(t, compiler, "examples/theme_app")
				_ = os.WriteFile(filepath.Join(modDir, tc.path), []byte(tc.body), 0644)
				code, rep := runVerifyJSON(t, modDir, manifestPath)
				if code != exitFail || !hasFinding(rep, "FAIL", tc.code) {
					t.Fatalf("expected FAIL/%s, got exit=%d findings=%+v", tc.code, code, rep.Findings)
				}
			})
		}
	})

	t.Run("PV-04_flow_name_spoofing_in_caps", func(t *testing.T) {
		modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
		capsPath := filepath.Join(modDir, "internal", "sealed", "caps", "caps.go")
		raw, _ := os.ReadFile(capsPath)
		patched := strings.Replace(string(raw), `c.tx.StageSetWithWitnesses("writeAudit",`, `c.tx.StageSetWithWitnesses("cmdRelease",`, 1)
		if patched == string(raw) {
			t.Fatal("failed to locate writeAudit StageSet call")
		}
		_ = os.WriteFile(capsPath, []byte(patched), 0644)
		code, rep := runVerifyJSON(t, modDir, manifestPath)
		if code != exitFail || !hasFinding(rep, "FAIL", "CAP_FLOW_ATTRIBUTION") {
			t.Fatalf("expected FAIL/CAP_FLOW_ATTRIBUTION, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	t.Run("PV-05_conditional_or_wrong_var_assert_bound_rejected", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			old  string
			repl string
		}{
			{"guarded_by_if_false", "wreq_VersionVerified.AssertBound(rt.CanonicalTagKey(wv_next_10))", "if false { wreq_VersionVerified.AssertBound(rt.CanonicalTagKey(wv_next_10)) }"},
			{"wrong_bound_variable", "wreq_VersionVerified.AssertBound(rt.CanonicalTagKey(wv_next_10))", "wreq_VersionVerified.AssertBound(rt.CanonicalTagKey(wv_previous_9))"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				modDir, manifestPath := emitExample(t, compiler, "examples/release_gate")
				mainPath := filepath.Join(modDir, "main.go")
				raw, _ := os.ReadFile(mainPath)
				patched := strings.Replace(string(raw), tc.old, tc.repl, 1)
				if patched == string(raw) {
					t.Fatalf("failed to patch %q in main.go", tc.old)
				}
				_ = os.WriteFile(mainPath, []byte(patched), 0644)
				code, rep := runVerifyJSON(t, modDir, manifestPath)
				if code != exitFail || !hasFinding(rep, "FAIL", "FLOW_UNCHECKED_WITNESS") {
					t.Fatalf("expected FAIL/FLOW_UNCHECKED_WITNESS, got exit=%d findings=%+v", code, rep.Findings)
				}
			})
		}
	})
}
