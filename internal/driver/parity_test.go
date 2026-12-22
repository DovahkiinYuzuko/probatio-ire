package driver_test

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"probatio-ire/internal/driver"
)

// TestDecodeParityAcrossValidateCodegenAndApply ensures driver.ValidateData,
// compiled binary schema decoding, and standalone cmd/probatio-apply agree on
// accept/reject decisions across boundary JSON values.
func TestDecodeParityAcrossValidateCodegenAndApply(t *testing.T) {
	t.Parallel()
	root := repoRoot(t)
	work := t.TempDir()

	applyBin := filepath.Join(work, exeName("probatio-apply"))
	cmdBuildApply := exec.Command("go", "build", "-o", applyBin, "./cmd/probatio-apply")
	cmdBuildApply.Dir = root
	if out, err := cmdBuildApply.CombinedOutput(); err != nil {
		t.Fatalf("build probatio-apply failed: %v\n%s", err, out)
	}

	contractSrc := `
type Code = string where nonempty, len(2..4), prefix("A"), contains("B"), suffix("Z"), pattern("^A.*Z$")
type Mode = "on" | "off"
type Small = int where -9223372036854775808..9223372036854775807
type Ratio = float64 where -1.5..2.5

schema Data @ "data.json" {
  code: Code
  mode: Mode
  num: Small
  ratio: Ratio
  flag: bool
  opt: string?
}

entry flow main() -> Result<Unit, Error>
  read Data.code, Data.mode, Data.num, Data.ratio, Data.flag, Data.opt
  write Data.code, Data.mode, Data.num, Data.ratio, Data.flag, Data.opt
{
  let modeArg = match envArg(0) {
    Some(m) => m,
    None => "read",
  }
  if modeArg == "plan" {
    let k = match envArg(1) { Some(s) => s, None => "flag" }
    emit Data.setDynamic(k, jsonBool(true))
    return Ok(unit())
  }
  let _ = Data.code.get()?
  let _ = Data.mode.get()?
  let _ = Data.num.get()?
  let _ = Data.ratio.get()?
  let _ = Data.flag.get()?
  let _ = Data.opt.get()?
  return Ok(unit())
}
`
	irePath := filepath.Join(work, "parity.ire")
	appBin := filepath.Join(work, exeName("parity_app"))
	if err := os.WriteFile(irePath, []byte(contractSrc), 0644); err != nil {
		t.Fatal(err)
	}
	if ds := driver.Build(irePath, appBin); len(ds) > 0 {
		t.Fatalf("build parity app failed: %v", ds)
	}

	// Generate template plan JSON from a valid baseline to extract emitted SchemaRule.
	baseJSON := `{"code":"ABZ","mode":"on","num":0,"ratio":0.5,"flag":false,"opt":null}` + "\n"
	dataPath := filepath.Join(work, "data.json")
	_ = os.WriteFile(dataPath, []byte(baseJSON), 0644)
	tmplPlanPath := filepath.Join(work, "tmpl_plan.json")
	cmdPlan := exec.Command(appBin, "--plan-out", tmplPlanPath, "--", "plan", "flag")
	cmdPlan.Dir = work
	if out, err := cmdPlan.CombinedOutput(); err != nil {
		t.Fatalf("emit template plan failed: %v\n%s", err, out)
	}
	tmplRaw, _ := os.ReadFile(tmplPlanPath)
	var tmpl map[string]json.RawMessage
	if err := json.Unmarshal(tmplRaw, &tmpl); err != nil {
		t.Fatalf("decode template plan: %v", err)
	}

	cases := []struct {
		name    string
		payload string
		wantOK  bool
	}{
		{"valid_baseline", `{"code":"ABZ","mode":"on","num":0,"ratio":0.5,"flag":true,"opt":null}`, true},
		{"valid_rune_len_4", `{"code":"AB日Z","mode":"off","num":-0,"ratio":-1.5,"flag":false}`, true},
		{"valid_i64_max", `{"code":"ABZ","mode":"on","num":9223372036854775807,"ratio":2.5,"flag":true,"opt":"hi"}`, true},
		{"valid_i64_min", `{"code":"ABZ","mode":"on","num":-9223372036854775808,"ratio":0.0,"flag":true}`, true},
		{"bad_rune_len_5", `{"code":"AB日本Z","mode":"on","num":1,"ratio":0.0,"flag":true}`, false},
		{"bad_empty_code", `{"code":"","mode":"on","num":1,"ratio":0.0,"flag":true}`, false},
		{"bad_union_mode", `{"code":"ABZ","mode":"auto","num":1,"ratio":0.0,"flag":true}`, false},
		{"bad_i64_overflow", `{"code":"ABZ","mode":"on","num":9223372036854775808,"ratio":0.0,"flag":true}`, false},
		{"bad_float_for_int", `{"code":"ABZ","mode":"on","num":1.0,"ratio":0.0,"flag":true}`, false},
		{"bad_exp_for_int", `{"code":"ABZ","mode":"on","num":1e2,"ratio":0.0,"flag":true}`, false},
		{"bad_float_overflow", `{"code":"ABZ","mode":"on","num":1,"ratio":1e309,"flag":true}`, false},
		{"bad_ratio_range", `{"code":"ABZ","mode":"on","num":1,"ratio":2.6,"flag":true}`, false},
		{"bad_bool_string", `{"code":"ABZ","mode":"on","num":1,"ratio":0.0,"flag":"true"}`, false},
		{"bad_required_null", `{"code":null,"mode":"on","num":1,"ratio":0.0,"flag":true}`, false},
		{"bad_missing_required", `{"mode":"on","num":1,"ratio":0.0,"flag":true}`, false},
		{"bad_optional_wrong_type", `{"code":"ABZ","mode":"on","num":1,"ratio":0.0,"flag":true,"opt":123}`, false},
		{"bad_duplicate_key", `{"code":"ABZ","code":"ABZ","mode":"on","num":1,"ratio":0.0,"flag":true}`, false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			caseDir := t.TempDir()
			dp := filepath.Join(caseDir, "data.json")
			if err := os.WriteFile(dp, []byte(tc.payload), 0644); err != nil {
				t.Fatal(err)
			}

			// 1. driver.ValidateData
			valOK := len(driver.ValidateData(irePath, dp)) == 0

			// 2. Compiled binary codegen decoder
			cmdRead := exec.Command(appBin, "--", "read")
			cmdRead.Dir = caseDir
			_, readErr := cmdRead.CombinedOutput()
			cgOK := readErr == nil

			// 3. Standalone probatio-apply --check-only (re-setting flag to its existing boolean/same key)
			sum := sha256.Sum256([]byte(tc.payload))
			casePlan := map[string]any{
				"dry_run": true,
				"count":   1,
				"files": []map[string]string{{
					"schema": "Data",
					"file":   "data.json",
					"sha256": hex.EncodeToString(sum[:]),
				}},
				"schemas": tmpl["schemas"],
				"plan": []map[string]any{{
					"flow":   "main",
					"schema": "Data",
					"file":   "data.json",
					"op":     "set",
					"key":    "opt",
					"allow":  []string{"opt"},
					"new":    "null",
				}},
			}
			// For bad_optional_wrong_type, avoid overwriting the invalid field so apply inspects it!
			if tc.name == "bad_optional_wrong_type" {
				casePlan["plan"] = []map[string]any{{
					"flow":   "main",
					"schema": "Data",
					"file":   "data.json",
					"op":     "set",
					"key":    "flag",
					"allow":  []string{"flag"},
					"new":    "true",
				}}
			}
			pb, _ := json.Marshal(casePlan)
			pp := filepath.Join(caseDir, "plan.json")
			_ = os.WriteFile(pp, pb, 0644)
			cmdApply := exec.Command(applyBin, "--dir", caseDir, "--allow-no-policy", "--check-only", pp)
			applyOut, applyErr := cmdApply.CombinedOutput()
			applyOK := applyErr == nil

			if valOK != tc.wantOK || cgOK != tc.wantOK || applyOK != tc.wantOK {
				t.Fatalf("parity mismatch for %s (%s): want=%v validate=%v codegen=%v apply=%v (applyOut=%s)",
					tc.name, tc.payload, tc.wantOK, valOK, cgOK, applyOK, string(applyOut))
			}
		})
	}
}
