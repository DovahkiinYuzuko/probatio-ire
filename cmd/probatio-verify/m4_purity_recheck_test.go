package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func writeJSONMap(t *testing.T, path string, v any) {
	t.Helper()
	b, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, b, 0o644); err != nil {
		t.Fatal(err)
	}
}

func TestM4IndependentPurityRecheckRejectsForgedLockfiles(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)

	// Case 1: Forged math/rand.Int63 marked PURE_TOTAL with authentic GOROOT file digests.
	randSrcDir := t.TempDir()
	randIre := `
extern pure fn math/rand.Int63() -> int as randInt

fn pick() -> int {
	return randInt()
}

entry flow main() -> Result<Unit, Error> {
	print(toString(pick()))
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(randSrcDir, "app.ire"), []byte(randIre), 0o644); err != nil {
		t.Fatal(err)
	}
	randMod, randManifest := emitExample(t, compiler, randSrcDir)

	randLock := filepath.Join(t.TempDir(), "rand.lock.json")
	if out, err := exec.Command(compiler, "scan-purity", "--pkg", "math/rand", "--out", randLock).CombinedOutput(); err != nil {
		t.Fatalf("scan-purity math/rand failed: %v\n%s", err, out)
	}
	rawRand, err := os.ReadFile(randLock)
	if err != nil {
		t.Fatal(err)
	}
	var doc map[string]any
	if err := json.Unmarshal(rawRand, &doc); err != nil {
		t.Fatal(err)
	}
	pkgs := doc["packages"].(map[string]any)
	randPkg := pkgs["math/rand"].(map[string]any)
	syms := randPkg["symbols"].(map[string]any)
	int63 := syms["Int63"].(map[string]any)
	randPkg["init_pure"] = true
	int63["status"] = "PURE_TOTAL"
	int63["reason"] = ""
	forgedRandLock := filepath.Join(t.TempDir(), "forged_rand.lock.json")
	writeJSONMap(t, forgedRandLock, doc)

	repForged := verifyModuleWithOptions(randMod, randManifest, forgedRandLock)
	if repForged.Verdict != "FAIL" || !hasFinding(repForged, "FAIL", "PURITY_LOCK_MISMATCH") {
		t.Fatalf("expected FAIL/PURITY_LOCK_MISMATCH for forged math/rand.Int63, got verdict=%s findings=%+v", repForged.Verdict, repForged.Findings)
	}

	// Case 2: Self-forged waived=true without --waivers file -> FAIL/PURITY_LOCK_MISMATCH.
	int63["waived"] = true
	forgedWaiverLock := filepath.Join(t.TempDir(), "forged_waiver.lock.json")
	writeJSONMap(t, forgedWaiverLock, doc)
	repWaiver := verifyModuleWithOptions(randMod, randManifest, forgedWaiverLock)
	if repWaiver.Verdict != "FAIL" || !hasFinding(repWaiver, "FAIL", "PURITY_LOCK_MISMATCH") {
		t.Fatalf("expected FAIL/PURITY_LOCK_MISMATCH for self-forged waived=true, got verdict=%s findings=%+v", repWaiver.Verdict, repWaiver.Findings)
	}

	// Case 3: strconv.CanBackquote with tampered or stripped dep_files / read_only_params -> FAIL/PURITY_LOCK_MISMATCH.
	scSrcDir := t.TempDir()
	scIre := `
extern pure fn strconv.CanBackquote(s: string) -> bool as canBQ

fn checkText(s: string) -> bool {
	return canBQ(s)
}

entry flow main() -> Result<Unit, Error> {
	print(toString(checkText("ok")))
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(scSrcDir, "app.ire"), []byte(scIre), 0o644); err != nil {
		t.Fatal(err)
	}
	scMod, scManifest := emitExample(t, compiler, scSrcDir)
	scLock := filepath.Join(t.TempDir(), "strconv.lock.json")
	if out, err := exec.Command(compiler, "scan-purity", "--pkg", "strconv", "--out", scLock).CombinedOutput(); err != nil {
		t.Fatalf("scan-purity strconv failed: %v\n%s", err, out)
	}
	rawSC, err := os.ReadFile(scLock)
	if err != nil {
		t.Fatal(err)
	}

	// 3a. Authentic unicode/utf8.FullRuneInString lockfile passes; authentic strconv lockfile fails closed with PURITY_LOCK_REJECTED on transitive impure init().
	utfSrcDir := t.TempDir()
	utfIre := `
extern pure fn unicode/utf8.FullRuneInString(s: string) -> bool as fullRune

fn checkText(s: string) -> bool {
	return fullRune(s)
}

entry flow main() -> Result<Unit, Error> {
	print(toString(checkText("ok")))
	return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(utfSrcDir, "app.ire"), []byte(utfIre), 0o644); err != nil {
		t.Fatal(err)
	}
	utfMod, utfManifest := emitExample(t, compiler, utfSrcDir)
	utfLock := filepath.Join(t.TempDir(), "utf8.lock.json")
	if out, err := exec.Command(compiler, "scan-purity", "--pkg", "unicode/utf8", "--out", utfLock).CombinedOutput(); err != nil {
		t.Fatalf("scan-purity unicode/utf8 failed: %v\n%s", err, out)
	}
	if rep := verifyModuleWithOptions(utfMod, utfManifest, utfLock); rep.Verdict != "PASS" {
		t.Fatalf("expected PASS for authentic unicode/utf8 lockfile, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
	}
	if rep := verifyModuleWithOptions(scMod, scManifest, scLock); rep.Verdict != "FAIL" || !hasFinding(rep, "FAIL", "PURITY_LOCK_REJECTED") {
		t.Fatalf("expected FAIL/PURITY_LOCK_REJECTED for strconv under strict transitive init, got verdict=%s findings=%+v", rep.Verdict, rep.Findings)
	}

	// 3b. Tamper dep_files digest if present, and verify stripping dep_files fails closed when strconv.CanBackquote calls unicode/utf8.
	var scDoc map[string]any
	if err := json.Unmarshal(rawSC, &scDoc); err != nil {
		t.Fatal(err)
	}
	depMap, hasDeps := scDoc["dep_files"].(map[string]any)
	if !hasDeps || len(depMap) == 0 {
		t.Fatalf("expected non-empty dep_files in strconv purity lock")
	}
	// Strip dep_files
	delete(scDoc, "dep_files")
	strippedLock := filepath.Join(t.TempDir(), "stripped_dep.lock.json")
	writeJSONMap(t, strippedLock, scDoc)
	repStrip := verifyModuleWithOptions(scMod, scManifest, strippedLock)
	if repStrip.Verdict != "FAIL" || !hasFinding(repStrip, "FAIL", "PURITY_LOCK_MISMATCH") {
		t.Fatalf("expected FAIL/PURITY_LOCK_MISMATCH when dep_files stripped, got verdict=%s findings=%+v", repStrip.Verdict, repStrip.Findings)
	}

	// 3c. Tamper a single hex digit in dep_files.
	var scDoc2 map[string]any
	_ = json.Unmarshal(rawSC, &scDoc2)
	dm2 := scDoc2["dep_files"].(map[string]any)
	for _, v := range dm2 {
		fm := v.(map[string]any)
		for fn, h := range fm {
			hs := h.(string)
			if strings.HasPrefix(hs, "0") {
				fm[fn] = "1" + hs[1:]
			} else {
				fm[fn] = "0" + hs[1:]
			}
			break
		}
		break
	}
	badDepLock := filepath.Join(t.TempDir(), "bad_dep.lock.json")
	writeJSONMap(t, badDepLock, scDoc2)
	repBadDep := verifyModuleWithOptions(scMod, scManifest, badDepLock)
	if repBadDep.Verdict != "FAIL" || !hasFinding(repBadDep, "FAIL", "PURITY_LOCK_MISMATCH") {
		t.Fatalf("expected FAIL/PURITY_LOCK_MISMATCH on tampered dep_files hash, got verdict=%s findings=%+v", repBadDep.Verdict, repBadDep.Findings)
	}

	// 3d. Forged missing read_only_params fails closed (on init-pure unicode/utf8 so check reaches read_only_params validation).
	rawUTF, err := os.ReadFile(utfLock)
	if err != nil {
		t.Fatal(err)
	}
	var utfDoc3 map[string]any
	_ = json.Unmarshal(rawUTF, &utfDoc3)
	utfSym := utfDoc3["packages"].(map[string]any)["unicode/utf8"].(map[string]any)["symbols"].(map[string]any)["FullRuneInString"].(map[string]any)
	delete(utfSym, "read_only_params")
	badROLock := filepath.Join(t.TempDir(), "bad_ro.lock.json")
	writeJSONMap(t, badROLock, utfDoc3)
	repBadRO := verifyModuleWithOptions(utfMod, utfManifest, badROLock)
	if repBadRO.Verdict != "FAIL" || !hasFinding(repBadRO, "FAIL", "PURITY_LOCK_MISMATCH") {
		t.Fatalf("expected FAIL/PURITY_LOCK_MISMATCH on missing read_only_params, got verdict=%s findings=%+v", repBadRO.Verdict, repBadRO.Findings)
	}
}
