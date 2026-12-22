package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func copyDir(t *testing.T, src, dst string) {
	t.Helper()
	err := filepath.Walk(src, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if info.IsDir() {
			return os.MkdirAll(target, 0755)
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		return os.WriteFile(target, data, 0644)
	})
	if err != nil {
		t.Fatal(err)
	}
}

func patchFile(t *testing.T, path, old, repl string) {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	s := string(raw)
	if !strings.Contains(s, old) {
		t.Fatalf("needle %q not found in %s:\n%s", old, path, s)
	}
	if err := os.WriteFile(path, []byte(strings.Replace(s, old, repl, 1)), 0644); err != nil {
		t.Fatal(err)
	}
}

func TestOracleVerifyWitnessAndAffineHardening(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	src := `
tag Gate
tag Bound(id: string)

flow grant()
  produces Gate
{
  print("g")
}

flow grantBound(id: string)
  produces Bound(id)
{
  print(id)
}

flow spend()
  consumes Gate
{
  print("s")
}

flow spendBound(id: string)
  consumes Bound(id)
{
  print(id)
}

flow useBound(id: string)
  requires Bound(id)
{
  print(id)
}

flow relay(id: string)
  consumes Gate
  consumes Bound(id)
{
  useBound(id)
  spend()
  spendBound(id)
}

entry flow main() -> Result<Unit, Error> {
  let id = "item-1"
  grant()
  grantBound(id)
  relay(id)
  return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	baseDir, baseManifest := emitExample(t, compiler, srcDir)
	if code, rep := runVerifyJSON(t, baseDir, baseManifest); code != exitPass {
		t.Fatalf("baseline expected PASS, got exit=%d findings=%+v", code, rep.Findings)
	}

	clone := func(t *testing.T) (string, string) {
		t.Helper()
		d := t.TempDir()
		copyDir(t, baseDir, d)
		return d, baseManifest
	}

	// B4: taking address of witness must NOT panic and must FAIL
	t.Run("B4_AddrOfWitnessNoPanic", func(t *testing.T) {
		d, m := clone(t)
		patchFile(t, filepath.Join(d, "main.go"),
			"wreq_Bound.AssertBound(rt.CanonicalTagKey(",
			"p := &wreq_Bound; _ = p\n\twreq_Bound.AssertBound(rt.CanonicalTagKey(")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail {
			t.Fatalf("expected FAIL, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B5: parenthesized address-of before assert
	t.Run("B5_ParenAddrBeforeAssert", func(t *testing.T) {
		d, m := clone(t)
		patchFile(t, filepath.Join(d, "main.go"),
			"wreq_Gate.AssertValid()",
			"p := &(wreq_Gate); _ = p\n\twreq_Gate.AssertValid()")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail {
			t.Fatalf("expected FAIL, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B5: pre-assert read copy
	t.Run("B5_PreAssertRead", func(t *testing.T) {
		d, m := clone(t)
		patchFile(t, filepath.Join(d, "main.go"),
			"wreq_Gate.AssertValid()",
			"_early := wreq_Gate; _ = _early\n\twreq_Gate.AssertValid()")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail {
			t.Fatalf("expected FAIL, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B5: post-assert if-init shadow of witness
	t.Run("B5_PostAssertIfInitShadow", func(t *testing.T) {
		d, m := clone(t)
		patchFile(t, filepath.Join(d, "main.go"),
			"wreq_Gate.AssertValid()",
			"wreq_Gate.AssertValid()\n\tif wreq_Gate := 1; wreq_Gate > 0 {}")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail {
			t.Fatalf("expected FAIL, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B5: post-assert address-of witness
	t.Run("B5_PostAssertAddr", func(t *testing.T) {
		d, m := clone(t)
		patchFile(t, filepath.Join(d, "main.go"),
			"wreq_Gate.AssertValid()",
			"wreq_Gate.AssertValid()\n\t_ptr := &wreq_Gate\n\t_ = _ptr")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail {
			t.Fatalf("expected FAIL, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	patchInFunc := func(t *testing.T, path, fnSig, old, repl string) {
		t.Helper()
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		s := string(raw)
		fi := strings.Index(s, fnSig)
		if fi < 0 {
			t.Fatalf("func %q not found in %s", fnSig, path)
		}
		ri := strings.Index(s[fi:], old)
		if ri < 0 {
			t.Fatalf("needle %q not found inside %q in %s", old, fnSig, path)
		}
		out := s[:fi+ri] + repl + s[fi+ri+len(old):]
		if err := os.WriteFile(path, []byte(out), 0644); err != nil {
			t.Fatal(err)
		}
	}

	// B6: save bare witness via var copy + restore inside wf_relay
	t.Run("B6_VarCopyBareWitness", func(t *testing.T) {
		d, m := clone(t)
		patchInFunc(t, filepath.Join(d, "main.go"), "func wf_relay(",
			"_wtag_Gate := wreq_Gate",
			"_wtag_Gate := wreq_Gate\n\tvar _saved sealed.Tag_Gate = _wtag_Gate\n\t_ = _saved")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNCONSUMED_AFFINE_WITNESS") {
			t.Fatalf("expected FAIL/UNCONSUMED_AFFINE_WITNESS, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B6: save bare witness via type alias inside wf_relay (Go 1.23+ *types.Alias)
	t.Run("B6_AliasCopyBareWitness", func(t *testing.T) {
		d, m := clone(t)
		patchInFunc(t, filepath.Join(d, "main.go"), "func wf_relay(",
			"_wtag_Gate := wreq_Gate",
			"_wtag_Gate := wreq_Gate\n\ttype aliasGate = sealed.Tag_Gate\n\tvar _saved aliasGate = _wtag_Gate\n\t_ = _saved")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNCONSUMED_AFFINE_WITNESS") {
			t.Fatalf("expected FAIL/UNCONSUMED_AFFINE_WITNESS, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B6: bound map read + restore inside wf_relay
	t.Run("B6_BoundMapSaveCopy", func(t *testing.T) {
		d, m := clone(t)
		patchInFunc(t, filepath.Join(d, "main.go"), "func wf_relay(",
			"_ = _wtags_Bound",
			"_ = _wtags_Bound\n\t_bak := _wtags_Bound[\"item-1\"]\n\t_wtags_Bound[\"item-1\"] = _bak")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNCONSUMED_AFFINE_WITNESS") {
			t.Fatalf("expected FAIL/UNCONSUMED_AFFINE_WITNESS, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B6: even inside leaf consumer wf_spend, copying consumed witness via var fails
	t.Run("B6_LeafConsumerVarCopy", func(t *testing.T) {
		d, m := clone(t)
		patchInFunc(t, filepath.Join(d, "main.go"), "func wf_spend(",
			"_wtag_Gate := wreq_Gate",
			"_wtag_Gate := wreq_Gate\n\tvar _saved sealed.Tag_Gate = _wtag_Gate\n\t_ = _saved")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNCONSUMED_AFFINE_WITNESS") {
			t.Fatalf("expected FAIL/UNCONSUMED_AFFINE_WITNESS, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B7: mint.Token.Valid() returning constant true
	t.Run("B7_MintValidReturnTrue", func(t *testing.T) {
		d, m := clone(t)
		patchFile(t, filepath.Join(d, "internal", "sealed", "internal", "mint", "mint.go"),
			"return t.ok",
			"return true")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "INVALID_MINT_TOKEN") {
			t.Fatalf("expected FAIL/INVALID_MINT_TOKEN, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B7: extra file in mint package
	t.Run("B7_MintExtraFile", func(t *testing.T) {
		d, m := clone(t)
		if err := os.WriteFile(filepath.Join(d, "internal", "sealed", "internal", "mint", "evil.go"), []byte("package mint\nfunc Forge() Token { return Token{ok: true} }\n"), 0644); err != nil {
			t.Fatal(err)
		}
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "UNEXPECTED_MINT_FILE") {
			t.Fatalf("expected FAIL/UNEXPECTED_MINT_FILE, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B7: empty AssertValid stub in sealed.go
	t.Run("B7_NoOpAssertValid", func(t *testing.T) {
		d, m := clone(t)
		patchFile(t, filepath.Join(d, "internal", "sealed", "sealed.go"),
			"if !t.ok {\n\t\tpanic(\"Probatio Ire security error: unverified proof witness for Gate\")\n\t}",
			"// stripped check")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "INVALID_SEALED_TAG") {
			t.Fatalf("expected FAIL/INVALID_SEALED_TAG, got exit=%d findings=%+v", code, rep.Findings)
		}
	})

	// B7: composite slice, struct, any, out-param, callback tag leaks in sealed.go
	leaks := map[string]string{
		"Slice":             "\nfunc LeakSlice() []Tag_Gate { return []Tag_Gate{{ok: true}} }\n",
		"Struct":            "\ntype LeakBox struct { T Tag_Gate }\nfunc LeakStruct() LeakBox { return LeakBox{T: Tag_Gate{ok: true}} }\n",
		"Any":               "\nfunc LeakAny() any { return Tag_Gate{ok: true} }\n",
		"AnyAlias":          "\ntype AnyAlias = any\nfunc LeakAnyAlias() AnyAlias { return Tag_Gate{ok: true} }\n",
		"TagAlias":          "\ntype TagAlias = Tag_Gate\nfunc LeakTagAlias() TagAlias { return Tag_Gate{ok: true} }\n",
		"ChainedSliceAlias": "\ntype InnerAlias = Tag_Gate\ntype SliceAlias = []InnerAlias\nfunc LeakSliceAlias() SliceAlias { return SliceAlias{{ok: true}} }\n",
		"GenericAlias":      "\ntype GenBox[T any] = []T\nfunc LeakGenAlias() GenBox[Tag_Gate] { return GenBox[Tag_Gate]{{ok: true}} }\n",
		"TypeParam":         "\nfunc LeakTypeParam[T any]() T { var z T; return z }\n",
		"OutParam":          "\nfunc LeakOut(out *Tag_Gate) { *out = Tag_Gate{ok: true} }\n",
		"Callback":          "\nfunc LeakCB(cb func(Tag_Gate)) { cb(Tag_Gate{ok: true}) }\n",
	}
	for name, snippet := range leaks {
		t.Run("B7_SealedLeak_"+name, func(t *testing.T) {
			d, m := clone(t)
			sp := filepath.Join(d, "internal", "sealed", "sealed.go")
			raw, err := os.ReadFile(sp)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(sp, append(raw, []byte(snippet)...), 0644); err != nil {
				t.Fatal(err)
			}
			code, rep := runVerifyJSON(t, d, m)
			if code != exitFail || !hasFinding(rep, "FAIL", "UNAUTHENTICATED_TAG_MINT") {
				t.Fatalf("leak %s: expected FAIL/UNAUTHENTICATED_TAG_MINT, got exit=%d findings=%+v", name, code, rep.Findings)
			}
		})
	}

	// B7: instantiating an unauthorized Cap_* via type alias in caps.go (Go 1.23+ *types.Alias)
	t.Run("B7_CapAliasEscalation", func(t *testing.T) {
		d, m := clone(t)
		cp := filepath.Join(d, "internal", "sealed", "caps", "caps.go")
		patchInFunc(t, cp, "func RunMain(",
			"flags, flagErr := rt.ParseRuntimeFlags(argv)",
			"flags, flagErr := rt.ParseRuntimeFlags(argv)\n\ttype evilCap = Cap_spend\n\t_ = evilCap{}")
		code, rep := runVerifyJSON(t, d, m)
		if code != exitFail || !hasFinding(rep, "FAIL", "CAP_ESCALATION") {
			t.Fatalf("expected FAIL/CAP_ESCALATION, got exit=%d findings=%+v", code, rep.Findings)
		}
	})
}

func TestOracleB8ExternFuncValueRejected(t *testing.T) {
	t.Parallel()
	compiler := buildCompiler(t)
	srcDir := t.TempDir()
	src := `
import "std/bytes"

fn hasHi(a: bytes, b: bytes) -> bool {
  return bytesContains(a, b)
}

entry flow main() -> Result<Unit, Error> {
  let _ = hasHi(bytesFromString("hi"), bytesFromString("i"))
  return Ok(unit())
}
`
	if err := os.WriteFile(filepath.Join(srcDir, "app.ire"), []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	modDir, manifestPath := emitExample(t, compiler, srcDir)
	if code, rep := runVerifyJSON(t, modDir, manifestPath); code != exitPass {
		t.Fatalf("baseline expected PASS, got exit=%d findings=%+v", code, rep.Findings)
	}
	mainPath := filepath.Join(modDir, "main.go")
	raw, err := os.ReadFile(mainPath)
	if err != nil {
		t.Fatal(err)
	}
	s := string(raw)
	idx := strings.Index(s, ".Contains(")
	if idx < 0 {
		t.Fatalf("expected .Contains( in main.go:\n%s", s)
	}
	start := idx
	for start > 0 && (s[start-1] == '_' || (s[start-1] >= 'a' && s[start-1] <= 'z') || (s[start-1] >= '0' && s[start-1] <= '9')) {
		start--
	}
	alias := s[start:idx]
	patched := strings.Replace(s, alias+".Contains(", "func() func([]byte, []byte) bool { cfn := "+alias+".Contains; return cfn }()(", 1)
	if err := os.WriteFile(mainPath, []byte(patched), 0644); err != nil {
		t.Fatal(err)
	}
	code, rep := runVerifyJSON(t, modDir, manifestPath)
	if code != exitFail || !hasFinding(rep, "FAIL", "UNSAFE_EXTERN_VALUE") {
		t.Fatalf("expected FAIL/UNSAFE_EXTERN_VALUE, got exit=%d findings=%+v", code, rep.Findings)
	}
}
