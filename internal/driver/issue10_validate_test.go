package driver

import (
	"strings"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/codegen"
	"probatio-ire/internal/manifest"
	"probatio-ire/internal/types"
	"probatio-ire/runtime/rt"
)

func TestIssue10ValidateDataNamedBoolAndMinMaxLen(t *testing.T) {
	t.Parallel()
	// Verify validateNode handles KNamed with KBool base (previously fell into "unsupported base type").
	onlyTrue := &types.Type{
		Kind:     types.KNamed,
		Name:     "OnlyTrue",
		Base:     types.KBool,
		IsUnion:  true,
		Literals: []ast.Literal{{Kind: ast.LitBool, Bool: true}},
	}
	trueNode, err := rt.ParseStrictJSON([]byte("true"))
	if err != nil {
		t.Fatal(err)
	}
	falseNode, err := rt.ParseStrictJSON([]byte("false"))
	if err != nil {
		t.Fatal(err)
	}
	strNode, err := rt.ParseStrictJSON([]byte(`"not-a-bool"`))
	if err != nil {
		t.Fatal(err)
	}
	if msg := validateNode(trueNode, onlyTrue, "enabled"); msg != "" {
		t.Fatalf("validateNode(true, OnlyTrue) failed unexpectedly: %q", msg)
	}
	if msg := validateNode(falseNode, onlyTrue, "enabled"); msg == "" || strings.Contains(msg, "unsupported base type") {
		t.Fatalf("validateNode(false, OnlyTrue) should reject disallowed union value, got %q", msg)
	}
	if msg := validateNode(strNode, onlyTrue, "enabled"); !strings.Contains(msg, "expected bool") {
		t.Fatalf("validateNode(string, OnlyTrue) should report expected bool, got %q", msg)
	}

	// Verify min_len and max_len consistency across types, manifest.BuildSchemaRule, and codegen.
	strTy := &types.Type{
		Kind: types.KNamed,
		Name: "ShortCode",
		Base: types.KString,
		Constraints: []ast.Constraint{
			{Kind: "min_len", MinInt: 2},
			{Kind: "max_len", MaxInt: 4},
		},
	}
	if ok, _ := strTy.CheckString("a"); ok {
		t.Fatalf("CheckString should reject string shorter than min_len(2)")
	}
	if ok, _ := strTy.CheckString("abcde"); ok {
		t.Fatalf("CheckString should reject string longer than max_len(4)")
	}
	if ok, reason := strTy.CheckString("abc"); !ok {
		t.Fatalf("CheckString should accept string within min_len(2)..max_len(4), got %q", reason)
	}

	sc := &checker.SchemaInfo{
		Name: "Cfg",
		File: "cfg.json",
		Fields: []checker.SchemaField{
			{Path: "code", Type: strTy},
		},
	}
	rule := manifest.BuildSchemaRule(sc)
	if len(rule.Fields) != 1 || len(rule.Fields[0].Constraints) != 2 {
		t.Fatalf("unexpected SchemaRule fields/constraints: %+v", rule)
	}
	c0, c1 := rule.Fields[0].Constraints[0], rule.Fields[0].Constraints[1]
	if c0.Kind != "min_len" || c0.MinInt == nil || *c0.MinInt != 2 {
		t.Fatalf("BuildSchemaRule dropped min_len bound: %+v", c0)
	}
	if c1.Kind != "max_len" || c1.MaxInt == nil || *c1.MaxInt != 4 {
		t.Fatalf("BuildSchemaRule dropped max_len bound: %+v", c1)
	}

	// Verify codegen emits min_len / max_len guards in both sealed and caps SchemaRule.
	cp := &checker.CheckedProgram{
		Types:       map[string]*types.Type{"ShortCode": strTy},
		TypeOrder:   []string{"ShortCode"},
		Schemas:     map[string]*checker.SchemaInfo{"Cfg": sc},
		SchemaOrder: []string{"Cfg"},
		Funcs:       map[string]*checker.FuncInfo{},
		Externs:     map[string]*checker.ExternInfo{},
		CallGraph:   map[string][]string{},
	}
	files, err := codegen.EmitModule(cp, "probatio-ire-app")
	if err != nil {
		t.Fatalf("codegen.EmitModule failed: %v", err)
	}
	sealedSrc := string(files["internal/sealed/sealed.go"])
	if !strings.Contains(sealedSrc, "n < 2") || !strings.Contains(sealedSrc, "n > 4") {
		t.Fatalf("sealed.go missing min_len/max_len guards:\n%s", sealedSrc)
	}
	capsSrc := string(files["internal/sealed/caps/caps.go"])
	if !strings.Contains(capsSrc, `Kind: "min_len", MinInt: rt.Int64Ptr(2)`) ||
		!strings.Contains(capsSrc, `Kind: "max_len", MaxInt: rt.Int64Ptr(4)`) {
		t.Fatalf("caps.go missing min_len/max_len SchemaRule bounds:\n%s", capsSrc)
	}
}
