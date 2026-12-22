package puritycore

import (
	"go/types"
	"os"
	"path/filepath"
	"testing"
)

func TestIsPointerOrRefFastPathMatrix(t *testing.T) {
	pkg := types.NewPackage("example.com/p", "p")
	intT := types.Typ[types.Int]
	strT := types.Typ[types.String]
	byteT := types.Universe.Lookup("byte").Type()
	errT := types.Universe.Lookup("error").Type()
	anyT := types.Universe.Lookup("any").Type()

	// Named basic & alias
	namedInt := types.NewNamed(types.NewTypeName(0, pkg, "MyInt", nil), intT, nil)
	aliasInt := types.NewAlias(types.NewTypeName(0, pkg, "AliasInt", nil), intT)
	// Structs
	plainStruct := types.NewStruct([]*types.Var{
		types.NewField(0, pkg, "A", intT, false),
		types.NewField(0, pkg, "B", strT, false),
	}, nil)
	refStruct := types.NewStruct([]*types.Var{
		types.NewField(0, pkg, "A", intT, false),
		types.NewField(0, pkg, "S", types.NewSlice(byteT), false),
	}, nil)
	nestedRefStruct := types.NewStruct([]*types.Var{
		types.NewField(0, pkg, "Inner", refStruct, false),
	}, nil)
	nestedPlainStruct := types.NewStruct([]*types.Var{
		types.NewField(0, pkg, "Inner", plainStruct, false),
	}, nil)
	// TypeParam
	tp := types.NewTypeParam(types.NewTypeName(0, pkg, "T", nil), anyT)
	// Signature
	sig := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	// Cyclic struct (ill-typed guard)
	cycNamed := types.NewNamed(types.NewTypeName(0, pkg, "Cyc", nil), nil, nil)
	cycNamed.SetUnderlying(types.NewStruct([]*types.Var{
		types.NewField(0, pkg, "Self", cycNamed, false),
	}, nil))

	cases := []struct {
		name string
		typ  types.Type
		want bool
	}{
		{"nil", nil, false},
		{"int", intT, false},
		{"byte", byteT, false},
		{"namedInt", namedInt, false},
		{"aliasInt", aliasInt, false},
		{"sig", sig, false},
		{"ptr", types.NewPointer(intT), true},
		{"slice", types.NewSlice(byteT), true},
		{"map", types.NewMap(strT, intT), true},
		{"chan", types.NewChan(types.SendRecv, intT), true},
		{"error", errT, true},
		{"any", anyT, true},
		{"typeParam", tp, true},
		{"arrBasic", types.NewArray(intT, 4), false},
		{"arrPtr", types.NewArray(types.NewPointer(intT), 4), true},
		{"emptyStruct", types.NewStruct(nil, nil), false},
		{"plainStruct", plainStruct, false},
		{"refStruct", refStruct, true},
		{"nestedPlainStruct", nestedPlainStruct, false},
		{"nestedRefStruct", nestedRefStruct, true},
		{"cyclicStruct", cycNamed, false},
	}
	for _, tc := range cases {
		if got := IsPointerOrRef(tc.typ); got != tc.want {
			t.Errorf("IsPointerOrRef(%s) = %v, want %v", tc.name, got, tc.want)
		}
	}
}

func TestComputeLocalFuncParamMutationsDeepChain(t *testing.T) {
	// 10-hop call chain (> old arbitrary pass < 8 limit) mutating a slice parameter
	src := `package deepchain
var g = []int{1, 2, 3}
func f10(s []int) { s[0] = 99 }
func f9(s []int)  { f10(s) }
func f8(s []int)  { f9(s) }
func f7(s []int)  { f8(s) }
func f6(s []int)  { f7(s) }
func f5(s []int)  { f6(s) }
func f4(s []int)  { f5(s) }
func f3(s []int)  { f4(s) }
func f2(s []int)  { f3(s) }
func f1(s []int)  { f2(s) }
func TouchGlobal() { f1(g) }
func ReadGlobal() int { return g[0] }
`
	root := t.TempDir()
	pkgDir := filepath.Join(root, "deepchain")
	if err := os.MkdirAll(pkgDir, 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "deep.go"), []byte(src), 0644); err != nil {
		t.Fatal(err)
	}
	lf, err := Scan([]string{"deepchain"}, Options{SrcDir: root})
	if err != nil {
		t.Fatalf("Scan failed: %v", err)
	}
	pr := lf.Packages["deepchain"]
	if pr == nil {
		t.Fatalf("missing deepchain package report")
	}
	if sym := pr.Symbols["ReadGlobal"]; sym == nil || sym.Status != Impure {
		t.Fatalf("expected ReadGlobal to be IMPURE via 10-hop param mutation of g, got %+v", sym)
	}
}
