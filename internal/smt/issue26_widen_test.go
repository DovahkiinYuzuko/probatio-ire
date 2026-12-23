package smt_test

import (
	"context"
	"testing"

	"probatio-ire/internal/ast"
	"probatio-ire/internal/checker"
	"probatio-ire/internal/parser"
	"probatio-ire/internal/smt"
	"probatio-ire/internal/testutil"
)

func TestIssue26ExplicitWidenPreservesSMTDomainAndProvesWithZ3(t *testing.T) {
	src := `
type Meter = int where 0..100
type HP = int where 0..999
type StatVal = int where 0..999
type RoleSmall = "viewer" | "editor"
type RoleAll = "viewer" | "editor" | "admin"

fn combineMeterAndHP(m: Meter, h: HP) -> int {
  let s1: StatVal = StatVal.widen(m)
  let s2: StatVal = StatVal.widen(h)
  return s1 + s2
}

fn promoteRole(r: RoleSmall) -> RoleAll {
  return RoleAll.widen(r)
}

fn checkPromotedRole(r: RoleSmall) -> int {
  let all: RoleAll = RoleAll.widen(r)
  return match all {
    "viewer" => 1,
    "editor" => 2,
    "admin" => 3,
  }
}
`
	f, pdiags := parser.ParseSource("issue26_smt.ire", src)
	if len(pdiags) > 0 {
		t.Fatalf("parse failed: %v", pdiags)
	}
	cp, cdiags := checker.Check(&ast.Program{Files: []*ast.File{f}})
	if len(cdiags) > 0 {
		t.Fatalf("check failed: %v", cdiags)
	}

	units := smt.EmitProgram(cp)
	if len(units) != 3 {
		t.Fatalf("expected 3 SMT units, got %d", len(units))
	}
	for _, u := range units {
		if !u.Supported {
			t.Fatalf("expected %s Supported, got reasons=%v", u.Name, u.Reasons)
		}
	}

	z3 := testutil.RequireZ3(t)
	results := smt.CheckUnits(context.Background(), z3, units)
	for _, fr := range results {
		if fr.Status != "PROVED" {
			t.Fatalf("expected %s PROVED, got %+v", fr.Name, fr)
		}
	}
}
