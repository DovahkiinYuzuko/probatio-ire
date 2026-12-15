"""Regression tests for P6 oracle fixes in solve_smt.py."""

from __future__ import annotations

import sys
from pathlib import Path

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import solve_smt  # noqa: E402


def test_parse_upgrades_preceding_empty_unsupported_block() -> None:
    script = """
(set-logic QF_BV)
; ========================================
; fn foo
; fn foo (1 verification condition(s))
(declare-const param_x (_ BitVec 8))
; VC vc_1 [overflow +] at t.ire:1:1
(push 1)
(assert (not (= param_x param_x)))
(check-sat)
(pop 1)
"""
    _, funcs = solve_smt.parse_smt2_units(script)
    assert len(funcs) == 1
    assert funcs[0].name == "foo"
    assert funcs[0].supported is True
    assert len(funcs[0].vcs) == 1


def test_nary_xor_and_eq_in_nia_translator() -> None:
    # 3-way xor: (xor true true true) is True.
    a, b, c = z3.Bools("param_a param_b param_c")
    xor3 = z3.parse_smt2_string(
        "(declare-const param_a Bool)"
        "(declare-const param_b Bool)"
        "(declare-const param_c Bool)"
        "(assert (xor param_a param_b param_c))"
        "(assert param_a)(assert param_b)(assert param_c)"
    )
    res, _, reason = solve_smt._check_via_qfnia_fallback(list(xor3), 5000)
    assert res == z3.sat, f"expected sat for xor(T,T,T), got {res} ({reason})"

    # 3-way eq: (= 1 1 2) must be UNSAT (previously ignored 3rd operand!).
    eq3 = z3.parse_smt2_string(
        "(declare-const param_x (_ BitVec 8))"
        "(declare-const param_y (_ BitVec 8))"
        "(declare-const param_z (_ BitVec 8))"
        "(assert (= param_x param_y param_z))"
        "(assert (= param_x #x01))"
        "(assert (= param_y #x01))"
        "(assert (= param_z #x02))"
    )
    res_eq, _, reason_eq = solve_smt._check_via_qfnia_fallback(list(eq3), 5000)
    assert res_eq == z3.unsat, f"expected unsat for (= 1 1 2), got {res_eq} ({reason_eq})"

    # 3-way bool eq: (= true true false) must be UNSAT.
    beq3 = z3.parse_smt2_string(
        "(declare-const param_a Bool)"
        "(declare-const param_b Bool)"
        "(declare-const param_c Bool)"
        "(assert (= param_a param_b param_c))"
        "(assert param_a)(assert param_b)(assert (not param_c))"
    )
    res_beq, _, reason_beq = solve_smt._check_via_qfnia_fallback(list(beq3), 5000)
    assert res_beq == z3.unsat, f"expected unsat for (= T T F), got {res_beq} ({reason_beq})"


def test_nary_xor_and_eq_direct_multi_child_ast() -> None:
    class _FakeDecl:
        def __init__(self, kind: int, name: str) -> None:
            self._kind = kind
            self._name = name

        def kind(self) -> int:
            return self._kind

        def name(self) -> str:
            return self._name

    class _FakeBoolApp:
        def __init__(self, oid: int, kind: int, name: str, children: list[z3.ExprRef]) -> None:
            self._oid = oid
            self._decl = _FakeDecl(kind, name)
            self._children = children

        def get_id(self) -> int:
            return self._oid

        def decl(self) -> _FakeDecl:
            return self._decl

        def children(self) -> list[z3.ExprRef]:
            return self._children

    orig_is_bool = z3.is_bool
    orig_is_app = z3.is_app
    try:
        z3.is_bool = lambda e: True if isinstance(e, _FakeBoolApp) else orig_is_bool(e)
        z3.is_app = lambda e: True if isinstance(e, _FakeBoolApp) else orig_is_app(e)
        tr = solve_smt._SignedBVToNIATranslator()
        xor_node = _FakeBoolApp(999001, z3.Z3_OP_XOR, "xor", [z3.BoolVal(True), z3.BoolVal(True), z3.BoolVal(True)])
        eq_bv_node = _FakeBoolApp(999002, z3.Z3_OP_EQ, "=", [z3.BitVecVal(1, 8), z3.BitVecVal(1, 8), z3.BitVecVal(2, 8)])
        eq_bool_node = _FakeBoolApp(999003, z3.Z3_OP_EQ, "=", [z3.BoolVal(True), z3.BoolVal(True), z3.BoolVal(False)])
        s_xor = z3.Solver()
        s_xor.add(tr.tr_bool(xor_node))
        assert s_xor.check() == z3.sat
        s_eq = z3.Solver()
        s_eq.add(tr.tr_bool(eq_bv_node))
        assert s_eq.check() == z3.unsat
        s_beq = z3.Solver()
        s_beq.add(tr.tr_bool(eq_bool_node))
        assert s_beq.check() == z3.unsat
    finally:
        z3.is_bool = orig_is_bool
        z3.is_app = orig_is_app


def test_one_bit_bvsdiv_neg_one_by_zero_clamped() -> None:
    # In SMT-LIB2, for 1-bit BV (#b1 == signed -1, #b0 == signed 0):
    # bvsdiv(#b1, #b0) = #b1 (signed -1).
    formulas = z3.parse_smt2_string(
        "(declare-const param_a (_ BitVec 1))"
        "(declare-const param_b (_ BitVec 1))"
        "(assert (= param_a #b1))"
        "(assert (= param_b #b0))"
        "(assert (not (= (bvsdiv param_a param_b) #b1)))"
    )
    res, _, reason = solve_smt._check_via_qfnia_fallback(list(formulas), 5000)
    assert res == z3.unsat, f"expected unsat for 1-bit bvsdiv(-1, 0) == -1, got {res} ({reason})"


def test_non_qfbv_logic_routed_directly() -> None:
    script = """
(set-logic QF_SLIA)
; fn check_str (1 verification condition(s))
(declare-const param_s String)
(assert (= (str.len param_s) 2))
; VC vc_1 [tag_proves LenTwo] at s.ire:1:1
(push 1)
(assert (not (>= (str.len param_s) 1)))
(check-sat)
(pop 1)
"""
    report = solve_smt.solve_smt2_text(script, timeout_ms=5000)
    assert report["summary"]["PROVED"] == 1
    assert report["functions"][0]["results"][0]["logic"] == "QF_SLIA"
