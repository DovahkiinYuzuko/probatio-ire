from __future__ import annotations

import json
import re
import subprocess
import tempfile
from pathlib import Path

import pytest
import z3
from conftest import get_oracle_examples
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

import solve_smt

MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1
RANGE_RE = re.compile(r"^\[(-?\d+),\s*(-?\d+)\]$")
SAFE_HELPER_RE = re.compile(r"\brt\.Safe(?:Add|Sub|Mul|Div|Mod|Neg)\b")
BINARY_OPS = ("+", "-", "*", "/", "%")
BOUNDARY_POINTS = [
    MIN_I64,
    MIN_I64 + 1,
    -(1 << 32),
    -(1 << 31),
    -(1 << 16),
    -100,
    -2,
    -1,
    0,
    1,
    2,
    100,
    (1 << 16) - 1,
    (1 << 31) - 1,
    (1 << 32),
    MAX_I64 - 1,
    MAX_I64,
]


def _i64_interval() -> st.SearchStrategy[tuple[int, int]]:
    point = st.one_of(
        st.sampled_from(BOUNDARY_POINTS),
        st.integers(min_value=-1000, max_value=1000),
        st.integers(min_value=MIN_I64, max_value=MAX_I64),
    )
    return st.tuples(point, point).map(lambda pair: (min(pair), max(pair)))


def _indep_in_i64(expr: z3.ArithRef) -> z3.BoolRef:
    return z3.And(expr >= MIN_I64, expr <= MAX_I64)


def _indep_binary_spec(
    op: str, a_bounds: tuple[int, int], b_bounds: tuple[int, int]
) -> tuple[bool, z3.ArithRef, list[z3.BoolRef]]:
    """Return (is_safe, exact_int_result, constraints) using mathematical integers in QF_NIA.

    Deliberately uses unbounded integer arithmetic (separate from probatio-ire's 128-bit QF_BV
    encoding) with explicit truncation-toward-zero semantics for `/` and `%` matching Go/Ire.
    """
    a = z3.Int("a")
    b = z3.Int("b")
    constraints: list[z3.BoolRef] = [
        a >= a_bounds[0],
        a <= a_bounds[1],
        b >= b_bounds[0],
        b <= b_bounds[1],
    ]
    if op == "+":
        res = a + b
        ok = _indep_in_i64(res)
    elif op == "-":
        res = a - b
        ok = _indep_in_i64(res)
    elif op == "*":
        res = a * b
        ok = _indep_in_i64(res)
    elif op in ("/", "%"):
        ok = z3.And(b != 0, z3.Not(z3.And(a == MIN_I64, b == -1)))
        q = z3.Int("q")
        r = z3.Int("r")
        abs_b = z3.If(b >= 0, b, -b)
        constraints.append(
            z3.Implies(
                b != 0,
                z3.And(
                    a == q * b + r,
                    z3.If(a >= 0, z3.And(r >= 0, r < abs_b), z3.And(r <= 0, r > -abs_b)),
                ),
            )
        )
        res = q if op == "/" else r
    else:
        raise ValueError(f"unsupported op: {op}")

    solver = z3.SolverFor("QF_NIA")
    solver.set("timeout", 10000)
    solver.add(*constraints, z3.Not(ok))
    verdict = solver.check()
    assert verdict in (z3.unsat, z3.sat), f"independent Z3 returned {verdict} for {a_bounds} {op} {b_bounds}"
    return verdict == z3.unsat, res, constraints


def _indep_bounds_contain(res: z3.ArithRef, constraints: list[z3.BoolRef], lo: int, hi: int) -> None:
    solver = z3.SolverFor("QF_NIA")
    solver.set("timeout", 10000)
    outside = z3.Or(res < lo, res > hi)
    solver.add(*constraints, outside)
    verdict = solver.check()
    assert verdict == z3.unsat, (
        f"reported range [{lo}, {hi}] missed value in model: {solver.model() if verdict == z3.sat else verdict}"
    )


def _extract_go_func_body(go_src: str, func_name: str) -> str:
    marker = f"func {func_name}("
    start = go_src.index(marker)
    brace_start = go_src.index("{", start)
    depth = 0
    for idx in range(brace_start, len(go_src)):
        ch = go_src[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return go_src[brace_start : idx + 1]
    raise AssertionError(f"unterminated Go function body for {func_name}")


def _is_guaranteed_unsafe_binary(op: str, a_bounds: tuple[int, int], b_bounds: tuple[int, int]) -> bool:
    """Return True if NO input pair in the Cartesian domain can execute without overflow/div-zero."""
    a = z3.Int("a")
    b = z3.Int("b")
    constraints = [
        a >= a_bounds[0],
        a <= a_bounds[1],
        b >= b_bounds[0],
        b <= b_bounds[1],
    ]
    if op == "+":
        ok = _indep_in_i64(a + b)
    elif op == "-":
        ok = _indep_in_i64(a - b)
    elif op == "*":
        ok = _indep_in_i64(a * b)
    else:
        ok = z3.And(b != 0, z3.Not(z3.And(a == MIN_I64, b == -1)))
    solver = z3.SolverFor("QF_NIA")
    solver.set("timeout", 10000)
    solver.add(*constraints, ok)
    return solver.check() == z3.unsat


def test_solve_smt_bv_to_nia_matches_qfbv_exhaustively_4bit() -> None:
    """Prove the exact signed QF_BV -> QF_NIA fallback agrees with QF_BV across all 4-bit inputs."""
    w = 4
    smin, smax = -(1 << (w - 1)), (1 << (w - 1)) - 1
    mask = (1 << w) - 1
    a, b = z3.BitVecs("a b", w)

    for op_name, fn in [
        ("add", lambda x, y: x + y),
        ("sub", lambda x, y: x - y),
        ("mul", lambda x, y: x * y),
        ("sdiv", lambda x, y: x / y),
        ("srem", lambda x, y: z3.SRem(x, y)),
    ]:
        for av in range(smin, smax + 1):
            for bv in range(smin, smax + 1):
                bv_res = z3.simplify(fn(z3.BitVecVal(av & mask, w), z3.BitVecVal(bv & mask, w)))
                assert z3.is_bv_value(bv_res)
                want = bv_res.as_signed_long()
                formula = z3.And(
                    a == z3.BitVecVal(av & mask, w),
                    b == z3.BitVecVal(bv & mask, w),
                    fn(a, b) != z3.BitVecVal(want & mask, w),
                )
                verdict, _, reason = solve_smt._check_via_qfnia_fallback([formula], timeout_ms=5000)
                assert verdict == z3.unsat, f"{op_name}({av}, {bv}) != {want}: {verdict} ({reason})"

    for av in range(smin, smax + 1):
        neg_want = z3.simplify(-z3.BitVecVal(av & mask, w)).as_signed_long()
        neg_formula = z3.And(
            a == z3.BitVecVal(av & mask, w),
            (-a) != z3.BitVecVal(neg_want & mask, w),
        )
        assert solve_smt._check_via_qfnia_fallback([neg_formula], timeout_ms=5000)[0] == z3.unsat

        sext_formula = z3.And(
            a == z3.BitVecVal(av & mask, w),
            z3.SignExt(4, a) != z3.BitVecVal(av & 0xFF, 8),
        )
        assert solve_smt._check_via_qfnia_fallback([sext_formula], timeout_ms=5000)[0] == z3.unsat


@settings(
    max_examples=get_oracle_examples(20),
    deadline=None,
    suppress_health_check=[HealthCheck.function_scoped_fixture],
)
@given(
    cases=st.lists(
        st.tuples(st.sampled_from(BINARY_OPS), _i64_interval(), _i64_interval()).filter(
            lambda item: not _is_guaranteed_unsafe_binary(*item)
        ),
        min_size=6,
        max_size=6,
    )
)
def test_interval_and_emit_smt_agree_with_independent_z3(
    probatio_bin: str, cases: list[tuple[str, tuple[int, int], tuple[int, int]]]
) -> None:
    lines: list[str] = []
    expected: dict[str, tuple[str, bool, z3.ArithRef, list[z3.BoolRef], tuple[int, int], tuple[int, int]]] = {}
    for i, (op, ab, bb) in enumerate(cases):
        is_safe, res_int, constraints = _indep_binary_spec(op, ab, bb)
        fname = f"fn_{i}"
        expected[fname] = (op, is_safe, res_int, constraints, ab, bb)
        lines.append(f"type A_{i} = int where {ab[0]}..{ab[1]}")
        lines.append(f"type B_{i} = int where {bb[0]}..{bb[1]}")
        lines.append(f"fn {fname}(a: A_{i}, b: B_{i}) -> int {{ return a {op} b }}")
    lines.append("entry flow main() -> Unit { }")
    src = "\n".join(lines) + "\n"

    with tempfile.TemporaryDirectory(prefix="probatio-oracle-") as td:
        ire_path = Path(td) / "batch.ire"
        ire_path.write_text(src, encoding="utf-8")

        prove_proc = subprocess.run(
            [probatio_bin, "prove", "--json", str(ire_path)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert prove_proc.returncode == 0, f"prove failed:\n{src}\n{prove_proc.stderr or prove_proc.stdout}"
        prove_data = json.loads(prove_proc.stdout)
        arith_by_fn = {item["func"]: item for item in prove_data.get("arith_ops", [])}

        smt_proc = subprocess.run(
            [probatio_bin, "emit-smt", str(ire_path)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert smt_proc.returncode == 0, f"emit-smt failed:\n{smt_proc.stderr or smt_proc.stdout}"
        smt_report = solve_smt.solve_smt2_text(smt_proc.stdout, source=str(ire_path))
        smt_by_fn = {fn["name"]: fn for fn in smt_report["functions"]}

    for fname, (op, indep_safe, res_int, constraints, ab, bb) in expected.items():
        # 1. Interval soundness: if Go claims PROVED, independent Z3 must also prove unsat.
        arith = arith_by_fn[fname]
        if arith["status"] == "PROVED":
            assert indep_safe, f"UNSOUND PROVED for {ab} {op} {bb}: {arith}"
            # 2. Reported interval [lo, hi] must soundly enclose every reachable mathematical result.
            m = RANGE_RE.match(arith.get("range", ""))
            assert m is not None, f"unexpected range format: {arith}"
            _indep_bounds_contain(res_int, constraints, int(m.group(1)), int(m.group(2)))

        # 3. emit-smt equivalence against the independent Python Z3 formula.
        smt_fn = smt_by_fn[fname]
        assert smt_fn["supported"] is True, f"expected {fname} supported in emit-smt: {smt_fn}"
        want_status = "PROVED" if indep_safe else "COUNTEREXAMPLE"
        assert smt_fn["status"] == want_status, f"emit-smt mismatch for {ab} {op} {bb}: got {smt_fn}, want {want_status}"


@pytest.mark.parametrize(
    ("name", "decls", "expr", "expect_proved"),
    [
        ("safe_add", "type X = int where 0..100\ntype Y = int where -50..50", "a + b", True),
        ("unsafe_add", f"type X = int where 0..{MAX_I64}\ntype Y = int where 0..1", "a + b", False),
        ("safe_sub", "type X = int where -1000..1000\ntype Y = int where -1000..1000", "a - b", True),
        ("unsafe_sub", f"type X = int where {MIN_I64}..0\ntype Y = int where 0..1", "a - b", False),
        ("safe_mul", "type X = int where -3000000000..3000000000\ntype Y = int where -3000000000..3000000000", "a * b", True),
        ("unsafe_mul", "type X = int where 0..4000000000\ntype Y = int where 0..4000000000", "a * b", False),
        ("safe_div", "type X = int where -1000..1000\ntype Y = int where 1..100", "a / b", True),
        ("unsafe_div_zero", "type X = int where 1..10\ntype Y = int where -1..1", "a / b", False),
        ("unsafe_div_min", f"type X = int where {MIN_I64}..{MIN_I64 + 1}\ntype Y = int where -1..-1", "a / b", False),
        ("safe_mod", f"type X = int where {MIN_I64}..{MAX_I64}\ntype Y = int where 2..16", "a % b", True),
        ("safe_neg", f"type X = int where {MIN_I64 + 1}..{MAX_I64}\ntype Y = int where 0..0", "-a", True),
        ("unsafe_neg_min", f"type X = int where {MIN_I64}..{MIN_I64 + 1}\ntype Y = int where 0..0", "-a", False),
    ],
)
def test_codegen_safe_helper_elision_matches_z3(
    probatio_bin: str, tmp_path: Path, name: str, decls: str, expr: str, expect_proved: bool
) -> None:
    src = f"{decls}\nfn target(a: X, b: Y) -> int {{ return {expr} }}\nentry flow main() -> Unit {{ }}\n"
    ire_path = tmp_path / f"{name}.ire"
    out_go = tmp_path / f"{name}.go"
    ire_path.write_text(src, encoding="utf-8")

    smt_proc = subprocess.run(
        [probatio_bin, "emit-smt", str(ire_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert smt_proc.returncode == 0, smt_proc.stderr or smt_proc.stdout
    rep = solve_smt.solve_smt2_text(smt_proc.stdout, source=name)
    assert rep["functions"][0]["status"] == ("PROVED" if expect_proved else "COUNTEREXAMPLE")

    emit_proc = subprocess.run(
        [probatio_bin, "emit-go", "-o", str(out_go), str(ire_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert emit_proc.returncode == 0, emit_proc.stderr or emit_proc.stdout
    body = _extract_go_func_body(out_go.read_text(encoding="utf-8"), "wf_target")
    has_safe_helper = bool(SAFE_HELPER_RE.search(body))
    assert has_safe_helper == (not expect_proved), f"{name}: unexpected safe helper presence in:\n{body}"
