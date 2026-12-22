#!/usr/bin/env python3
"""Solve SMT-LIB2 verification conditions emitted by `probatio-ire emit-smt` using z3-solver."""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import z3

FN_SUPPORTED_RE = re.compile(r"^;\s*fn\s+(\S+)\s+\((\d+)\s+verification condition\(s\)\)\s*$")
FN_HEADER_RE = re.compile(r"^;\s*fn\s+(\S+)\s*$")
UNSUPPORTED_RE = re.compile(r"^;\s*UNSUPPORTED:\s*(.+?)\s*$")
VC_HEADER_RE = re.compile(r"^;\s*VC\s+(\S+)\s+\[([^\]]+)\]\s+at\s+(.+?)\s*$")
BANNER_RE = re.compile(r"^;\s*=+\s*$")
SET_LOGIC_RE = re.compile(r"^\(\s*set-logic\s+([^\s()]+)\s*\)\s*$")


@dataclass
class VCItem:
    id: str
    kind: str
    op: str
    location: str
    assertions: list[str] = field(default_factory=list)


@dataclass
class FuncBlock:
    name: str
    supported: bool
    reasons: list[str] = field(default_factory=list)
    body_lines: list[str] = field(default_factory=list)
    vcs: list[VCItem] = field(default_factory=list)
    logic: str | None = None


def extract_declared_logic(text: str) -> str:
    """Return the declared SMT-LIB2 logic from the shared prelude (defaulting to QF_BV)."""
    for raw_line in text.replace("\r\n", "\n").splitlines():
        stripped = raw_line.strip()
        if not stripped or BANNER_RE.match(stripped):
            continue
        if FN_SUPPORTED_RE.match(stripped) or FN_HEADER_RE.match(stripped):
            break
        if m := SET_LOGIC_RE.match(stripped):
            return m.group(1)
    return "QF_BV"


def parse_smt2_units(text: str) -> tuple[str, list[FuncBlock]]:
    """Split a `probatio-ire emit-smt` script into its shared prelude and function blocks."""
    prelude_lines: list[str] = []
    funcs: list[FuncBlock] = []
    current_fn: FuncBlock | None = None
    current_vc: VCItem | None = None
    seen_any_fn = False

    lines = text.replace("\r\n", "\n").splitlines()
    for raw_line in lines:
        stripped = raw_line.strip()
        if not stripped or BANNER_RE.match(stripped):
            continue

        if m := FN_SUPPORTED_RE.match(stripped):
            name = m.group(1)
            seen_any_fn = True
            current_vc = None
            if (
                funcs
                and funcs[-1].name == name
                and not funcs[-1].supported
                and not funcs[-1].reasons
                and not funcs[-1].body_lines
                and not funcs[-1].vcs
            ):
                funcs[-1].supported = True
                current_fn = funcs[-1]
            else:
                current_fn = FuncBlock(name=name, supported=True)
                funcs.append(current_fn)
            continue

        if m := FN_HEADER_RE.match(stripped):
            seen_any_fn = True
            current_vc = None
            current_fn = FuncBlock(name=m.group(1), supported=False)
            funcs.append(current_fn)
            continue

        if not seen_any_fn:
            if stripped in ("(push 1)", "(pop 1)"):
                continue
            if not stripped.startswith(";"):
                prelude_lines.append(raw_line)
            continue

        assert current_fn is not None

        if m := UNSUPPORTED_RE.match(stripped):
            current_fn.supported = False
            current_fn.reasons.append(m.group(1))
            continue

        if m := VC_HEADER_RE.match(stripped):
            tag_parts = m.group(2).strip().split(None, 1)
            kind = tag_parts[0]
            op = tag_parts[1].strip() if len(tag_parts) > 1 else ""
            current_vc = VCItem(id=m.group(1), kind=kind, op=op, location=m.group(3))
            current_fn.vcs.append(current_vc)
            continue

        if stripped.startswith(";"):
            continue

        if stripped in ("(push 1)", "(pop 1)", "(check-sat)"):
            if stripped == "(pop 1)" and current_vc is not None:
                current_vc = None
            continue

        if m := SET_LOGIC_RE.match(stripped):
            current_fn.logic = m.group(1)
            continue

        if current_vc is not None:
            current_vc.assertions.append(raw_line)
        else:
            current_fn.body_lines.append(raw_line)

    # Strip `(set-logic ...)` from the prelude parsed via parse_smt2_string, since
    # we construct `z3.SolverFor(declared_logic)` explicitly and pass logic-free SMT2 formulas.
    filtered_prelude = [ln for ln in prelude_lines if not SET_LOGIC_RE.match(ln.strip())]
    return "\n".join(filtered_prelude), funcs


class _UnsupportedBVOp(Exception):
    pass


class _SignedBVToNIATranslator:
    """Exact equisatisfiable translation of signed QF_BV formulas into QF_NIA.

    Bit-blasting wide 64x64 -> 128-bit multiplication frequently times out in QF_BV.
    This translator preserves exact SMT-LIB2 two's-complement semantics (including
    truncating bvsdiv/bvsrem, division by zero, and signed overflow wrap-around),
    omitting modular wrap variables only when sound width bounds already stay within
    [-2^(w-1), 2^(w-1) - 1]. Unrecognized operators abort via _UnsupportedBVOp.
    """

    def __init__(self) -> None:
        self.side_constraints: list[z3.BoolRef] = []
        self.bv_vars: dict[str, tuple[z3.ExprRef, z3.ArithRef, int]] = {}
        self.bool_vars: dict[str, tuple[z3.BoolRef, z3.BoolRef]] = {}
        self._bv_cache: dict[int, tuple[z3.ArithRef, int, int, int]] = {}
        self._bool_cache: dict[int, z3.BoolRef] = {}
        self._fresh_counter = 0

    def _fresh_int(self, prefix: str) -> z3.ArithRef:
        self._fresh_counter += 1
        return z3.Int(f"__nia_{prefix}_{self._fresh_counter}")

    @staticmethod
    def _sbounds(width: int) -> tuple[int, int, int]:
        half = 1 << (width - 1)
        return -half, half - 1, 1 << width

    def _wrap_signed(self, expr: z3.ArithRef, lo: int, hi: int, width: int) -> tuple[z3.ArithRef, int, int, int]:
        smin, smax, mod = self._sbounds(width)
        if smin <= lo and hi <= smax:
            return expr, lo, hi, width
        q = self._fresh_int("wq")
        r = self._fresh_int("wr")
        self.side_constraints.append(expr == q * mod + r)
        self.side_constraints.append(r >= smin)
        self.side_constraints.append(r <= smax)
        return r, smin, smax, width

    def _sdiv_srem(
        self, a: z3.ArithRef, b: z3.ArithRef, width: int
    ) -> tuple[z3.ArithRef, z3.ArithRef, int, int]:
        smin, smax, _ = self._sbounds(width)
        q = self._fresh_int("dq")
        r = self._fresh_int("dr")
        abs_b = z3.If(b >= 0, b, -b)
        trunc_spec = z3.And(
            a == q * b + r,
            z3.If(a >= 0, z3.And(r >= 0, r < abs_b), z3.And(r <= 0, r > -abs_b)),
        )
        # Every (a, b) in [smin, smax]^2 admits a unique (q, r) in [smin, smax]^2,
        # so hoisting this definition preserves equisatisfiability under any polarity.
        div0_q = z3.IntVal(-1) if width == 1 else z3.If(a >= 0, -1, 1)
        self.side_constraints.append(
            z3.If(
                b == 0,
                z3.And(q == div0_q, r == a),
                z3.If(
                    z3.And(a == smin, b == -1),
                    z3.And(q == smin, r == 0),
                    trunc_spec,
                ),
            )
        )
        return q, r, smin, smax

    def tr_bv(self, expr: z3.ExprRef) -> tuple[z3.ArithRef, int, int, int]:
        key = expr.get_id()
        if key in self._bv_cache:
            return self._bv_cache[key]
        if not z3.is_bv(expr):
            raise _UnsupportedBVOp(f"expected bit-vector sort, got {expr.sort()}")

        width = expr.size()
        if z3.is_bv_value(expr):
            val = expr.as_signed_long()
            res = (z3.IntVal(val), val, val, width)
            self._bv_cache[key] = res
            return res

        if not z3.is_app(expr):
            raise _UnsupportedBVOp("non-application bit-vector term")

        kind = expr.decl().kind()
        children = expr.children()

        if kind == z3.Z3_OP_UNINTERPRETED and not children:
            name = expr.decl().name()
            smin, smax, _ = self._sbounds(width)
            if name not in self.bv_vars:
                iv = z3.Int(f"__bv_{name}")
                self.bv_vars[name] = (expr, iv, width)
                self.side_constraints.append(iv >= smin)
                self.side_constraints.append(iv <= smax)
            res = (self.bv_vars[name][1], smin, smax, width)
        elif kind == z3.Z3_OP_SIGN_EXT:
            inner, lo, hi, _ = self.tr_bv(children[0])
            res = (inner, lo, hi, width)
        elif kind == z3.Z3_OP_BNEG:
            inner, lo, hi, _ = self.tr_bv(children[0])
            res = self._wrap_signed(-inner, -hi, -lo, width)
        elif kind == z3.Z3_OP_BADD:
            acc, lo, hi, _ = self.tr_bv(children[0])
            for ch in children[1:]:
                rhs, rlo, rhi, _ = self.tr_bv(ch)
                acc, lo, hi, _ = self._wrap_signed(acc + rhs, lo + rlo, hi + rhi, width)
            res = (acc, lo, hi, width)
        elif kind == z3.Z3_OP_BSUB:
            lhs, llo, lhi, _ = self.tr_bv(children[0])
            rhs, rlo, rhi, _ = self.tr_bv(children[1])
            res = self._wrap_signed(lhs - rhs, llo - rhi, lhi - rlo, width)
        elif kind == z3.Z3_OP_BMUL:
            acc, lo, hi, _ = self.tr_bv(children[0])
            for ch in children[1:]:
                rhs, rlo, rhi, _ = self.tr_bv(ch)
                corners = (lo * rlo, lo * rhi, hi * rlo, hi * rhi)
                acc, lo, hi, _ = self._wrap_signed(acc * rhs, min(corners), max(corners), width)
            res = (acc, lo, hi, width)
        elif kind == z3.Z3_OP_BSDIV:
            lhs, _, _, _ = self.tr_bv(children[0])
            rhs, _, _, _ = self.tr_bv(children[1])
            q, _, smin, smax = self._sdiv_srem(lhs, rhs, width)
            res = (q, smin, smax, width)
        elif kind == z3.Z3_OP_BSREM:
            lhs, _, _, _ = self.tr_bv(children[0])
            rhs, _, _, _ = self.tr_bv(children[1])
            _, r, smin, smax = self._sdiv_srem(lhs, rhs, width)
            res = (r, smin, smax, width)
        elif kind == z3.Z3_OP_ITE:
            cond = self.tr_bool(children[0])
            t_val, tlo, thi, _ = self.tr_bv(children[1])
            e_val, elo, ehi, _ = self.tr_bv(children[2])
            res = (z3.If(cond, t_val, e_val), min(tlo, elo), max(thi, ehi), width)
        else:
            raise _UnsupportedBVOp(f"unsupported bit-vector operator: {expr.decl().name()}")

        self._bv_cache[key] = res
        return res

    def tr_bool(self, expr: z3.ExprRef) -> z3.BoolRef:
        key = expr.get_id()
        if key in self._bool_cache:
            return self._bool_cache[key]
        if not z3.is_bool(expr):
            raise _UnsupportedBVOp(f"expected Bool sort, got {expr.sort()}")
        if not z3.is_app(expr):
            raise _UnsupportedBVOp("non-application Bool term")

        kind = expr.decl().kind()
        children = expr.children()

        if kind == z3.Z3_OP_TRUE:
            res: z3.BoolRef = z3.BoolVal(True)
        elif kind == z3.Z3_OP_FALSE:
            res = z3.BoolVal(False)
        elif kind == z3.Z3_OP_UNINTERPRETED and not children:
            name = expr.decl().name()
            if name not in self.bool_vars:
                bv = z3.Bool(f"__bool_{name}")
                self.bool_vars[name] = (expr, bv)
            res = self.bool_vars[name][1]
        elif kind == z3.Z3_OP_NOT:
            res = z3.Not(self.tr_bool(children[0]))
        elif kind == z3.Z3_OP_AND:
            res = z3.And(*(self.tr_bool(c) for c in children))
        elif kind == z3.Z3_OP_OR:
            res = z3.Or(*(self.tr_bool(c) for c in children))
        elif kind == z3.Z3_OP_IMPLIES:
            res = z3.Implies(self.tr_bool(children[0]), self.tr_bool(children[1]))
        elif kind == z3.Z3_OP_XOR:
            if not children:
                raise _UnsupportedBVOp("empty xor application")
            acc = self.tr_bool(children[0])
            for ch in children[1:]:
                acc = z3.Xor(acc, self.tr_bool(ch))
            res = acc
        elif kind == z3.Z3_OP_ITE:
            res = z3.If(self.tr_bool(children[0]), self.tr_bool(children[1]), self.tr_bool(children[2]))
        elif kind == z3.Z3_OP_EQ:
            if len(children) < 2:
                raise _UnsupportedBVOp("equality requires at least 2 operands")
            if all(z3.is_bv(c) for c in children):
                vals = [self.tr_bv(c)[0] for c in children]
            elif all(z3.is_bool(c) for c in children):
                vals = [self.tr_bool(c) for c in children]
            else:
                raise _UnsupportedBVOp(f"unsupported equality sort: {children[0].sort()}")
            if len(vals) == 2:
                res = vals[0] == vals[1]
            else:
                res = z3.And(*(vals[i] == vals[i + 1] for i in range(len(vals) - 1)))
        elif kind == z3.Z3_OP_DISTINCT:
            if all(z3.is_bv(c) for c in children):
                res = z3.Distinct(*(self.tr_bv(c)[0] for c in children))
            elif all(z3.is_bool(c) for c in children):
                res = z3.Distinct(*(self.tr_bool(c) for c in children))
            else:
                raise _UnsupportedBVOp("unsupported distinct sort")
        elif kind == z3.Z3_OP_SLEQ:
            res = self.tr_bv(children[0])[0] <= self.tr_bv(children[1])[0]
        elif kind == z3.Z3_OP_SLT:
            res = self.tr_bv(children[0])[0] < self.tr_bv(children[1])[0]
        elif kind == z3.Z3_OP_SGEQ:
            res = self.tr_bv(children[0])[0] >= self.tr_bv(children[1])[0]
        elif kind == z3.Z3_OP_SGT:
            res = self.tr_bv(children[0])[0] > self.tr_bv(children[1])[0]
        else:
            raise _UnsupportedBVOp(f"unsupported Bool operator: {expr.decl().name()}")

        self._bool_cache[key] = res
        return res


def _check_via_qfnia_fallback(
    formulas: list[z3.ExprRef], timeout_ms: int
) -> tuple[z3.CheckSatResult, dict[str, dict[str, Any]] | None, str | None]:
    """Translate formulas into exact QF_NIA; re-check any SAT witness under raw QF_BV."""
    tr = _SignedBVToNIATranslator()
    try:
        nia_formulas = [tr.tr_bool(f) for f in formulas]
    except _UnsupportedBVOp as exc:
        return z3.unknown, None, f"unsupported_for_nia: {exc}"

    solver = z3.SolverFor("QF_NIA")
    solver.set("timeout", timeout_ms)
    solver.add(*tr.side_constraints, *nia_formulas)
    verdict = solver.check()
    if verdict == z3.unsat:
        return z3.unsat, None, None
    if verdict != z3.sat:
        return z3.unknown, None, solver.reason_unknown()

    model = solver.model()
    bv_verify = z3.SolverFor("QF_BV")
    bv_verify.set("timeout", timeout_ms)
    bv_verify.add(*formulas)
    counterexample: dict[str, dict[str, Any]] = {}
    for name, (bv_sym, int_sym, width) in sorted(tr.bv_vars.items()):
        ival = model.eval(int_sym, model_completion=True).as_long()
        bv_val = z3.BitVecVal(ival & ((1 << width) - 1), width)
        bv_verify.add(bv_sym == bv_val)
        if name.startswith("param_"):
            counterexample[name[len("param_") :]] = {
                "signed": ival,
                "hex": f"0x{ival & ((1 << width) - 1):0{width // 4}x}",
            }
    for name, (orig_sym, nia_sym) in sorted(tr.bool_vars.items()):
        bval = z3.is_true(model.eval(nia_sym, model_completion=True))
        bv_verify.add(orig_sym == z3.BoolVal(bval))
        if name.startswith("param_"):
            counterexample[name[len("param_") :]] = {"value": bval}

    if bv_verify.check() == z3.sat:
        return z3.sat, counterexample, None
    return z3.unknown, None, "QF_NIA model failed QF_BV re-check"


def _extract_counterexample(model: z3.ModelRef) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for decl in sorted(model.decls(), key=lambda d: d.name()):
        name = decl.name()
        if not name.startswith("param_"):
            continue
        val = model.eval(decl(), model_completion=True)
        param_name = name[len("param_") :]
        if z3.is_bv_value(val):
            out[param_name] = {
                "signed": val.as_signed_long(),
                "hex": f"0x{val.as_long():0{val.size() // 4}x}",
            }
        elif z3.is_bool(val):
            out[param_name] = {"value": z3.is_true(val)}
        else:
            out[param_name] = {"value": str(val)}
    return out


def _check_vc_formulas(
    formulas: list[z3.ExprRef], timeout_ms: int, declared_logic: str = "QF_BV"
) -> tuple[z3.CheckSatResult, dict[str, dict[str, Any]] | None, str, str | None]:
    """Run declared_logic directly when non-QF_BV; otherwise run QF_BV with exact QF_NIA fallback."""
    if declared_logic != "QF_BV":
        solver = z3.SolverFor(declared_logic)
        solver.set("timeout", timeout_ms)
        solver.add(*formulas)
        res = solver.check()
        if res == z3.unsat:
            return z3.unsat, None, declared_logic, None
        if res == z3.sat:
            return z3.sat, _extract_counterexample(solver.model()), declared_logic, None
        return z3.unknown, None, declared_logic, f"{declared_logic}: {solver.reason_unknown()}"

    primary_ms = min(timeout_ms, 1500) if timeout_ms > 2000 else timeout_ms
    solver = z3.SolverFor("QF_BV")
    solver.set("timeout", primary_ms)
    solver.add(*formulas)
    res = solver.check()
    if res == z3.unsat:
        return z3.unsat, None, "QF_BV", None
    if res == z3.sat:
        return z3.sat, _extract_counterexample(solver.model()), "QF_BV", None

    bv_reason = solver.reason_unknown()
    nia_res, nia_ce, nia_reason = _check_via_qfnia_fallback(formulas, timeout_ms)
    if nia_res in (z3.unsat, z3.sat):
        return nia_res, nia_ce, "QF_NIA", None

    if primary_ms < timeout_ms:
        retry = z3.SolverFor("QF_BV")
        retry.set("timeout", timeout_ms)
        retry.add(*formulas)
        retry_res = retry.check()
        if retry_res == z3.unsat:
            return z3.unsat, None, "QF_BV", None
        if retry_res == z3.sat:
            return z3.sat, _extract_counterexample(retry.model()), "QF_BV", None
        bv_reason = retry.reason_unknown()

    return z3.unknown, None, "QF_BV", f"QF_BV: {bv_reason}; QF_NIA: {nia_reason}"


def _split_decl_and_assert_sexps(lines: list[str]) -> tuple[list[str], bool]:
    """Extract non-assert top-level SMT-LIB2 commands (declarations/definitions) from lines.

    Returns (decl_commands, has_asserts). If parsing encounters unbalanced parens,
    returns (lines, False) so callers fall back safely to full script parsing.
    """
    text = "\n".join(lines)
    decls: list[str] = []
    has_asserts = False
    n = len(text)
    i = 0
    while i < n:
        while i < n and text[i] in " \t\r\n":
            i += 1
        if i >= n:
            break
        if text[i] == ";":
            nl = text.find("\n", i)
            i = n if nl < 0 else nl + 1
            continue
        if text[i] != "(":
            return lines, False
        start = i
        depth = 0
        in_str = False
        in_sym = False
        while i < n:
            ch = text[i]
            if in_str:
                if ch == '"':
                    if i + 1 < n and text[i + 1] == '"':
                        i += 2
                        continue
                    in_str = False
                i += 1
                continue
            if in_sym:
                if ch == "|":
                    in_sym = False
                i += 1
                continue
            if ch == ";":
                nl = text.find("\n", i)
                i = n if nl < 0 else nl + 1
                continue
            if ch == '"':
                in_str = True
                i += 1
                continue
            if ch == "|":
                in_sym = True
                i += 1
                continue
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    i += 1
                    break
            i += 1
        if depth != 0:
            return lines, False
        cmd = text[start:i]
        head = cmd[1:].lstrip()
        if head.startswith("assert") and (len(head) == 6 or head[6] in " \t\r\n("):
            has_asserts = True
        else:
            decls.append(cmd)
    return decls, has_asserts


def solve_smt2_text(text: str, timeout_ms: int = 15000, source: str = "<string>") -> dict[str, Any]:
    """Check every VC in an SMT-LIB2 document produced by `probatio-ire emit-smt`."""
    prelude_logic = extract_declared_logic(text)
    prelude, funcs = parse_smt2_units(text)
    func_results: list[dict[str, Any]] = []
    counts = {"PROVED": 0, "COUNTEREXAMPLE": 0, "UNVERIFIED": 0, "UNSUPPORTED": 0}

    for fn in funcs:
        if not fn.supported:
            counts["UNSUPPORTED"] += 1
            func_results.append(
                {
                    "name": fn.name,
                    "status": "UNSUPPORTED",
                    "supported": False,
                    "reasons": fn.reasons,
                    "vc_count": 0,
                    "results": [],
                }
            )
            continue

        vc_results: list[dict[str, Any]] = []
        fn_status = "PROVED"
        base_script = "\n".join([prelude, *fn.body_lines])

        # When a function has multiple VCs and base assertions, parse the shared
        # base assertions once and re-parse only declarations + each VC's assertions.
        cached_base_formulas: list[z3.ExprRef] | None = None
        decl_only_script: str | None = None
        if len(fn.vcs) > 1 and fn.body_lines:
            decl_cmds, has_asserts = _split_decl_and_assert_sexps(fn.body_lines)
            if has_asserts:
                try:
                    cached_base_formulas = list(z3.parse_smt2_string(base_script))
                    decl_only_script = "\n".join([prelude, *decl_cmds])
                except z3.Z3Exception:
                    cached_base_formulas = None
                    decl_only_script = None

        for vc in fn.vcs:
            try:
                if cached_base_formulas is not None and decl_only_script is not None:
                    vc_query = "\n".join([decl_only_script, *vc.assertions])
                    formulas = [*cached_base_formulas, *z3.parse_smt2_string(vc_query)]
                else:
                    query = "\n".join([base_script, *vc.assertions])
                    formulas = list(z3.parse_smt2_string(query))
                declared_logic = fn.logic or prelude_logic
                check_res, counterexample, logic, detail = _check_vc_formulas(
                    formulas, timeout_ms, declared_logic=declared_logic
                )
            except z3.Z3Exception as exc:
                vc_results.append(
                    {
                        "id": vc.id,
                        "kind": vc.kind,
                        "op": vc.op,
                        "location": vc.location,
                        "status": "UNVERIFIED",
                        "detail": str(exc).strip(),
                    }
                )
                if fn_status != "COUNTEREXAMPLE":
                    fn_status = "UNVERIFIED"
                continue

            if check_res == z3.unsat:
                vc_results.append(
                    {
                        "id": vc.id,
                        "kind": vc.kind,
                        "op": vc.op,
                        "location": vc.location,
                        "status": "PROVED",
                        "logic": logic,
                    }
                )
            elif check_res == z3.sat:
                fn_status = "COUNTEREXAMPLE"
                vc_results.append(
                    {
                        "id": vc.id,
                        "kind": vc.kind,
                        "op": vc.op,
                        "location": vc.location,
                        "status": "COUNTEREXAMPLE",
                        "logic": logic,
                        "counterexample": counterexample or {},
                    }
                )
            else:
                if fn_status != "COUNTEREXAMPLE":
                    fn_status = "UNVERIFIED"
                vc_results.append(
                    {
                        "id": vc.id,
                        "kind": vc.kind,
                        "op": vc.op,
                        "location": vc.location,
                        "status": "UNVERIFIED",
                        "logic": logic,
                        "detail": detail or "unknown",
                    }
                )

        counts[fn_status] += 1
        func_results.append(
            {
                "name": fn.name,
                "status": fn_status,
                "supported": True,
                "vc_count": len(fn.vcs),
                "results": vc_results,
            }
        )

    return {
        "source": source,
        "z3_version": z3.get_version_string(),
        "summary": counts,
        "functions": func_results,
    }


def _emit_smt_for_target(target: str, probatio_bin: str | None) -> str:
    repo_root = Path(__file__).resolve().parents[2]
    resolved_target = str(Path(target).resolve())
    if probatio_bin:
        cmd = [probatio_bin, "emit-smt", resolved_target]
    elif env_bin := os.environ.get("PROBATIO_IRE_BIN"):
        cmd = [env_bin, "emit-smt", resolved_target]
    else:
        cmd = ["go", "run", "./cmd/probatio-ire", "emit-smt", resolved_target]

    proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True, encoding="utf-8", check=False)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()
        raise RuntimeError(f"emit-smt failed (exit {proc.returncode}): {detail}")
    return proc.stdout


def _format_text(reports: list[dict[str, Any]]) -> str:
    lines: list[str] = []
    for rep in reports:
        s = rep["summary"]
        lines.append(
            f"{rep['source']} (z3 {rep['z3_version']}): "
            f"proved={s['PROVED']} counterexample={s['COUNTEREXAMPLE']} "
            f"unverified={s['UNVERIFIED']} unsupported={s['UNSUPPORTED']}"
        )
        for fn in rep["functions"]:
            if fn["status"] == "UNSUPPORTED":
                reasons = "; ".join(fn["reasons"])
                lines.append(f"  [UNSUPPORTED] {fn['name']}: {reasons}")
                continue
            lines.append(f"  [{fn['status']}] {fn['name']} ({fn['vc_count']} VC(s))")
            for vc in fn["results"]:
                if vc["status"] == "COUNTEREXAMPLE":
                    witness = ", ".join(
                        f"{k}={v.get('signed', v.get('value'))}" for k, v in vc["counterexample"].items()
                    )
                    lines.append(f"    - {vc['id']} [{vc['kind']} {vc['op']}] at {vc['location']}: {witness}")
                elif vc["status"] == "UNVERIFIED":
                    lines.append(
                        f"    - {vc['id']} [{vc['kind']} {vc['op']}] at {vc['location']}: {vc.get('detail', 'unknown')}"
                    )
    return "\n".join(lines)


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Discharge Probatio Ire SMT-LIB2 verification conditions using Python z3-solver."
    )
    parser.add_argument(
        "inputs",
        nargs="*",
        help="Path(s) to .smt2 files, directories containing .smt2 files, or '-' for stdin.",
    )
    parser.add_argument("--target", help="Probatio Ire file or project directory to pass to `probatio-ire emit-smt`.")
    parser.add_argument("--bin", dest="probatio_bin", help="Path to prebuilt probatio-ire binary.")
    parser.add_argument("--timeout-ms", type=int, default=15000, help="Per-VC Z3 timeout in ms (default: 15000).")
    parser.add_argument("--json", dest="as_json", action="store_true", help="Emit structured JSON output.")
    parser.add_argument("--strict", action="store_true", help="Exit nonzero if any function is UNSUPPORTED.")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    if not args.inputs and not args.target:
        print("error: specify at least one .smt2 path, '-', or --target <path>", file=sys.stderr)
        return 2

    reports: list[dict[str, Any]] = []
    try:
        if args.target:
            smt_text = _emit_smt_for_target(args.target, args.probatio_bin)
            reports.append(solve_smt2_text(smt_text, timeout_ms=args.timeout_ms, source=args.target))

        for raw_in in args.inputs:
            if raw_in == "-":
                reports.append(solve_smt2_text(sys.stdin.read(), timeout_ms=args.timeout_ms, source="<stdin>"))
                continue
            p = Path(raw_in)
            if p.is_dir():
                smt_files = sorted(p.glob("*.smt2"))
                if not smt_files:
                    raise RuntimeError(f"no .smt2 files found in directory: {p}")
                for sf in smt_files:
                    reports.append(
                        solve_smt2_text(sf.read_text(encoding="utf-8"), timeout_ms=args.timeout_ms, source=str(sf))
                    )
            elif p.is_file():
                reports.append(
                    solve_smt2_text(p.read_text(encoding="utf-8"), timeout_ms=args.timeout_ms, source=str(p))
                )
            else:
                raise RuntimeError(f"input path not found: {p}")
    except Exception as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if args.as_json:
        payload: Any = reports[0] if len(reports) == 1 else {"reports": reports}
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        print(_format_text(reports))

    failed = any(
        rep["summary"]["COUNTEREXAMPLE"] > 0
        or rep["summary"]["UNVERIFIED"] > 0
        or (args.strict and rep["summary"]["UNSUPPORTED"] > 0)
        for rep in reports
    )
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
