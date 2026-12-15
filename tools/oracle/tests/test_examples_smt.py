from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

import solve_smt

MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1


def _run_emit_smt(probatio_bin: str, target: Path, out_dir: Path | None = None) -> str:
    cmd = [probatio_bin, "emit-smt"]
    if out_dir is not None:
        cmd.extend(["--out-dir", str(out_dir)])
    cmd.append(str(target))
    proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", check=False)
    assert proc.returncode == 0, f"emit-smt failed for {target}: {proc.stderr or proc.stdout}"
    return proc.stdout


@pytest.mark.parametrize(
    "example_rel",
    [
        "examples/formal_stdlib",
        "examples/release_gate",
        "examples/theme_app",
        "examples/dogfood_baseline",
    ],
)
def test_examples_emit_smt_have_no_counterexamples(probatio_bin: str, repo_root: Path, example_rel: str) -> None:
    target = repo_root / example_rel
    smt_text = _run_emit_smt(probatio_bin, target)
    report = solve_smt.solve_smt2_text(smt_text, source=example_rel)
    assert report["summary"]["COUNTEREXAMPLE"] == 0, f"unexpected counterexample: {report}"
    assert report["summary"]["UNVERIFIED"] == 0, f"unexpected unverified VC: {report}"
    if example_rel == "examples/formal_stdlib":
        by_name = {fn["name"]: fn for fn in report["functions"]}
        assert "safeTotalPercent" in by_name
        assert by_name["safeTotalPercent"]["status"] == "PROVED"
        assert by_name["safeTotalPercent"]["vc_count"] >= 1


def test_emit_smt_out_dir_and_cli_exit_codes(
    probatio_bin: str, repo_root: Path, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    out_dir = tmp_path / "smt_out"
    _run_emit_smt(probatio_bin, repo_root / "examples/formal_stdlib", out_dir=out_dir)
    rc = solve_smt.main([str(out_dir), "--json", "--strict"])
    captured = capsys.readouterr()
    assert rc == 0, captured.err or captured.out
    payload = json.loads(captured.out)
    assert payload["summary"]["PROVED"] >= 1

    # release_gate contains string/Result functions, so --strict must fail while default succeeds.
    rg_target = str(repo_root / "examples/release_gate")
    rc_default = solve_smt.main(["--bin", probatio_bin, "--target", rg_target])
    _ = capsys.readouterr()
    assert rc_default == 0

    rc_strict = solve_smt.main(["--bin", probatio_bin, "--target", rg_target, "--strict"])
    _ = capsys.readouterr()
    assert rc_strict == 1


def test_solver_reports_real_verified_counterexamples(
    probatio_bin: str, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    src = """
type NonNeg = int where 0..9223372036854775807
type AnySmall = int where -2..2
type NearMin = int where -9223372036854775808..-9223372036854775807

fn badAdd(a: NonNeg, b: NonNeg) -> int {
  return a + b
}

fn badDivZero(a: AnySmall, b: AnySmall) -> int {
  return a / b
}

fn badDivMin(a: NearMin, b: AnySmall) -> int {
  return a / b
}

fn badNegMin(a: NearMin) -> int {
  return -a
}

entry flow main() -> Unit {
  let _ = badAdd(1, 2)
}
"""
    ire_file = tmp_path / "unsafe.ire"
    ire_file.write_text(src, encoding="utf-8")

    smt_text = _run_emit_smt(probatio_bin, ire_file)
    report = solve_smt.solve_smt2_text(smt_text, source=str(ire_file))
    by_name = {fn["name"]: fn for fn in report["functions"]}

    # Verify each counterexample genuinely fails in arbitrary-precision Python arithmetic.
    w_add = by_name["badAdd"]["results"][0]["counterexample"]
    assert by_name["badAdd"]["status"] == "COUNTEREXAMPLE"
    assert w_add["a"]["signed"] + w_add["b"]["signed"] > MAX_I64

    w_div0 = by_name["badDivZero"]["results"][0]["counterexample"]
    assert by_name["badDivZero"]["status"] == "COUNTEREXAMPLE"
    assert w_div0["b"]["signed"] == 0

    w_divmin = by_name["badDivMin"]["results"][0]["counterexample"]
    assert by_name["badDivMin"]["status"] == "COUNTEREXAMPLE"
    a_val, b_val = w_divmin["a"]["signed"], w_divmin["b"]["signed"]
    assert b_val == 0 or (a_val == MIN_I64 and b_val == -1)

    w_neg = by_name["badNegMin"]["results"][0]["counterexample"]
    assert by_name["badNegMin"]["status"] == "COUNTEREXAMPLE"
    assert -w_neg["a"]["signed"] > MAX_I64

    # CLI must exit 1 on counterexamples.
    rc = solve_smt.main(["--bin", probatio_bin, "--target", str(ire_file), "--json"])
    out = capsys.readouterr().out
    assert rc == 1
    assert json.loads(out)["summary"]["COUNTEREXAMPLE"] == 4
