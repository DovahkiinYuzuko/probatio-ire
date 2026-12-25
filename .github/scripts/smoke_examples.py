#!/usr/bin/env python3
"""Cross-platform CI smoke checks for probatio-ire examples, playground, and Z3 prove."""

from __future__ import annotations

import argparse
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path

ALL_EXAMPLES = [
    "examples/theme_app",
    "examples/release_gate",
    "examples/dogfood_baseline",
    "examples/formal_stdlib",
    "examples/pure_ledger",
    "examples/dungeon_escape",
    "examples/agent_gate",
    "examples/battle_core",
]

WASM_SPECS = [
    ("examples/pure_ledger", "pure_ledger", "ProbatioLedger"),
    ("examples/dungeon_escape", "dungeon_escape", "ProbatioDungeon"),
    ("examples/agent_gate", "agent_gate", "ProbatioAgentGate"),
]

Z3_PASS_EXAMPLES = [
    "examples/dogfood_baseline",
    "examples/formal_stdlib",
    "examples/pure_ledger",
    "examples/dungeon_escape",
    "examples/agent_gate",
    "examples/battle_core",
]

Z3_PASS_OR_UNVERIFIED_EXAMPLES = [
    "examples/theme_app",
    "examples/release_gate",
]


def is_windows() -> bool:
    return platform.system() == "Windows"


def bin_path(bin_dir: Path, name: str) -> Path:
    suffix = ".exe" if is_windows() else ""
    p = (bin_dir / f"{name}{suffix}").resolve()
    if not p.is_file():
        raise FileNotFoundError(f"Expected built binary not found: {p}")
    return p


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    allowed_codes: tuple[int, ...] = (0,),
    stdout_file: Path | None = None,
) -> int:
    print(f"[RUN] {' '.join(cmd)}" + (f" (cwd={cwd})" if cwd else ""), flush=True)
    if stdout_file is not None:
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=None)
        if proc.returncode not in allowed_codes:
            raise RuntimeError(
                f"Command failed with exit code {proc.returncode} (allowed={allowed_codes}): {' '.join(cmd)}"
            )
        stdout_file.parent.mkdir(parents=True, exist_ok=True)
        stdout_file.write_bytes(proc.stdout)
        return proc.returncode

    proc = subprocess.run(cmd, cwd=cwd, env=env)
    if proc.returncode not in allowed_codes:
        raise RuntimeError(
            f"Command failed with exit code {proc.returncode} (allowed={allowed_codes}): {' '.join(cmd)}"
        )
    return proc.returncode


def run_smoke(repo_root: Path, bin_dir: Path, smoke_dir: Path) -> None:
    print("[START] example smoke checks", flush=True)
    smoke_dir.mkdir(parents=True, exist_ok=True)

    ire = str(bin_path(bin_dir, "probatio-ire"))
    apply_bin = str(bin_path(bin_dir, "probatio-apply"))
    verify = str(bin_path(bin_dir, "probatio-verify"))

    for ex in ALL_EXAMPLES:
        run_cmd([ire, "check", ex], cwd=repo_root)
        run_cmd([ire, "prove", ex], cwd=repo_root)

    pure_lib = smoke_dir / "pure_lib"
    pure_manifest = smoke_dir / "pure_manifest.json"
    run_cmd(
        [
            ire,
            "emit-go",
            "--target",
            "lib",
            "--package",
            "pureledger",
            "--module",
            "example.com/pureledger",
            "--out-dir",
            str(pure_lib),
            "examples/pure_ledger",
        ],
        cwd=repo_root,
    )
    run_cmd([ire, "manifest", "--format", "json", "examples/pure_ledger"], cwd=repo_root, stdout_file=pure_manifest)
    run_cmd([verify, "--json", str(pure_lib), str(pure_manifest)], cwd=repo_root)

    battle_app = smoke_dir / "battle_core_app"
    battle_lib = battle_app / "gen" / "battlecore"
    battle_manifest = smoke_dir / "battle_manifest.json"
    battle_app.mkdir(parents=True, exist_ok=True)
    for fname in ("go.mod", "main.go", "save.json"):
        shutil.copy2(repo_root / "examples" / "battle_core" / fname, battle_app / fname)
    run_cmd(
        [
            ire,
            "emit-go",
            "--target",
            "lib",
            "--package",
            "battlecore",
            "--module",
            "example.com/battlecore",
            "--out-dir",
            str(battle_lib),
            "examples/battle_core",
        ],
        cwd=repo_root,
    )
    run_cmd([ire, "manifest", "--format", "json", "examples/battle_core"], cwd=repo_root, stdout_file=battle_manifest)
    run_cmd([verify, "--json", str(battle_lib), str(battle_manifest)], cwd=repo_root)
    run_cmd(["go", "run", "."], cwd=battle_app)

    for ex_dir, slug, js_ns in WASM_SPECS:
        w_dir = smoke_dir / f"{slug}_wasm"
        m_path = smoke_dir / f"{slug}_manifest.json"
        run_cmd(
            [ire, "emit-go", "--target", "wasm", "--js-namespace", js_ns, "--out-dir", str(w_dir), ex_dir],
            cwd=repo_root,
        )
        run_cmd([ire, "manifest", "--format", "json", ex_dir], cwd=repo_root, stdout_file=m_path)
        run_cmd([verify, "--json", str(w_dir), str(m_path)], cwd=repo_root)

    pg_out = smoke_dir / "playground_wasm"
    if is_windows():
        run_cmd(
            [
                "pwsh",
                "-NoProfile",
                "-File",
                str(repo_root / "playground" / "build.ps1"),
                "-OutDir",
                str(pg_out),
                "-ProbatioIreBin",
                ire,
            ],
            cwd=repo_root,
        )
    else:
        env = os.environ.copy()
        env["PROBATIO_IRE_BIN"] = ire
        run_cmd(["sh", "./playground/build.sh", str(pg_out)], cwd=repo_root, env=env)
        run_cmd(["sh", "-n", "playground/build.sh"], cwd=repo_root)

    rg_dir = repo_root / "examples" / "release_gate"
    rg_mod = smoke_dir / "rg_mod"
    rg_manifest = smoke_dir / "rg_manifest.json"
    rg_policy = smoke_dir / "rg_policy.json"
    purity_lock = smoke_dir / "purity.lock.json"
    plan_json = smoke_dir / "plan.json"
    trace_json = smoke_dir / "trace.json"

    run_cmd([ire, "validate", "."], cwd=rg_dir)
    run_cmd([ire, "emit-go", "examples/release_gate", "--out-dir", str(rg_mod)], cwd=repo_root)
    run_cmd([ire, "manifest", "--format", "json", "examples/release_gate"], cwd=repo_root, stdout_file=rg_manifest)
    run_cmd([ire, "manifest", "--format", "policy", "examples/release_gate"], cwd=repo_root, stdout_file=rg_policy)
    run_cmd([ire, "scan-purity", "--out", str(purity_lock)], cwd=repo_root)
    run_cmd([verify, "--json", str(rg_mod), str(rg_manifest)], cwd=repo_root, allowed_codes=(0, 2))
    run_cmd(
        [ire, "plan", "--plan-out", str(plan_json), "--trace-lock", str(trace_json), ".", "--", "release", "1.5.0", "ci", "REL-1"],
        cwd=rg_dir,
    )
    run_cmd([ire, "trace-check", str(trace_json), "examples/release_gate"], cwd=repo_root)
    run_cmd(
        [apply_bin, "--dir", "examples/release_gate", "--policy", str(rg_policy), "--check-only", "--json", str(plan_json)],
        cwd=repo_root,
    )
    print("SUCCESS: example smoke checks passed", flush=True)


def run_z3_prove(repo_root: Path, bin_dir: Path) -> None:
    print("[START] example prove smoke checks with Z3", flush=True)
    ire = str(bin_path(bin_dir, "probatio-ire"))
    for ex in Z3_PASS_EXAMPLES:
        print(f"=== prove --solver z3 {ex} (expect PASS=0) ===", flush=True)
        run_cmd([ire, "prove", "--solver", "z3", ex], cwd=repo_root, allowed_codes=(0,))
    for ex in Z3_PASS_OR_UNVERIFIED_EXAMPLES:
        print(f"=== prove --solver z3 {ex} (expect PASS=0 or UNVERIFIED=2) ===", flush=True)
        run_cmd([ire, "prove", "--solver", "z3", ex], cwd=repo_root, allowed_codes=(0, 2))
    print("SUCCESS: Z3 prove smoke checks passed", flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Run probatio-ire CI smoke checks.")
    parser.add_argument("--bin-dir", required=True, type=Path, help="Directory containing built CLI binaries")
    parser.add_argument("--smoke-dir", type=Path, help="Scratch directory for smoke outputs (required for --mode smoke)")
    parser.add_argument("--mode", choices=("smoke", "z3-prove"), default="smoke")
    args = parser.parse_args()

    repo_root = Path.cwd().resolve()
    try:
        if args.mode == "smoke":
            if args.smoke_dir is None:
                parser.error("--smoke-dir is required when --mode smoke")
            run_smoke(repo_root, args.bin_dir, args.smoke_dir.resolve())
        else:
            run_z3_prove(repo_root, args.bin_dir)
    except Exception as exc:
        print(f"FAILURE: {exc}", file=sys.stderr, flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
