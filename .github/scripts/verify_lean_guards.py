#!/usr/bin/env python3
"""Lean 4 formal verification guards: forbidden syntax, standard 3 axioms, and isolated lake check."""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_RE = re.compile(
    r"\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\bpartial\s+def\b"
    r"|@\[\s*extern\b|@\[\s*implemented_by\b|\bLean\.ofReduceBool\b|\bLean\.trustCompiler\b"
    r"|^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*axiom\s"
    r"|\b(?:private|protected|noncomputable)\s+axiom\s",
    re.M,
)


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    block = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i : i + 2]
        if block > 0:
            if nxt == "/-":
                block += 1
                out.append("  ")
                i += 2
            elif nxt == "-/":
                block -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if text[i + 1] == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if nxt == "/-":
            block = 1
            out.append("  ")
            i += 2
        elif nxt == "--":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def load_core_roots(lean_dir: Path) -> list[str]:
    lakefile = lean_dir / "lakefile.toml"
    data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    for lib in data.get("lean_lib", []):
        if lib.get("name") == "ProbatioCore":
            roots = lib.get("roots", [])
            if not roots or not all(isinstance(r, str) for r in roots):
                raise RuntimeError(f"ProbatioCore roots in {lakefile} must be a non-empty list of strings")
            return list(roots)
    raise RuntimeError(f"[[lean_lib]] name = 'ProbatioCore' not found in {lakefile}")


def module_to_relpath(mod: str) -> Path:
    return Path(*mod.split(".")).with_suffix(".lean")


def check_forbidden_syntax(lean_dir: Path) -> None:
    print("[START] check forbidden Lean syntax", flush=True)
    errors: list[str] = []
    checked = 0
    for p in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        checked += 1
        raw = p.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        for m in FORBIDDEN_RE.finditer(cleaned):
            line = cleaned.count("\n", 0, m.start()) + 1
            errors.append(f"{p}:{line}: forbidden construct {m.group(0)!r}")
    if checked == 0:
        raise RuntimeError(f"no .lean files found under {lean_dir}")
    if errors:
        raise RuntimeError("\n".join(errors))
    print(f"SUCCESS: checked {checked} .lean file(s); no forbidden constructs found", flush=True)


def extract_public_theorems(path: Path) -> tuple[list[str], int]:
    src = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    scope_stack: list[tuple[str, str | None]] = []
    theorems: list[str] = []
    skipped_private = 0
    thm_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?P<vis>private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z0-9_.']+)\b"
    )
    for raw in src.splitlines():
        line = raw.strip()
        if not line:
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)$", line)
        if m_ns:
            scope_stack.append(("ns", m_ns.group(1)))
            continue
        if re.match(r"^(?:mutual|section)(?:\s|$)", line):
            scope_stack.append(("other", None))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?$", line)
        if m_end and scope_stack:
            end_name = m_end.group(1)
            kind, name = scope_stack[-1]
            if end_name is None or (kind == "ns" and name is not None and (name == end_name or name.endswith("." + end_name))):
                scope_stack.pop()
            continue
        m_thm = thm_re.match(line)
        if m_thm:
            if re.match(r"^(?:@\[[^\]]*\]\s*)*private\s+", line):
                skipped_private += 1
                continue
            ns_parts = [name for kind, name in scope_stack if kind == "ns" and name is not None]
            full = ".".join(ns_parts + [m_thm.group(2)])
            theorems.append(full)
    return theorems, skipped_private


def check_axioms(lean_dir: Path) -> None:
    print("[START] verify ProbatioCore modules use only standard 3 axioms", flush=True)
    roots = load_core_roots(lean_dir)
    deps_re = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.M)
    none_re = re.compile(r"^'([^']+)'\s+does not depend on any axioms", re.M)

    total = 0
    for mod in roots:
        p = lean_dir / module_to_relpath(mod)
        if not p.is_file():
            raise RuntimeError(f"ProbatioCore module file not found: {p}")
        theorems, skipped = extract_public_theorems(p)
        if not theorems:
            raise RuntimeError(f"no public theorems extracted from {p}")

        stdin = f"import {mod}\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=lean_dir,
            input=stdin,
            text=True,
            capture_output=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"lake env lean failed for {mod}:\n{proc.stdout}\n{proc.stderr}")

        out = proc.stdout + "\n" + proc.stderr
        parsed: dict[str, list[str]] = {}
        for m in deps_re.finditer(out):
            name = m.group(1).strip()
            body = m.group(2).strip()
            parsed[name] = [x.strip() for x in body.split(",") if x.strip()] if body else []
        for m in none_re.finditer(out):
            parsed[m.group(1).strip()] = []

        errors: list[str] = []
        for t in theorems:
            if t not in parsed:
                errors.append(f"{mod}: missing #print axioms output for {t}")
                continue
            bad = [ax for ax in parsed[t] if ax not in ALLOWED_AXIOMS]
            if bad:
                errors.append(f"{mod}: {t} uses disallowed axioms: {bad}")
        if errors:
            raise RuntimeError("\n".join(errors))

        total += len(theorems)
        print(f"OK: {mod}: verified {len(theorems)} public theorem(s) (skipped {skipped} private)", flush=True)

    print(f"SUCCESS: verified {total} theorem(s) across ProbatioCore modules use only standard 3 axioms", flush=True)


def run_lake_check(lean_dir: Path, *, paranoid: bool, work_dir: Path | None) -> None:
    mode = "paranoid" if paranoid else "standard"
    print(f"[START] isolated lake check ({mode}) on ProbatioCore", flush=True)
    roots = load_core_roots(lean_dir)

    cleanup_tmp = False
    if work_dir is None:
        runner_temp = os.environ.get("RUNNER_TEMP")
        if runner_temp:
            core_dir = Path(runner_temp) / f"probatio-lean-core-check-{mode}"
        else:
            core_dir = Path(tempfile.mkdtemp(prefix=f"probatio-lean-core-check-{mode}-"))
            cleanup_tmp = True
    else:
        core_dir = work_dir

    try:
        if core_dir.exists():
            shutil.rmtree(core_dir)
        core_dir.mkdir(parents=True, exist_ok=True)

        shutil.copy2(lean_dir / "lean-toolchain", core_dir / "lean-toolchain")
        shutil.copy2(lean_dir / "lake-manifest.json", core_dir / "lake-manifest.json")
        for mod in roots:
            rel = module_to_relpath(mod)
            dst = core_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(lean_dir / rel, dst)

        roots_toml = ", ".join(json.dumps(r) for r in roots)
        (core_dir / "lakefile.toml").write_text(
            'name = "probatio_core_check"\n'
            'defaultTargets = ["ProbatioCore"]\n\n'
            "[[lean_lib]]\n"
            'name = "ProbatioCore"\n'
            f"roots = [{roots_toml}]\n",
            encoding="utf-8",
        )

        subprocess.run(["lake", "build", "ProbatioCore"], cwd=core_dir, check=True)

        cmd = ["lake", "check", "--json"]
        if paranoid:
            cmd.insert(2, "--paranoid")
        proc = subprocess.run(cmd, cwd=core_dir, text=True, capture_output=True)
        if proc.stdout:
            print(proc.stdout, end="", flush=True)
        if proc.stderr:
            print(proc.stderr, end="", file=sys.stderr, flush=True)

        summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary_path:
            title = "lake check --paranoid (ProbatioCore)" if paranoid else "lake check (ProbatioCore)"
            with Path(summary_path).open("a", encoding="utf-8") as sf:
                sf.write(f"### {title}\n```json\n{proc.stdout.strip()}\n```\n")

        if proc.returncode != 0:
            raise RuntimeError(f"{' '.join(cmd)} exited with code {proc.returncode}")

        # Validate the JSON judgement explicitly so silent truncation cannot pass.
        json_start = proc.stdout.find("{")
        if json_start < 0:
            raise RuntimeError(f"Expected JSON output from {' '.join(cmd)}, got none")
        report = json.loads(proc.stdout[json_start:])
        if report.get("judgement") != "accepted":
            raise RuntimeError(f"Expected judgement='accepted', got {report.get('judgement')!r}")

        print(f"SUCCESS: isolated lake check ({mode}) accepted ProbatioCore", flush=True)
    finally:
        if cleanup_tmp and core_dir.exists():
            shutil.rmtree(core_dir, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Lean 4 verification guards.")
    parser.add_argument("--lean-dir", type=Path, default=Path("formal/lean"))
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("syntax", help="Check all Lean files for forbidden constructs")
    sub.add_parser("axioms", help="Verify ProbatioCore theorems use only standard 3 axioms")
    lc = sub.add_parser("lake-check", help="Run isolated lake check on ProbatioCore")
    lc.add_argument("--paranoid", action="store_true", help="Enable --paranoid multi-kernel verification")
    lc.add_argument("--work-dir", type=Path, default=None, help="Override isolated build directory")
    args = parser.parse_args()

    lean_dir = args.lean_dir.resolve()
    try:
        if args.command == "syntax":
            check_forbidden_syntax(lean_dir)
        elif args.command == "axioms":
            check_axioms(lean_dir)
        elif args.command == "lake-check":
            run_lake_check(lean_dir, paranoid=args.paranoid, work_dir=args.work_dir)
    except Exception as exc:
        print(f"FAILURE: {exc}", file=sys.stderr, flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
