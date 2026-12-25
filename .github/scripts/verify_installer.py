#!/usr/bin/env python3
"""Cross-platform verification for release-manifest.txt and install.sh / install.ps1."""

from __future__ import annotations

import argparse
import functools
import hashlib
import http.server
import os
import platform
import re
import shutil
import socketserver
import subprocess
import sys
import tarfile
import tempfile
import threading
import zipfile
from pathlib import Path


UNSAFE_PATH_RE = re.compile(r"(^/|\\|[\x00-\x1f\x7f]|^[A-Za-z]:)")


def is_windows() -> bool:
    return platform.system() == "Windows"


def is_unsafe_relpath(p: str) -> bool:
    if UNSAFE_PATH_RE.search(p):
        return True
    parts = p.split("/")
    return ".." in parts


def validate_release_manifest(repo_root: Path) -> None:
    print("[START] validate release-manifest.txt", flush=True)
    manifest = repo_root / "release-manifest.txt"
    if not manifest.is_file():
        raise RuntimeError(f"{manifest} not found")

    seen_dest: set[str] = set()
    bin_count = 0

    for line_no, raw_line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), start=1):
        line = raw_line.rstrip("\r").lstrip()
        if not line or line.startswith("#"):
            continue
        fields = line.split()
        if len(fields) > 3:
            raise RuntimeError(f"Too many fields at release-manifest.txt:{line_no}: {line}")
        if len(fields) < 2:
            raise RuntimeError(f"Missing fields at release-manifest.txt:{line_no}: {line}")

        kind = fields[0]
        src = fields[1]
        dest = fields[2] if len(fields) == 3 else ""

        if is_unsafe_relpath(src):
            raise RuntimeError(f"Unsafe src at release-manifest.txt:{line_no}: {src}")

        norm_src = src[2:] if src.startswith("./") else src
        if not dest:
            if kind == "bin":
                dest = f"bin/{Path(norm_src).name}"
            else:
                dest = norm_src

        if is_unsafe_relpath(dest):
            raise RuntimeError(f"Unsafe dest at release-manifest.txt:{line_no}: {dest}")
        norm_dest = dest[2:] if dest.startswith("./") else dest

        src_path = repo_root / norm_src
        if kind == "bin":
            if not src_path.is_dir():
                raise RuntimeError(f"Missing bin dir: {src}")
            bin_count += 1
        elif kind == "file":
            if not src_path.is_file():
                raise RuntimeError(f"Missing file: {src}")
        elif kind == "dir":
            if not src_path.is_dir():
                raise RuntimeError(f"Missing dir: {src}")
        else:
            raise RuntimeError(f"Unknown kind '{kind}' at release-manifest.txt:{line_no}")

        if norm_dest in seen_dest:
            raise RuntimeError(f"Duplicate dest: {norm_dest}")
        seen_dest.add(norm_dest)

    if bin_count < 1:
        raise RuntimeError("No bin entries in release-manifest.txt")
    print(f"SUCCESS: release-manifest.txt validated ({len(seen_dest)} entries, {bin_count} bin)", flush=True)


def verify_unix_installer(repo_root: Path) -> None:
    print("[START] verify install.sh syntax and mock install/uninstall flow", flush=True)
    subprocess.run(["sh", "-n", "install.sh"], cwd=repo_root, check=True)
    if shutil.which("shellcheck"):
        subprocess.run(["shellcheck", "-s", "sh", "install.sh"], cwd=repo_root, check=True)

    os_name = "darwin" if platform.system().lower() == "darwin" else "linux"
    arch = "arm64" if platform.machine().lower() in ("aarch64", "arm64") else "amd64"

    with tempfile.TemporaryDirectory() as tmp_str:
        tmp = Path(tmp_str)
        srv_root = tmp / "srv"
        tag_new = "v9.9.9"
        tag_old = "v0.1.0"

        def make_tar(tag: str, flat: bool) -> str:
            out_dir = srv_root / tag
            out_dir.mkdir(parents=True, exist_ok=True)
            stage = tmp / f"stage-{tag}"
            stage.mkdir()
            target_bin = stage if flat else (stage / "bin")
            target_bin.mkdir(parents=True, exist_ok=True)
            for name in ("probatio-ire", "probatio-apply", "probatio-verify"):
                f = target_bin / name
                f.write_text(f"#!/bin/sh\necho {name}-{tag}\n", encoding="utf-8")
                f.chmod(0o755)
            (stage / "LICENSE.MIT").write_text("MIT", encoding="utf-8")
            (stage / "README.md").write_text("README", encoding="utf-8")
            arc_name = f"probatio-ire-{tag}-{os_name}-{arch}.tar.gz"
            arc_path = out_dir / arc_name
            with tarfile.open(arc_path, "w:gz") as tf:
                tf.add(stage, arcname=".")
            digest = hashlib.sha256(arc_path.read_bytes()).hexdigest()
            (out_dir / "checksums.txt").write_text(f"{digest}  {arc_name}\n", encoding="utf-8")
            return arc_name

        make_tar(tag_new, flat=False)
        make_tar(tag_old, flat=True)

        handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=str(srv_root))
        with socketserver.TCPServer(("127.0.0.1", 0), handler) as httpd:
            port = httpd.server_address[1]
            t = threading.Thread(target=httpd.serve_forever, daemon=True)
            t.start()
            try:
                fake_home = tmp / "home"
                fake_home.mkdir()
                install_dir = fake_home / ".probatio" / "probatio-ire"
                env = os.environ.copy()
                env["HOME"] = str(fake_home)
                env["SHELL"] = "/bin/bash"
                env["PROBATIO_IRE_HOME"] = str(install_dir)
                env["PROBATIO_IRE_DOWNLOAD_BASE"] = f"http://127.0.0.1:{port}"

                def run_sh(*args: str, custom_env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
                    return subprocess.run(
                        ["sh", str(repo_root / "install.sh"), *args],
                        env=custom_env or env,
                        capture_output=True,
                        text=True,
                    )

                # 1. New layout install + PATH update (no duplicate on re-run)
                r = run_sh("--version", tag_new)
                assert r.returncode == 0, r.stderr + r.stdout
                assert (install_dir / "bin" / "probatio-ire").is_file()
                assert (install_dir / "LICENSE.MIT").is_file()
                assert (install_dir / ".probatio-ire-installed").is_file()
                bashrc = fake_home / ".bashrc"
                assert bashrc.read_text(encoding="utf-8").count("# >>> probatio-ire >>>") == 1

                # 2. Legacy flat layout + overwrite update
                r = run_sh("--version", tag_old)
                assert r.returncode == 0, r.stderr + r.stdout
                assert (install_dir / "bin" / "probatio-ire").is_file()
                assert "legacy-flat" in (install_dir / ".probatio-ire-installed").read_text(encoding="utf-8")
                assert bashrc.read_text(encoding="utf-8").count("# >>> probatio-ire >>>") == 1

                # 3. Checksum mismatch must fail and preserve existing install
                bad_dir = srv_root / "v9.9.8"
                shutil.copytree(srv_root / tag_new, bad_dir)
                old_arc = bad_dir / f"probatio-ire-{tag_new}-{os_name}-{arch}.tar.gz"
                new_arc = bad_dir / f"probatio-ire-v9.9.8-{os_name}-{arch}.tar.gz"
                old_arc.rename(new_arc)
                (bad_dir / "checksums.txt").write_text(f"{'0' * 64}  {new_arc.name}\n", encoding="utf-8")
                r = run_sh("--version", "v9.9.8")
                assert r.returncode != 0, "Expected checksum mismatch failure"
                assert (install_dir / "bin" / "probatio-ire").is_file()
                assert "v0.1.0" in (install_dir / ".probatio-ire-installed").read_text(encoding="utf-8")

                # 4. --no-modify-path must not touch profile
                env_no_path = env.copy()
                alt_home = tmp / "home2"
                alt_home.mkdir()
                env_no_path["HOME"] = str(alt_home)
                env_no_path["PROBATIO_IRE_HOME"] = str(alt_home / ".probatio" / "probatio-ire")
                r = run_sh("--version", tag_new, "--no-modify-path", custom_env=env_no_path)
                assert r.returncode == 0, r.stderr + r.stdout
                assert not (alt_home / ".bashrc").exists()

                # 5. Uninstall removes install dir and PATH block
                r = run_sh("--uninstall")
                assert r.returncode == 0, r.stderr + r.stdout
                assert not install_dir.exists()
                assert "# >>> probatio-ire >>>" not in bashrc.read_text(encoding="utf-8")

                # 6. Safety guard rejects directory without marker
                unsafe_dir = tmp / "unsafe"
                unsafe_dir.mkdir()
                env_unsafe = env.copy()
                env_unsafe["PROBATIO_IRE_HOME"] = str(unsafe_dir)
                r = run_sh("--uninstall", custom_env=env_unsafe)
                assert r.returncode != 0, "Expected safety guard refusal"
                assert unsafe_dir.exists()
            finally:
                httpd.shutdown()

    print("SUCCESS: install.sh mock smoke checks passed", flush=True)


def verify_windows_installer(repo_root: Path) -> None:
    print("[START] verify install.ps1 / playground/build.ps1 syntax and mock install/uninstall flow", flush=True)
    parse_cmd = (
        "$ErrorActionPreference='Stop';"
        "foreach ($psScript in @('install.ps1','playground/build.ps1')) {"
        "  $tokens=$null; $errors=$null;"
        "  [void][System.Management.Automation.Language.Parser]::ParseFile((Resolve-Path $psScript), [ref]$tokens, [ref]$errors);"
        "  if ($errors.Count -gt 0) { $errors | ForEach-Object { Write-Error \"${psScript}: $($_.Message)\" }; exit 1 }"
        "}"
    )
    subprocess.run(["pwsh", "-NoProfile", "-Command", parse_cmd], cwd=repo_root, check=True)

    arch = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "amd64"
    with tempfile.TemporaryDirectory() as tmp_str:
        tmp = Path(tmp_str)
        srv_root = tmp / "srv"
        tag_new = "v9.9.9"
        tag_old = "v0.1.0"

        def make_zip(tag: str, flat: bool) -> str:
            out_dir = srv_root / tag
            out_dir.mkdir(parents=True, exist_ok=True)
            stage = tmp / f"stage-{tag}"
            target_bin = stage if flat else (stage / "bin")
            target_bin.mkdir(parents=True, exist_ok=True)
            for name in ("probatio-ire.exe", "probatio-apply.exe", "probatio-verify.exe"):
                (target_bin / name).write_bytes(b"fake-exe")
            (stage / "LICENSE.MIT").write_text("MIT", encoding="utf-8")
            (stage / "README.md").write_text("README", encoding="utf-8")
            arc_name = f"probatio-ire-{tag}-windows-{arch}.zip"
            arc_path = out_dir / arc_name
            with zipfile.ZipFile(arc_path, "w", zipfile.ZIP_DEFLATED) as zf:
                for p in stage.rglob("*"):
                    if p.is_file():
                        zf.write(p, p.relative_to(stage).as_posix())
            digest = hashlib.sha256(arc_path.read_bytes()).hexdigest()
            (out_dir / "checksums.txt").write_text(f"{digest}  {arc_name}\n", encoding="utf-8")
            return arc_name

        make_zip(tag_new, flat=False)
        make_zip(tag_old, flat=True)

        handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=str(srv_root))
        with socketserver.TCPServer(("127.0.0.1", 0), handler) as httpd:
            port = httpd.server_address[1]
            t = threading.Thread(target=httpd.serve_forever, daemon=True)
            t.start()
            try:
                fake_home = tmp / "home"
                fake_home.mkdir()
                install_dir = fake_home / ".probatio" / "probatio-ire"
                env = os.environ.copy()
                env["HOME"] = str(fake_home)
                env["USERPROFILE"] = str(fake_home)
                env["PROBATIO_IRE_HOME"] = str(install_dir)
                env["PROBATIO_IRE_DOWNLOAD_BASE"] = f"http://127.0.0.1:{port}"

                def run_ps(*args: str, custom_env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
                    return subprocess.run(
                        ["pwsh", "-NoProfile", "-File", str(repo_root / "install.ps1"), *args],
                        env=custom_env or env,
                        capture_output=True,
                        text=True,
                    )

                r = run_ps("-Version", tag_new, "-NoModifyPath")
                assert r.returncode == 0, r.stderr + r.stdout
                assert (install_dir / "bin" / "probatio-ire.exe").is_file()
                assert (install_dir / "LICENSE.MIT").is_file()
                assert (install_dir / ".probatio-ire-installed").is_file()

                r = run_ps("-Version", tag_old, "-NoModifyPath")
                assert r.returncode == 0, r.stderr + r.stdout
                assert (install_dir / "bin" / "probatio-ire.exe").is_file()
                assert "legacy-flat" in (install_dir / ".probatio-ire-installed").read_text(encoding="utf-8")

                bad_dir = srv_root / "v9.9.8"
                shutil.copytree(srv_root / tag_new, bad_dir)
                old_arc = bad_dir / f"probatio-ire-{tag_new}-windows-{arch}.zip"
                new_arc = bad_dir / f"probatio-ire-v9.9.8-windows-{arch}.zip"
                old_arc.rename(new_arc)
                (bad_dir / "checksums.txt").write_text(f"{'0' * 64}  {new_arc.name}\n", encoding="utf-8")
                r = run_ps("-Version", "v9.9.8", "-NoModifyPath")
                assert r.returncode != 0, "Expected checksum mismatch failure"
                assert "v0.1.0" in (install_dir / ".probatio-ire-installed").read_text(encoding="utf-8")

                r = run_ps("-Uninstall", "-NoModifyPath")
                assert r.returncode == 0, r.stderr + r.stdout
                assert not install_dir.exists()

                unsafe_dir = tmp / "unsafe"
                unsafe_dir.mkdir()
                env_unsafe = env.copy()
                env_unsafe["PROBATIO_IRE_HOME"] = str(unsafe_dir)
                r = run_ps("-Uninstall", "-NoModifyPath", custom_env=env_unsafe)
                assert r.returncode != 0, "Expected safety guard refusal"
                assert unsafe_dir.exists()
            finally:
                httpd.shutdown()

    print("SUCCESS: install.ps1 mock smoke checks passed", flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify release-manifest.txt and platform installer.")
    parser.add_argument("--manifest-only", action="store_true", help="Only validate release-manifest.txt")
    args = parser.parse_args()

    repo_root = Path.cwd().resolve()
    try:
        validate_release_manifest(repo_root)
        if not args.manifest_only:
            if is_windows():
                verify_windows_installer(repo_root)
            else:
                verify_unix_installer(repo_root)
    except Exception as exc:
        print(f"FAILURE: {exc}", file=sys.stderr, flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
