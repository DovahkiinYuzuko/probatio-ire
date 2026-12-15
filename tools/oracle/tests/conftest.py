from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

ORACLE_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = ORACLE_DIR.parent.parent

if str(ORACLE_DIR) not in sys.path:
    sys.path.insert(0, str(ORACLE_DIR))


def get_oracle_examples(default: int = 20) -> int:
    raw = os.environ.get("PROBATIO_ORACLE_EXAMPLES", "").strip()
    if not raw:
        return default
    value = int(raw)
    if value < 1:
        raise ValueError("PROBATIO_ORACLE_EXAMPLES must be >= 1")
    return value


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return REPO_ROOT


@pytest.fixture(scope="session")
def probatio_bin(tmp_path_factory: pytest.TempPathFactory) -> str:
    if env_bin := os.environ.get("PROBATIO_IRE_BIN", "").strip():
        p = Path(env_bin)
        if not p.is_file():
            pytest.fail(f"PROBATIO_IRE_BIN does not exist: {p}")
        return str(p)

    out_dir = tmp_path_factory.mktemp("probatio-bin")
    exe = "probatio-ire.exe" if os.name == "nt" else "probatio-ire"
    bin_path = out_dir / exe
    proc = subprocess.run(
        ["go", "build", "-o", str(bin_path), "./cmd/probatio-ire"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        pytest.fail(f"failed to build probatio-ire: {proc.stderr or proc.stdout}")
    return str(bin_path)
