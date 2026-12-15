from __future__ import annotations

import json
import subprocess
import tempfile
from pathlib import Path
from typing import Any

import pytest
from conftest import get_oracle_examples
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1
ALLOWED_MODES = {"fast", "safe"}

SCHEMA_IRE = f"""
type Mode = "fast" | "safe"
type Count = int where {MIN_I64}..{MAX_I64}
type Tag = string where nonempty, len(1..8)

schema Sample @ "sample.json" {{
  mode: Mode
  count: Count
  tag: Tag
  note: string?
}}

entry flow main() -> Unit {{ }}
"""


class _DuplicateOrFloatError(ValueError):
    pass


def _reject_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise _DuplicateOrFloatError(f"duplicate key: {k!r}")
        obj[k] = v
    return obj


def _reject_float(raw: str) -> Any:
    raise _DuplicateOrFloatError(f"non-integer number: {raw}")


def _reject_constant(raw: str) -> Any:
    raise _DuplicateOrFloatError(f"non-JSON constant: {raw}")


def independent_validate_sample(raw: bytes) -> bool:
    """Independent RFC 8259 + schema oracle for Sample JSON documents."""
    if raw.startswith(b"\xef\xbb\xbf"):
        return False
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return False
    try:
        # Enforce strict RFC 8259: no control chars, no NaN/Inf, no duplicate keys, no floats/exponents.
        parsed = json.loads(
            text,
            strict=True,
            object_pairs_hook=_reject_dup_pairs,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
        )
    except ValueError:
        return False

    if not isinstance(parsed, dict):
        return False
    allowed_keys = {"mode", "count", "tag", "note"}
    if not {"mode", "count", "tag"}.issubset(parsed.keys()):
        return False
    if not set(parsed.keys()).issubset(allowed_keys):
        return False

    # Reject UTF-16 lone surrogates produced by \uD800..\uDFFF escapes.
    def _has_surrogate(s: str) -> bool:
        return any(0xD800 <= ord(ch) <= 0xDFFF for ch in s)

    mode = parsed["mode"]
    if not isinstance(mode, str) or mode not in ALLOWED_MODES:
        return False
    count = parsed["count"]
    if type(count) is not int or not (MIN_I64 <= count <= MAX_I64):
        return False
    tag = parsed["tag"]
    if not isinstance(tag, str) or _has_surrogate(tag) or not (1 <= len(tag) <= 8):
        return False
    if "note" in parsed and parsed["note"] is not None:
        note = parsed["note"]
        if not isinstance(note, str) or _has_surrogate(note):
            return False
    return True


@pytest.fixture(scope="module")
def sample_schema_dir(tmp_path_factory: pytest.TempPathFactory) -> Path:
    d = tmp_path_factory.mktemp("json-oracle-schema")
    (d / "main.ire").write_text(SCHEMA_IRE, encoding="utf-8")
    return d


def _run_probatio_validate(probatio_bin: str, schema_dir: Path, raw: bytes) -> bool:
    with tempfile.TemporaryDirectory(prefix="probatio-json-") as td:
        data_file = Path(td) / "sample.json"
        data_file.write_bytes(raw)
        proc = subprocess.run(
            [probatio_bin, "validate", "--data", str(data_file), str(schema_dir)],
            capture_output=True,
            check=False,
        )
        return proc.returncode == 0


_safe_text = st.text(
    alphabet=st.characters(blacklist_categories=("Cs",)),
    min_size=0,
    max_size=12,
)


@settings(
    max_examples=get_oracle_examples(20),
    deadline=None,
    suppress_health_check=[HealthCheck.function_scoped_fixture],
)
@given(
    mode=st.one_of(st.sampled_from(["fast", "safe", "slow", ""]), st.integers(0, 1)),
    count=st.one_of(
        st.sampled_from([MIN_I64 - 1, MIN_I64, -1, 0, 1, MAX_I64, MAX_I64 + 1]),
        st.integers(min_value=MIN_I64 * 2, max_value=MAX_I64 * 2),
        st.floats(allow_nan=False, allow_infinity=False),
        st.booleans(),
    ),
    tag=_safe_text,
    include_note=st.booleans(),
    note=st.one_of(st.none(), _safe_text, st.integers(-5, 5)),
)
def test_validate_matches_independent_oracle_on_generated_objects(
    probatio_bin: str,
    sample_schema_dir: Path,
    mode: Any,
    count: Any,
    tag: str,
    include_note: bool,
    note: Any,
) -> None:
    obj: dict[str, Any] = {"mode": mode, "count": count, "tag": tag}
    if include_note:
        obj["note"] = note
    raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
    want = independent_validate_sample(raw)
    got = _run_probatio_validate(probatio_bin, sample_schema_dir, raw)
    assert got == want, f"mismatch for {raw!r}: probatio={got}, oracle={want}"


@pytest.mark.parametrize(
    "raw",
    [
        b'{"mode":"fast","count":0,"tag":"ok"}',
        b'{"mode":"safe","count":-9223372036854775808,"tag":"\\u3042"}',
        b'{"mode":"fast","count":9223372036854775807,"tag":"12345678","note":null}',
        b'{"mode":"fast","count":9223372036854775808,"tag":"ok"}',
        b'{"mode":"fast","count":-9223372036854775809,"tag":"ok"}',
        b'{"mode":"fast","count":1.0,"tag":"ok"}',
        b'{"mode":"fast","count":1e2,"tag":"ok"}',
        b'{"mode":"fast","count":01,"tag":"ok"}',
        b'{"mode":"fast","count":NaN,"tag":"ok"}',
        b'{"mode":"fast","count":0,"tag":"ok","tag":"dup"}',
        b'{"mode":"fast","count":0,"\\u0074ag":"ok","tag":"dup"}',
        b'{"mode":"fast","count":0,"tag":"\\uD800"}',
        b'{"mode":"fast","count":0,"tag":"ok",}',
        b'{"mode":"fast","count":0,"tag":"ok"} trailing',
        b'\xef\xbb\xbf{"mode":"fast","count":0,"tag":"ok"}',
        b'{"mode":"fast","count":0,"tag":"\xff"}',
    ],
)
def test_validate_matches_independent_oracle_on_edge_bytes(
    probatio_bin: str, sample_schema_dir: Path, raw: bytes
) -> None:
    want = independent_validate_sample(raw)
    got = _run_probatio_validate(probatio_bin, sample_schema_dir, raw)
    assert got == want, f"edge mismatch for {raw!r}: probatio={got}, oracle={want}"
