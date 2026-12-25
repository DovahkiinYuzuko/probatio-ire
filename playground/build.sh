#!/usr/bin/env sh
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)
OUT_DIR="${1:-$SCRIPT_DIR/wasm}"

mkdir -p "$OUT_DIR"

TMP_BIN_DIR=""
cleanup() {
  if [ -n "$TMP_BIN_DIR" ] && [ -d "$TMP_BIN_DIR" ]; then
    rm -rf "$TMP_BIN_DIR"
  fi
}
trap cleanup EXIT HUP INT TERM

if [ -n "${PROBATIO_IRE_BIN:-}" ]; then
  IRE_BIN="$PROBATIO_IRE_BIN"
else
  TMP_BIN_DIR=$(mktemp -d "${TMPDIR:-/tmp}/probatio-ire-pg.XXXXXX")
  IRE_BIN="$TMP_BIN_DIR/probatio-ire"
  (cd "$REPO_ROOT" && go build -o "$IRE_BIN" ./cmd/probatio-ire)
fi

"$IRE_BIN" build --target wasm --js-namespace ProbatioLedger \
  -o "$OUT_DIR/pure_ledger.wasm" "$REPO_ROOT/examples/pure_ledger"

"$IRE_BIN" build --target wasm --js-namespace ProbatioDungeon --no-wasm-exec \
  -o "$OUT_DIR/dungeon_escape.wasm" "$REPO_ROOT/examples/dungeon_escape"

"$IRE_BIN" build --target wasm --js-namespace ProbatioAgentGate --no-wasm-exec \
  -o "$OUT_DIR/agent_gate.wasm" "$REPO_ROOT/examples/agent_gate"

printf 'Built WASM assets into %s\n' "$OUT_DIR"
