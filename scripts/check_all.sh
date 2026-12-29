#!/usr/bin/env bash
# Single verification entrypoint for the MLIR Essence Lean 4 kernel and thin ODS bridge.
set -euo pipefail
cd "$(dirname "$0")/.."

export PATH="$HOME/.elan/bin:$PATH"
LAKE_BIN="${LAKE:-$(command -v lake || true)}"
if [ -z "$LAKE_BIN" ]; then
  echo "ERROR: lake not found on PATH" >&2
  exit 1
fi

echo "==> [1/3] Building & machine-checking pure Lean 4 Essence kernel (0 sorryAx)..."
BUILD_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG"' EXIT
(cd essence && "$LAKE_BIN" build 2>&1) | tee "$BUILD_LOG"
if grep -q "sorryAx" "$BUILD_LOG"; then
  echo "ERROR: sorryAx detected in Lean 4 axiom report!" >&2
  exit 1
fi

echo "==> [2/3] Running Lean 4 Essence cross-mechanism walkthrough suite..."
(cd essence && "$LAKE_BIN" exe essence_cli selftest)

PY="${PYTHON:-python3}"
if [ -x ".venv/bin/python" ]; then
  PY=".venv/bin/python"
fi

echo "==> [3/3] Running thin eudsl-tblgen -> Lean 4 Essence bridge tests..."
"$PY" bridge/successors.py
PYTHONPATH=bridge "$PY" -m unittest discover -s bridge -v
