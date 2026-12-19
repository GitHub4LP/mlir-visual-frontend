#!/usr/bin/env bash
# Unified 6-dim MLIR metamodel verification entrypoint.
set -euo pipefail
cd "$(dirname "$0")/.."

PY="${PYTHON:-python3}"
if [ -x ".venv/bin/python" ]; then
  PY=".venv/bin/python"
fi

echo "==> Running model/meta unit & MLIR differential tests..."
PYTHONPATH=model "$PY" -W ignore::ResourceWarning -m unittest discover -s model/meta -v

LEAN_BIN="${LEAN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"
if [ -x "$LEAN_BIN" ]; then
  echo "==> Machine-checking Lean 4 formal proofs (MetaModel, MlirCore, MlirMemCore, LinalgSem, TilingSem, ConvSem, FloatSem)..."
  OLEAN_TMP="$(mktemp -d)"
  trap 'rm -rf "$OLEAN_TMP"' EXIT
  "$LEAN_BIN" formal/MetaModel.lean
  "$LEAN_BIN" -o "$OLEAN_TMP/MlirCore.olean" formal/MlirCore.lean
  LEAN_PATH="$OLEAN_TMP${LEAN_PATH:+:$LEAN_PATH}" "$LEAN_BIN" formal/MlirMemCore.lean
  "$LEAN_BIN" formal/LinalgSem.lean
  "$LEAN_BIN" formal/TilingSem.lean
  "$LEAN_BIN" formal/ConvSem.lean
  "$LEAN_BIN" formal/FloatSem.lean
  echo "Lean 4 formal verification: OK"
fi
