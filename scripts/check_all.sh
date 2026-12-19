#!/usr/bin/env bash
# Unified 6-dim MLIR metamodel & Lean 4 modeling verification entrypoint.
set -euo pipefail
cd "$(dirname "$0")/.."

PY="${PYTHON:-python3}"
if [ -x ".venv/bin/python" ]; then
  PY=".venv/bin/python"
fi

echo "==> Running model/meta unit, MLIR ODS differential, and Lean 4 modeling tests..."
PYTHONPATH=model "$PY" -W ignore::ResourceWarning -m unittest discover -s model/meta -v

LEAN_BIN="${LEAN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"
if [ -x "$LEAN_BIN" ]; then
  echo "==> Machine-checking Lean 4 6-dim MetaModel kernel (formal/MetaModel.lean)..."
  "$LEAN_BIN" formal/MetaModel.lean
  echo "Lean 4 MetaModel verification: OK"
fi
