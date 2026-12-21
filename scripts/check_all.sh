#!/usr/bin/env bash
# Unified 6-dim MLIR metamodel & closed Lean 4 executable kernel verification entrypoint.
set -euo pipefail
cd "$(dirname "$0")/.."

PY="${PYTHON:-python3}"
if [ -x ".venv/bin/python" ]; then
  PY=".venv/bin/python"
fi

export PATH="$HOME/.elan/bin:$PATH"
LAKE_BIN="${LAKE:-$(command -v lake || true)}"
LEAN_BIN="${LEAN:-$(command -v lean || true)}"

if [ -n "$LAKE_BIN" ] && [ -f "formal/lakefile.toml" ]; then
  echo "==> Building & machine-checking closed Lean 4 kernel (MetaModel + KernelCore + metamodel-kernel)..."
  (cd formal && "$LAKE_BIN" build)
  echo "Lean 4 closed executable kernel build: OK"
elif [ -n "$LEAN_BIN" ]; then
  echo "==> Machine-checking Lean 4 6-dim MetaModel kernel (formal/MetaModel.lean)..."
  "$LEAN_BIN" formal/MetaModel.lean
  echo "Lean 4 MetaModel verification: OK"
fi

echo "==> Running model/meta unit, MLIR ODS differential, and Lean 4 kernel RPC tests..."
PYTHONPATH=model "$PY" -W ignore::ResourceWarning -m unittest discover -s model/meta -v
