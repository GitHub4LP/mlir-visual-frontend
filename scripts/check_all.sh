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
