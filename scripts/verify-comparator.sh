#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if command -v uv >/dev/null 2>&1; then
  exec uv run --no-project python scripts/verify_comparator.py "$@"
fi
exec python3 scripts/verify_comparator.py "$@"
