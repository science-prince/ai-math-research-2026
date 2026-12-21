#!/usr/bin/env bash
set -eo pipefail
cd -- "$(dirname -- "$0")"
python3 replay.py
if [[ -n "$LEAN_BIN" ]]; then
  "$LEAN_BIN" Audit.lean
else
  lean Audit.lean
fi
