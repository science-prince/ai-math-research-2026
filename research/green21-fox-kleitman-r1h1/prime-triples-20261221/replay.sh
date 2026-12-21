#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 finite.py
if [[ -n "${LEAN_BIN:-}" ]] || command -v lean >/dev/null; then
  "${LEAN_BIN:-lean}" FixedTriple.lean
  "${LEAN_BIN:-lean}" FiniteAudit23.lean
fi
