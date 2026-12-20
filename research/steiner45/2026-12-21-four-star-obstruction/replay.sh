#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py
"${LEAN_BIN:-lean}" SteinerFourStar.lean
