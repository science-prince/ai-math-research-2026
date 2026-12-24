#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version
python -I -B certificate.py
python -I -B witness38.py
"$LEAN_BIN" --threads=1 --trust=0 -DwarningAsError=true RadiusSeven.lean
"$LEAN_BIN" --threads=1 --trust=0 -DwarningAsError=true IntervalLedger.lean
