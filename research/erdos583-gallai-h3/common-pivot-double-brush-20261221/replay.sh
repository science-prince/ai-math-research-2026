#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
: "${LEAN_BIN:=lean}"
lean_bin="$(command -v "$LEAN_BIN")"
lean_bin="$(realpath "$lean_bin")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp"
"$lean_bin" --version
"$lean_bin" -o "$tmp/WaleckiCore.olean" WaleckiCore.lean
"$lean_bin" -o "$tmp/PivotClip.olean" PivotClip.lean
python3 verify_pivot.py
c++ -O3 -std=c++20 compare_runs.cpp -o "$tmp/compare"
"$tmp/compare" 8 10 12
