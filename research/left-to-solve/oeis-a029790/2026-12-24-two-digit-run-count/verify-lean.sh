#!/usr/bin/env bash
# For the verified toolchain: LEAN_BIN=/path/to/lean-4.33.1-linux/bin FC_ROOT=/path/to/pinned/formal-conjectures
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
: "${FC_ROOT:?Path to pinned FC checkout with built Mathlib}" "${LEAN_BIN:?Path to pinned Lean bin}"
export PATH="$LEAN_BIN:$PATH"
cd "$FC_ROOT"
exec lake env lean --stdin --threads=1 --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true < "$src/RunBound.lean"
