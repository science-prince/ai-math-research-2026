#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN="$(realpath "$(command -v "$1")")"
"$LEAN" --version
"$LEAN" FullSymmetry.lean
python3 -B verify_orders.py
