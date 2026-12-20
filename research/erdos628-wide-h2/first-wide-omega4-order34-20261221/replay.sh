#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 inventory.py
"${LEAN_BIN:-lean}" Inventory.lean
