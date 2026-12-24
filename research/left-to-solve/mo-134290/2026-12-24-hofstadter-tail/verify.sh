#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-../toolchain/lean-4.33.1-linux/bin/lean}
"$LEAN" --version
"$LEAN" --threads=1 --trust=0 -DautoImplicit=false -DwarningAsError=true Core.lean
python3 replay.py
