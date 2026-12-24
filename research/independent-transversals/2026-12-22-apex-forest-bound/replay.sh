#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
LEAN="${LEAN:-../toolchain/lean-4.33.1-linux/bin/lean}"
"$LEAN" --version
"$LEAN" --threads=1 --trust=0 -DwarningAsError=true ApexCounts.lean
python3 -I -B replay.py
