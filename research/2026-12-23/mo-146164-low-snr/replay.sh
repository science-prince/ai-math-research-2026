#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean="${1:-../toolchain/lean-4.33.1-linux/bin/lean}"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
awk -F'[][]' 'NF != 3 || $2 != "propext, Classical.choice, Quot.sound" { exit 1 }
              END { if (NR != 22) exit 1 }' LEAN.log
echo 'pinned strict Lean and independent exact rational replay match'
