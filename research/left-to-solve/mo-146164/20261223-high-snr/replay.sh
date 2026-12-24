#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean=../toolchain/lean-4.33.1-linux/bin/lean
if [[ $# -gt 0 ]]; then lean=$1; fi
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
echo 'strict Lean and exact matrix/Green replay match'
