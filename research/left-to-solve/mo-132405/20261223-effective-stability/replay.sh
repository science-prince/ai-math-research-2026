#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean="${1:-lean}"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < EffectiveCore.lean | diff - LEAN.log
python3 -I -B replay.py | diff - REPLAY.log
echo 'strict Lean and independent exact replay match'
