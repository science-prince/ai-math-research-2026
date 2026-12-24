#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean="$1"
sha256sum -c SHA256SUMS
"$lean" --version | grep -F 'version 4.33.1'
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean | diff -u LEAN.log -
python3 -I -B replay.py | diff -u REPLAY.log -
grep -q "depends on axioms:" LEAN.log
if grep -q "sorryAx" LEAN.log; then exit 1; fi
echo 'strict Lean and exact rational uncertainty replay match'
