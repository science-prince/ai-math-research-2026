#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean=${1:-../toolchain/lean-4.33.1-linux/bin/lean}
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > "$tmp/LEAN.log"
python3 -I -B replay.py > "$tmp/REPLAY.log"
diff -u LEAN.log "$tmp/LEAN.log"
diff -u REPLAY.log "$tmp/REPLAY.log"
echo 'strict Lean and exact graph replay match'
