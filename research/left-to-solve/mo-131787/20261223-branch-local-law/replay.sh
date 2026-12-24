#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean=${1:-../toolchain/lean-4.33.1-linux/bin/lean}
"$lean" --version
sha256sum -c SHA256SUMS
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
"$lean" --stdin --threads=1 --trust=0 -DwarningAsError=true < BranchMoments.lean > "$tmp/LEAN.log"
cmp LEAN.log "$tmp/LEAN.log"
python3 -I -B replay.py > "$tmp/REPLAY.log"
cmp REPLAY.log "$tmp/REPLAY.log"
echo 'strict Lean audits, bivariate term census, and exact derivative bounds match'
