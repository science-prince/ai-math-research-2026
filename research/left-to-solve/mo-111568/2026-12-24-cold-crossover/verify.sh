#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
LEAN="${1:-lean}"
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
"$LEAN" --stdin --trust=0 --threads=1 < Cold.lean > "$out" 2>&1 || { cat "$out"; exit 1; }
cat "$out"
test "$(grep -Ec 'depends on axioms|does not depend on any axioms' "$out")" = 25
! grep -E 'sorryAx|native_decide|error:|warning:' "$out"
python3 -B replay.py
