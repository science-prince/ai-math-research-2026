#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-lean}
"$LEAN" --version | grep -F 'Lean (version 4.33.1,'
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
out="$("$LEAN" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
printf '%s\n' "$out"
test "$(printf '%s\n' "$out" | grep -c ' depends on axioms: ')" -eq 11
! printf '%s\n' "$out" | grep ' depends on axioms: ' | grep -qEv '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'
python3 -I -B replay.py
