#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
test "$#" -eq 1
LEAN="$1"
sha256sum -c SHA256SUMS
v="$("$LEAN" --version)"
[[ "$v" == *"version 4.33.1"* && "$v" == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
leanout="$("$LEAN" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
test "$(printf '%s\n' "$leanout" | grep -c "^'")" -eq 29
! printf '%s\n' "$leanout" | grep -vE "^'[^']+' (does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\])$"
diff -u LEAN.log <(printf '%s\n' "$leanout")
pyout="$(python3 -I -B replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$pyout")
printf '%s\n' 'Strict Lean and both certified census routes matched.'
