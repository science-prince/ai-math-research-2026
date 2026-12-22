#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
test "$#" -eq 1
L="$1"
sha256sum -c SHA256SUMS
v="$("$L" --version)"
[[ "$v" == *'version 4.33.1'* && "$v" == *'819816b2e0a3bf405af45ae5c7af2491d8f5bee6'* ]]
if grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean; then exit 1; fi
out="$("$L" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
test "$(printf '%s\n' "$out" | grep -c 'BalancedCubicWidth\.')" -eq 33
if printf '%s\n' "$out" | grep ' depends on axioms: ' | grep -qEv '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'; then exit 1; fi
diff -u LEAN.log <(printf '%s\n' "$out")
out="$(python3 -I -B replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$out")
printf '%s\n' 'Strict Lean and independent exact Python matched.'
