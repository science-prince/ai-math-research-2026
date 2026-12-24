#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean_bin="${1:-lean}"
sha256sum -c SHA256SUMS
v="$("$lean_bin" --version)"
[[ "$v" == *"version 4.33.1"* && "$v" == *"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"* ]]
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
out="$("$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
test "$(printf '%s\n' "$out" | grep -c 'axiom')" -eq 32
! printf '%s\n' "$out" | grep ' depends on axioms: ' | grep -qEv '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'
diff -u LEAN.log <(printf '%s\n' "$out")
rep="$(python3 -I -B replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$rep")
printf '%s\n' 'Strict Lean and three exact counting routes matched.'
