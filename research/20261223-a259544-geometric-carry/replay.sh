#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
L="${1:-lean}"
sha256sum -c SHA256SUMS
version="$("$L" --version)"
[[ "$version" == *"version 4.33.1"* && "$version" == *"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"* ]]
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
out="$("$L" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
test "$(printf '%s\n' "$out" | grep -Ec '^.* (depends on axioms:|does not depend on any axioms)')" -eq 28
! printf '%s\n' "$out" | grep ' depends on axioms: ' | grep -qEv '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'
diff -u LEAN.log <(printf '%s\n' "$out")
pyout="$(python3 -I -B replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$pyout")
printf '%s\n' 'Strict Lean and three exact counting routes matched.'
