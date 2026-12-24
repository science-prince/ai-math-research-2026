#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN_BIN=$1
sha256sum -c SHA256SUMS
version=$("$LEAN_BIN" --version)
[[ "$version" == *"version 4.33.1"* && "$version" == *"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"* ]]
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
out=$("$LEAN_BIN" --stdin --trust=0 --threads=1 -DwarningAsError=true < Core.lean)
diff -u LEAN.log <(printf '%s\n' "$out")
[[ $(printf '%s\n' "$out" | wc -l) -eq 32 ]]
! printf '%s\n' "$out" | grep -qEv "does not depend on any axioms$|depends on axioms: \[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$"
py=$(python3 -I -B replay.py)
diff -u REPLAY.log <(printf '%s\n' "$py")
printf '%s\n' 'Strict Lean and the two exact rational replays matched.'
