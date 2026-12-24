#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="${1:?absolute pinned Lean 4.33.1 executable required}"
sha256sum -c SHA256SUMS
version="$("$lean_bin" --version)"
[[ "$version" == *"version 4.33.1"* && "$version" == *"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"* ]]
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
lean_output="$("$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
diff -u LEAN.log <(printf '%s\n' "$lean_output")
test "$(printf '%s\n' "$lean_output" | grep -Ec ' (depends on axioms|does not depend on any axioms)')" -eq 21
! printf '%s\n' "$lean_output" | grep ' depends on axioms: ' | grep -qEv '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'
python_output="$(python3 -I -B replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$python_output")
printf '%s\n' 'Strict Lean and independent integer replay matched.'
