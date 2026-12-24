#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="${1:-${LEAN:-lean}}"
sha256sum -c SHA256SUMS
"$lean_bin" --version | grep -F 'Lean (version 4.33.1,'
! grep -En '\b(sorry|admit|axiom|native_decide)\b' Core.lean
lean_log="$("$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
printf '%s\n' "$lean_log"
test "$lean_log" = "$(cat LEAN.log)"
test "$(printf '%s\n' "$lean_log" | grep -cE ' depends on axioms: | does not depend on any axioms')" -eq 23
! printf '%s\n' "$lean_log" | grep ' depends on axioms: ' | grep -qEv '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'
py_log="$(python3 -I -B replay.py)"
printf '%s\n' "$py_log"
test "$py_log" = "$(cat REPLAY.log)"
