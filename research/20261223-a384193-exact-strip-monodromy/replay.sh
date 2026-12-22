#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${1:?pass the absolute path to the pinned Lean executable}"
[[ $lean_bin = /* ]]
sha256sum -c SHA256SUMS
version="$("$lean_bin" --version)"
[[ $version == *"version 4.33.1"* && $version == *"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"* ]]
out="$("$lean_bin" --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean)"
diff -u LEAN.log <(printf '%s\n' "$out")
test "$(printf '%s\n' "$out" | grep -c '^.StripMonodromy\.')" -eq 25
! printf '%s\n' "$out" | grep -qE '\b(sorryAx|native_decide|Lean.ofReduceBool)\b'
py="$(python3 -I -B replay.py)"
diff -u REPLAY.log <(printf '%s\n' "$py")
printf '%s\n' 'Strict Lean and separate exact simulations matched.'
