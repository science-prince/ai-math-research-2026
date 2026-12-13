#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
proof=oeis-a182187.lean
module=OMAStatements/S_oeis_a182187
blob=9af16b739f88c4c49076ccb53c011fddaf3bc889
printf '%s  %s\n' 310e986c1327891ba9dd5fc259d3da606ab8c43f8a9fb3b959fc5badf73304b6 "$proof" | sha256sum -c -
work=$(mktemp -d "$PWD/AuditXXXXXXXX")
cleanup() {
  rm -f -- "$work/$module.lean" "$work/$module.olean" "$work/Check.lean" "$work/report"
  rmdir -- "$work/OMAStatements" "$work" 2>/dev/null || true
}
trap cleanup EXIT
mkdir -p "$work/OMAStatements"
if [ "$#" -gt 0 ]; then
  cp -- "$1" "$work/$module.lean"
else
  gh api "repos/lefttosolve2/open-math-agents/git/blobs/$blob" --jq .content |
    base64 -d > "$work/$module.lean"
fi
test "$(git hash-object --no-filters "$work/$module.lean")" = "$blob"
printf '%s  %s\n' d2661222b35bf4255336fdcea9cad48d3f07273256c349e66cb2f3345957677a "$work/$module.lean" | sha256sum -c -
lake env lean -j1 --root="$work" -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$work/$module.olean" "$work/$module.lean"
cat "$proof" > "$work/Check.lean"
cat >> "$work/Check.lean" <<'LEAN'

example : type_of% @_root_.OMA.S_oeis_a182187.main := _root_.OMA.solution
open OMA.S_oeis_a182187 in
example : ∀ n : ℕ, Odd n → 3 < n → (S 2 n ↔ ∃ t : ℕ, n = 8 * t + 1) := _root_.OMA.solution
#print axioms _root_.OMA.solution
LEAN
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -j1 "$1/Check.lean"' _ "$work" 2>&1 | tee "$work/report"
grep -Fxq "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/report"
