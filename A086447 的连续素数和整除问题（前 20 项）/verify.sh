#!/usr/bin/env bash
# Run on a clean checkout with the pinned toolchain and Mathlib available.
set -euo pipefail
cd "$(dirname "$0")"
proof='oeis-a086447.R1.H1.lean'
sha256sum --check sources.sha256
lake build OMAReductions.R_oeis_a086447_R1
checkfile=$(mktemp ./AuditXXXXXX.lean)
log=$(mktemp ./AuditXXXXXX.log)
trap 'rm -f -- "$checkfile" "$log"' EXIT
cat "$proof" > "$checkfile"
cat >> "$checkfile" <<'LEAN'

example : _root_.OMA.R_oeis_a086447_R1.H1 := _root_.OMA.solution
open OMA.S_oeis_a086447 in
example : ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ k : ℕ, 0 < k ∧
    prime n ∣ ∑ i ∈ Finset.Icc 1 k, prime (n + i) := _root_.OMA.solution
#print axioms _root_.A086447.earliest
#print axioms _root_.OMA.solution
LEAN
lake env lean -j1 "$checkfile" 2>&1 | tee "$log"
for decl in A086447.earliest OMA.solution; do
  if grep -Fxq "'$decl' does not depend on any axioms" "$log"; then
    continue
  fi
  report=$(grep -F "'$decl' depends on axioms: [" "$log")
  printf '%s\n' "$report" | grep -Eq "^'$decl' depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\]$"
done
echo 'Verified the exact finite step and least positive lengths for 1 through 20.'
