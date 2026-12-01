#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --check SHA256SUMS
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '0df444a360eaa60ab8c11dca51a86af692955474'
if grep -nE '\b(sorry|sorryAx|axiom|native_decide|admit)\b' proofs/Proof.lean; then
  echo 'Forbidden proof construct' >&2
  exit 1
fi
mkdir -p verification
lake env lean -j1 -M12000 -DmaxHeartbeats=600000 -DautoImplicit=false proofs/Proof.lean | tee verification/current-axioms.log
if grep -Eq 'sorryAx|error:|declaration uses' verification/current-axioms.log; then
  exit 1
fi
for target in classification product_eq_thirty; do
  grep -F "'AgohGiuga.ThreePrimeFactors.$target' depends on axioms: [" verification/current-axioms.log >/dev/null
done
awk '
/depends on axioms:/ {
  count++
  sub(/^.*\[/, ""); sub(/\].*$/, "")
  n = split($0, names, /, */)
  for (i = 1; i <= n; i++) {
    if (names[i] != "propext" && names[i] != "Classical.choice" && names[i] != "Quot.sound") bad = 1
  }
}
END { if (count != 2 || bad) exit 1 }
' verification/current-axioms.log
echo 'Exact root guard and transitive axiom audit passed.'
