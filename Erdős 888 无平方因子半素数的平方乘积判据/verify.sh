#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
sha256sum --check SHA256SUMS
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
test "$(git -C .lake/packages/formal_conjectures rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '0df444a360eaa60ab8c11dca51a86af692955474'
if grep -nE '\b(sorry|sorryAx|axiom|native_decide|admit)\b' Proof.lean Audit.lean ExactH2.lean; then exit 1; fi
lake build Proof OMAReductions
mkdir -p verification/ci
lake env lean -j1 -DautoImplicit=false Audit.lean | tee verification/ci/expanded-root.log
lake env lean -j1 -DautoImplicit=false ExactH2.lean | tee verification/ci/exact-H2.log
cat verification/ci/expanded-root.log verification/ci/exact-H2.log > verification/ci/axioms.log
for target in Erdos888.SquarefreeSemiprimes.square_product_iff_pairing Erdos888.SquarefreeSemiprimes.ordered_product Erdos888.SquarefreeSemiprimes.requiredCondition OMA.solution; do
  grep -F "'$target' depends on axioms: [" verification/ci/axioms.log >/dev/null
done
awk '
/depends on axioms:/ {
  count++; sub(/^.*\[/, ""); sub(/\].*$/, "")
  n=split($0,names,/, */)
  for (i=1;i<=n;i++) if (names[i]!="propext" && names[i]!="Classical.choice" && names[i]!="Quot.sound") bad=1
}
END {if(count!=4 || bad) exit 1}
' verification/ci/axioms.log
echo 'Original imports, expanded root targets and the three-axiom audit passed.'
