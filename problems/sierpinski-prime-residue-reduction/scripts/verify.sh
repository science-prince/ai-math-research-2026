#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
sha256sum --check SHA256SUMS
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
test "$(git -C .lake/packages/formal_conjectures rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '0df444a360eaa60ab8c11dca51a86af692955474'
lake build FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture
mkdir -p verification
for source in Proof Baseline; do
  target="verification/reproduced-${source}.lean"
  cat "${source}.lean" > "$target"
  cat RootGuards.lean >> "$target"
  printf '\n#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty\n' >> "$target"
  printf '#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.counterexample_prime_factors\n' >> "$target"
  lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false "$target" | tee "verification/reproduced-${source}.log"
  awk '
    /error:|sorryAx|declaration uses/ { bad = 1 }
    /depends on axioms:/ { active = 1; count++; sub(/^.*\[/, "") }
    active {
      end = index($0, "]"); line = $0; sub(/\].*$/, "", line)
      gsub(/[[:space:]]/, "", line); n = split(line, a, ",")
      for (i=1; i<=n; i++) if (a[i] != "" && a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") bad = 1
      if (end) active = 0
    }
    END { if (bad || count != 2 || active) exit 1 }
  ' "verification/reproduced-${source}.log"
done
echo 'Both exact targets passed with only the three permitted axioms.'
