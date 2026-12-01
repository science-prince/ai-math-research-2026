#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
sha256sum --check proof.sha256
for target in Proof Baseline; do
  if grep -En '\b(sorry|sorryAx|axiom|native_decide)\b' "$target.lean"; then
    echo "Forbidden proof token in $target.lean" >&2
    exit 1
  fi
  cat "$target.lean" "AuditSuffix${target}.lean.txt" > "verification/CI-$target.lean"
  lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    "verification/CI-$target.lean" 2>&1 | tee "verification/ci-$target.log"
  test "$(grep -c 'depends on axioms:' "verification/ci-$target.log")" = 2
  if awk '/depends on axioms:/ { capture=1; sub(/^.*depends on axioms: \[/, "") }
          capture { last=index($0, "]"); if (last) $0=substr($0,1,last-1);
                    print; if (last) capture=0 }' "verification/ci-$target.log" |
       sed -E 's/propext//g;s/Classical.choice//g;s/Quot.sound//g;s/[,[:space:]]//g' |
       grep -q '[^[:space:]]'; then
    echo 'Unexpected transitive axiom' >&2
    exit 1
  fi
done
echo 'Exact quantitative target and corollary accepted for both proof routes.'
