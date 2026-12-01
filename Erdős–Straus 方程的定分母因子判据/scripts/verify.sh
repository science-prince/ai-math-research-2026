#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --check proof.sha256
if grep -En '\b(sorry|sorryAx|axiom|native_decide)\b' Proof.lean; then
  echo 'Forbidden proof token' >&2
  exit 1
fi
mkdir -p verification
cat Proof.lean Guard.lean > verification/ci-ExactAudit.lean
lake env lean -DautoImplicit=false verification/ci-ExactAudit.lean 2>&1 | tee verification/ci-audit.log
grep -Fx "'Erdos242.FixedDenominator.divisor_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]" verification/ci-audit.log
printf '%s\n' 'Exact expanded root guard and allowed transitive axioms: PASS' | tee verification/ci-result.txt
