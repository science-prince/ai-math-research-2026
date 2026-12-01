#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
sha256sum --check proof.sha256
if grep -nE '\b(sorry|sorryAx|axiom|native_decide|admit)\b' Proof.lean; then
  echo 'Forbidden proof token' >&2
  exit 1
fi
test "$(git -C .lake/packages/formal_conjectures rev-parse HEAD)" = \
  '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = \
  '0df444a360eaa60ab8c11dca51a86af692955474'
mkdir -p verification
cat Proof.lean scripts/Guard.lean.txt > verification/ReproAudit.lean
lake env lean -j1 -M12000 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  verification/ReproAudit.lean | tee verification/ci-audit.log
awk -f scripts/check-axioms.awk verification/ci-audit.log
sha256sum --check proof.sha256
printf '{"verdict":"accepted","scope":"independent subtheorem and exact root equivalence","proof_sha256":"%s"}\n' \
  "$(sha256sum Proof.lean | cut -d' ' -f1)" > verification/ci-verdict.json
