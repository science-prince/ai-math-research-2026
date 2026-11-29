#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "${1:-}" != --audit-only ]]; then
  lake build
fi
lake env lean -j 1 scripts/Audit.lean | tee verification/axioms.log
grep -Fq "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" verification/axioms.log
