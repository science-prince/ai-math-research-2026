#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
mkdir -p verification .lake

if command -v sha256sum >/dev/null 2>&1; then
  sha256sum --check verification/proof.sha256
else
  shasum -a 256 --check verification/proof.sha256
fi

case "${1:-}" in
  "") lake build Proofs 2>&1 | tee verification/build.log ;;
  --audit-only) lake build --no-build Proofs ;;
  *) printf 'Usage: bash scripts/verify.sh [--audit-only]\n' >&2; exit 2 ;;
esac

cat > .lake/ProofAudit.lean <<'LEAN'
import Proofs.Erdos1171MonoK

/-! Audit the exact upstream target and the proof's transitive axioms. -/

example : type_of% @_root_.Erdos1171.erdos_1171.variants.mono_k := _root_.OMA.solution
#print axioms OMA.solution
LEAN

if ! lake env lean -j 1 .lake/ProofAudit.lean > verification/axioms.log 2>&1; then
  cat verification/axioms.log
  exit 1
fi
cat verification/axioms.log
if grep -Eq '(^|:)[0-9]+:[0-9]+: error' verification/axioms.log; then
  exit 1
fi
if grep -Fq "'OMA.solution' does not depend on any axioms" verification/axioms.log; then
  printf 'PASS: exact upstream target; no axioms.\n'
  exit 0
fi
axioms=$(tr '\n' ' ' < verification/axioms.log |
  sed -n "s/.*'OMA.solution' depends on axioms: \[\([^]]*\)\].*/\1/p")
if [ -z "$axioms" ]; then
  printf 'FAIL: no axiom report for OMA.solution.\n' >&2
  exit 1
fi
IFS=',' read -r -a names <<< "$axioms"
for name in "${names[@]}"; do
  name=$(printf '%s' "$name" | tr -d '[:space:]')
  case "$name" in
    propext|Classical.choice|Quot.sound) ;;
    *) printf 'FAIL: unexpected axiom %s\n' "$name" >&2; exit 1 ;;
  esac
done
printf 'PASS: exact upstream target; allowed axioms only.\n'
