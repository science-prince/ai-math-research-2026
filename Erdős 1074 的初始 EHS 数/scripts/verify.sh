#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
sha256sum -c verification/source-hashes.sha256
lake build EHSProof
lake env lean Audit.lean | tee verification/current-axioms.log
if grep -q "'OMA.solution' does not depend on any axioms" verification/current-axioms.log; then
  axioms=''
else
  axioms=$(sed -n "s/.*'OMA.solution' depends on axioms: \[\(.*\)\].*/\1/p" verification/current-axioms.log)
  test -n "$axioms"
fi
for axiom in $(printf '%s' "$axioms" | tr ',' ' '); do
  case "$axiom" in
    propext|Classical.choice|Quot.sound) ;;
    *) printf 'Unexpected axiom: %s\n' "$axiom" >&2; exit 1 ;;
  esac
done
printf 'Standalone rooted theorem and allowed-axiom check passed.\n'
