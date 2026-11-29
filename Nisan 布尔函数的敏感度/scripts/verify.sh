#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

lake build NisanSensitivity
report=$(lake env lean verification/AxiomAudit.lean | tr -d '\r')
printf '%s\n' "$report"

axioms=$(printf '%s\n' "$report" | sed -n "s/^'OMA.solution' depends on axioms: \[\(.*\)\]$/\1/p")
if [ -z "$axioms" ]; then
  echo 'Missing axiom report for OMA.solution.' >&2
  exit 1
fi
IFS=',' read -r -a used <<< "$axioms"
for axiom in "${used[@]}"; do
  axiom=${axiom//[[:space:]]/}
  case "$axiom" in
    propext|Classical.choice|Quot.sound) ;;
    *) echo "Forbidden axiom: $axiom" >&2; exit 1 ;;
  esac
done
echo 'PASS: standalone proof compiles and uses only the three permitted axioms.'
