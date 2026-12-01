#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --check verification/sources.sha256
lake build Main
lake env lean -j 1 -M 12000 verification/Audit.lean 2>&1 | tee verification/current-axioms.log
flat=$(tr '\n' ' ' < verification/current-axioms.log)
for theorem in OMA.solution; do
  if grep -Fq "'$theorem' does not depend on any axioms" verification/current-axioms.log; then
    continue
  fi
  prefix="'$theorem' depends on axioms: ["
  grep -Fq "$prefix" verification/current-axioms.log
  rest=${flat#*"$prefix"}
  test "$rest" != "$flat"
  axioms=${rest%%]*}
  test -n "$axioms"
  while IFS= read -r axiom; do
    case "$(printf '%s' "$axiom" | tr -d '[:space:]')" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "Forbidden axiom in $theorem: $axiom"; exit 1 ;;
    esac
  done < <(printf '%s' "$axioms" | tr ',' '\n'; printf '\n')
done
echo 'Exact finite target and allowed axioms verified; the unbounded conjecture remains open.'