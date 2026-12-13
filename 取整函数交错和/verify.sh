#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
stmt=OMAStatements/S_oeis_a075997.lean
commit=61c033da5aab8172008da1f0704107e7d1f86e59
hash=38b7fc65ec7c5f848c2bb7b6d6376cbf4b5131cefbd316868548a81dfcbfd391
if [[ ! -e "$stmt" ]]; then
  mkdir -p OMAStatements
  tmp=$(mktemp OMAStatements/statement.XXXXXX)
  trap 'rm -f -- "$tmp"' EXIT
  curl -fsSL --retry 2 --max-time 90 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$commit/statements/oeis-a075997.lean" -o "$tmp"
  printf '%s  %s\n' "$hash" "$tmp" | sha256sum -c -
  mv -- "$tmp" "$stmt"
  trap - EXIT
fi
printf '%s  %s\n' "$hash" "$stmt" | sha256sum -c -
sha256sum -c proof.sha256
if [[ ${1:-} == --prepare ]]; then exit 0; fi
if [[ ${1:-} != --audit-only ]]; then
  lake exe cache get
  lake build Proof
fi
lake env lean Check.lean | tee axioms.log
grep -Fxq "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
