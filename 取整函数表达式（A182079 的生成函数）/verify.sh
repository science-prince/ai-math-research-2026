#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
stmt=OMAStatements/S_oeis_a182079.lean
expected=338a863782df4011716bbc5ecfe77f3d4356f62f2a11a20edd8f6b49b9916bba
if [[ ! -f "$stmt" ]]; then
  mkdir -p OMAStatements
  url='https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/09e8d5e933b62e18ab8e634ed7eded257c2c4e82'
  curl --fail --silent --show-error --location --max-time 90 --retry 2 --retry-max-time 150 \
    -H 'Accept: application/vnd.github.raw+json' "$url" -o "$stmt.in"
  printf '%s  %s\n' "$expected" "$stmt.in" | sha256sum -c -
  mv -- "$stmt.in" "$stmt"
fi
printf '%s  %s\n' "$expected" "$stmt" | sha256sum -c -
sha256sum -c proof.sha256
[[ ${1:-} != --prepare ]] || exit 0
if [[ ${1:-} != --audit-only ]]; then
  lake exe cache get
  lake build Proof
fi
cat > Check.lean <<'LEAN'
import Proof
example : type_of% @_root_.OMA.S_oeis_a182079.main := @_root_.OMA.solution
#print axioms _root_.OMA.solution
LEAN
lake env lean Check.lean | tee axioms.log
grep -Fxq "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
