#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Standalone reproduction on a fresh machine. On the shared Windows host use
# the shared mutex runner instead of running Lake directly.
lake update
lake exe cache get
lake build 'FormalConjectures.OEIS.«105751»'
mkdir -p verification
cat proofs/OeisA105751.prime_divides_some_term.lean > verification/Reproduce.lean
cat >> verification/Reproduce.lean <<'LEAN'

example : type_of% @_root_.OeisA105751.prime_divides_some_term := _root_.OMA.solution
#print axioms OMA.solution
LEAN
lake env lean verification/Reproduce.lean | tee verification/reproduce.log
