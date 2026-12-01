#!/usr/bin/env bash
# On the shared research Windows host, use the serialized local checker instead.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check verification/proof.sha256
lake build Proof
lake env lean -j 1 Audit.lean | tee verification/reproduced-axioms.log
grep -Fq "'CarmichaelTotient.Counterexample.prime_square_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]" verification/reproduced-axioms.log
grep -Fq "'CarmichaelTotient.Counterexample.forced_divisor' depends on axioms: [propext, Classical.choice, Quot.sound]" verification/reproduced-axioms.log
