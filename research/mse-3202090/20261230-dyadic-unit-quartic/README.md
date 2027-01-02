# Dyadic unit classes and the compatible quartic order

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

[Paper proof](DyadicUnitAndQuartic.md): the remaining unit class is a dyadic square when `p=3 mod 4`, forcing an unramified quadratic extension of the cubic field and an even ordinary class number. In this parity branch the exponent upper bound is at most half the previous bound. When `p=1 mod 4`, the square-root extension instead has relative discriminant exactly `(2)^2`. The explicit quartic transformation identifies the corresponding two field discriminants and the exact displayed order indices. Neither branch is proved impossible.

Run the four purely modular statements with Lean 4.33.1, `lean -j1 --trust=0 -M900 -DwarningAsError=true --stdin < DyadicResidueCore.lean`. The [actual output](DyadicResidueCore-Actual.log) records EXIT0 and four axiom-free statements. The local field arguments, the Hilbert class field consequence, and the quartic identification are paper proofs, not formalized by this file. There is no new unconditional prefix, exhaustive computation, or upstream submission in this packet.
