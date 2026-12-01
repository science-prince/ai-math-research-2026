# Corrected exact-target comparison

The initial 23.92% claim is withdrawn. A modulus-60 classifier and its
modulus-15 branch were irrelevant to the modulus-20 target. Those files and
receipts are historical only (`comparison-history/`).

Both current files prove precisely:

1. The full upstream conjecture iff its restriction to primes congruent to 1
   modulo 20.
2. Every prime divisor of a counterexample is 1 modulo 20.

The corrected baseline keeps these unchanged R1 helper proofs:

- `decomposition_of_identity`, called by all four family proofs;
- `class_five_three`, `class_five_four`, `class_ten_seven`,
  `class_twenty_eleven`, all called by the prime classifier;
- `scale_decomposition`, called by the divisor interface.

The divisor interface, modulus-20 classifier and final two proofs are shared
with the candidate (only the family/scaling call names and argument order
change). This gives the baseline the same improved classifier. It contains
no modulus-60 theorem, no modulus-15 family, no small-prime adapter to a
stronger theorem, and no bridge from modulus 60 to modulus 20.

`prepare_baseline.py` extracts the six old helpers from the preserved current
R1 source, constructs the shared portion, and checks that every declaration
is reachable from the two exact targets. “Minimal helper closure” means this
reachable set of preserved helpers, not a claim to have globally minimized
all possible rewrites of the mathematics. The candidate's remaining advantage
comes from direct proofs of the four families without the general identity
helper, together with its scaling proof.

| Metric | Corrected baseline | Candidate |
|---|---:|---:|
| All code, comments and whitespace removed | 3336 | 2967 |
| Same count after matching family/scaling names | 3326 | 2967 |

The reductions are 11.06% and 10.79%, respectively. The complete sources are
counted, including imports, namespaces, all helpers and both final targets.
No declaration is omitted from the count. The names-normalized count is a
secondary check that the improvement does not depend on different naming.

The proof has no claimed novelty in number theory and does not improve the
stronger residue restrictions already provided by R1/R2. The strict claim is
only this independently written, smaller standalone proof of the fixed
modulus-20 target. Actual verification status and immutable hashes are in
`verification/` and `comparison.json`; counts alone do not certify validity.
