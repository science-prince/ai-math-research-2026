# Independent derivation (before comparison)

Only two candidates were inspected: Brocard's factorial-square problem and
Sierpinski's 5/n conjecture. The latter was fixed on the public board; no change
of problem is permitted. This note and the first Proof.lean were written before
reading related main or PR proofs.

For k >= 0, explicit triples (x,y,z) are:

| n | x | y | z |
|---|---|---|---|
| 5k+3 | k+1 | n(k+1) | n(k+1) |
| 5k+4 | k+1 | 2n(k+1) | 2n(k+1) |
| 10k+7 | 2(k+1) | n(k+1) | 2n(k+1) |
| 20k+11 | 4k+3 | (4k+3)(5k+3) | n(4k+3)(5k+3) |

Each row satisfies 5/n = 1/x+1/y+1/z. The final row follows from
5(4k+3)=n+4 and 4(5k+3)=n+1. Scaling all denominators by a positive
integer propagates a decomposition from a divisor to its multiples.

A prime other than 2 or 5 is odd and not divisible by 5. If it is not 1 mod
20, it falls into one of the four rows. Every n>=2 has a prime divisor.
This proves the exact equivalence with the restricted prime problem and the
obstruction on every prime divisor of a counterexample.

This is elementary known-method mathematics. No claim of mathematical novelty,
first formalization, or resolution of the original conjecture is made. The
point is a complete, independently checked reduction and an explicit divisor
sieve, not a finite numerical example or a weakened conjecture.
