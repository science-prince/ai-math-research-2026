# Coarse-coset dominance in the auxiliary catalogue

At the same auxiliary modulus and q residue, a verified exclusion
for `m ≡ r0 (mod d0)` subsumes one for `m ≡ r (mod d)` whenever
`d0 | d` and `r % d0 = r0`. In fact, a match to the finer coset
implies the coarser congruence by reduction. If a master D can use
the finer claim (`d|D`), transitivity also makes the coarser one
available (`d0|D`). Retaining the coarser claim therefore preserves
the Boolean projected mask at every master modulus, not just the two
piloted values. It does not permit dropping an unvalidated or
nonmatching witness.

The independent arithmetic programme derives the existing h≤3
catalogue at master D=120 and the analogous D=360 data, then sorts
by d within each exact lane. It drops only a claim with a retained
subsumer, and checks that such a subsumer exists for every original
claim. This traverses residue lanes of auxiliary moduli only, no
q interval. Actual figures:

| | Before | After |
|---|---:|---:|
| Claims | 56157 | 52758 |
| Lift checks | 71239 | 67840 |
| Groups | 9470 | 9458 |
| Unpacked sparse-record bytes | 1151837 | 1086262 |
| Grouped sparse-record bytes | 427707 | 416278 |

This is an exact arithmetic and paper-level compression, not a new
kernel implementation. Grouping has already removed much of the
redundant spelling, so dominance alone is only a modest further
improvement in the realistic grouped representation.
`node measure-coset-dominance.js` regenerates the figures.
