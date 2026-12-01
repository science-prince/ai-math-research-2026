# Complete descent and coefficient classification for Markov triples

For positive integers `k,x,y,z`, this package proves that every solution of
`x²+y²+z²=kxyz` is generated from `(3,1,1,1)` or `(1,3,3,3)` by permutations
and Vieta mutation `z ↦ kxy-z`. Conversely every generated tuple is positive
and satisfies the equation. Consequently a coefficient admits a positive
integral solution exactly when it is 1 or 3.

This is an independent formalization of classical mathematics, extending the
coefficient-3 descent found in the inspected upstream work to all positive
integral coefficients. It is not a new mathematical theorem, a priority claim,
a proof-length claim, or a solution to the Markov uniqueness conjecture.
There is one research target, `MarkovHurwitz.generation_iff`; all other results
are supporting proofs, consequences, or its interface to the source problem.

For an ordered solution, the other quadratic root is positive. The equation
implies `kx≥3`. Evaluating the quadratic at the middle coordinate gives
`f(y)=x²+(2-kx)y²≤0`. If `y<z`, the other root is at most `y` and strictly
smaller than `z`. If `y=z`, equality forces `x=y=z` and `kx=3`, yielding the
two seeds. Strong induction on the sum of the coordinates proves completeness.

The exact source problem asks whether the largest entry determines a normalized
coefficient-3 triple. Tree generation alone does not prove this. The package
formally proves an equivalence using the unchanged source predicate
`OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple`,
and retains a type-only guard of the original root conjecture. It never uses
that unproved root as a theorem.

The imported statement is credited to @Tchikrazi. Upstream R1 is credited to
@Jakeybakeypants. The prime-power uniqueness proofs by @mattdorman (#163861)
and @7fff-zip (#163921) contain richer coefficient-3 tree constructions and
prove special uniqueness results beyond the present theorem. Those results
are not claimed here. See `COMPARISON.md` for exact revisions and validation.

Reproduce with Lean 4.33.1, the root-level pinned manifest, `lake exe cache get`,
`LEAN_NUM_THREADS=1 lake build`, and the audit commands in the Chinese README. Seven public
entry points are checked for transitive axioms restricted to `propext`,
`Classical.choice`, and `Quot.sound`. Real local logs and source hashes are
included. No empty-cache local run or unobserved CI result is claimed.
Publication is to the user's personal repository only; no upstream PR is required.
