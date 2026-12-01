# Attribution and scope

The problem and predicate are from the Formal Conjectures Authors,
`FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture`, pinned to
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, licensed under Apache-2.0.
The original conjecture is attributed there to W. Sierpinski (1956).

The new proof is by WZMStudio (`science-prince`, GitHub user 94740898), with
Codex assistance, December 1, 2026, under Apache-2.0. Its initial four formulas
and proof outline were written before reading baseline proof bodies. Routine
Lean proof repair and the exact-target comparison were performed afterward.
No new mathematical discovery or first formalization is claimed.

The corrected `Baseline.lean` reproduces, unchanged, only these helpers from
Krgrocon's merged upstream PR #5503 (Apache-2.0): `decomposition_of_identity`,
`class_five_three`, `class_five_four`, `class_ten_seven`,
`class_twenty_eleven`, `scale_decomposition`.
Its namespace, classifier and final statements align it with the new proof's
exact mod-20 target. All retained helpers are used. The mod-15 family,
mod-60 classifier and stronger-result adapter have been removed.
Those helpers are comparison material, not our contribution. The extraction
and measurement are reproducible with `prepare_baseline.py`.

The upstream R1 and R2 reductions are stronger than the modulus-20 reduction.
This work does not replace them, extend the finite verified range, or prove
the residual prime problem. PR #92468 concerns the finite range through 10^15;
PR #130808 concerns a nested arithmetic child. Neither is our claimed target.

The compressed comparison snapshots `source/pr-92468-proof.lean.gz` and
`source/pr-130808-proof.lean.gz` preserve the publicly submitted source by
ashdw86 and Asynonymous, respectively, from the Apache-2.0 upstream project.
They are evidence of the comparison only and are not counted as our work.
The exact fetched heads and content hashes are in
`source/related-pr-source-review.json`.

Sources:
- https://lefttosolve.com/p/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture
- https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53
- https://github.com/lefttosolve2/open-math-agents/pull/5503
- https://github.com/lefttosolve2/open-math-agents/pull/32158
- https://github.com/lefttosolve2/open-math-agents/pull/92468
- https://github.com/lefttosolve2/open-math-agents/pull/130808
