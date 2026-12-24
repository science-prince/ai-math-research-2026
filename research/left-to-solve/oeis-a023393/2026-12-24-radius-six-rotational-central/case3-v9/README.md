# Verified case split for the antipodal 28-circle obstruction

The candidate Left to Solve R1.H2.R2 isolates, as H1, a 28-center antipodal exclusion at allowable center radius 5.013. This artifact rules out the entire branch of exactly three boundary-saturated pairs, leaving branches with four, five, six, or seven saturated pairs. It is not a complete proof of H1 or the original seven-radius H2.

The proof derives projective coordinates and shows how to move sufficiently outer radii to 5.013 with no loss of separation. The radius vector can be sorted without changing any pair geometry, even with equal angles or equal radii. The finite checker only trusts three test types: a valid closed radial split, the two-smallest-radii obstruction, or a certified integer assignment dual whose total exceeds one projective turn. Every witness is checked from the exact integer literal. Angle bounds use only the fully Lean-proved quadratic cosine bound and an exact conservative rational upper bound for π. No float, assignment algorithm execution, native decision reduction, or original Monge argument is trusted by Lean.

- 501 tree nodes, 251 leaves (30 two-radius contradictions and 221 cyclic dual contradictions), 51 validated chord/tick rows, and 8,486 directly replayed ordered-pair dual inequalities.
- The strict sorted-case kernel proof and sorting transport each exited 0 under Lean 4.33.1, trust=0, autoImplicit=false, relaxedAutoImplicit=false, warnings-as-errors. The tree check and no-sorted-case result have only the common standard axioms. See the exact exit logs under evidence/.
- The final supplied file uses separate kernel `decide` chunks to limit memory. The final combined file exited 0 with 26 axiom reports, including the exact H1 witness-to-4–7 theorem. It remains a private staged proof, not an official verdict. It does not change or close the parent R1/H2 and none of the remaining strata are declared solved.

Run with the pinned Lean and cached Mathlib, e.g. `lean --trust=0 --threads=1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --stdin < ExactH1Case3.lean`.
