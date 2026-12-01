# Scope and comparison

The independent target is complete generation of positive solutions of
`x²+y²+z²=kxyz` for arbitrary positive integer `k`. The mathematical result and
Vieta descent are classical. The contribution is an independent Lean proof of
this coefficient-uniform classification and an exact bridge to the selected
Left to Solve problem. No mathematical novelty, first-formalization, or shorter-proof claim is made.

| Material | Inspected revision and attribution | Covered result | Relation to this package |
|---|---|---|---|
| Source statement | main `14b7c849dae93e60ba1dda429d57581add9321ff`, original @Tchikrazi PR #2063 | Largest coordinate determines a normalized coefficient-3 triple | Retained byte-for-byte, with original import and namespace; only its type and predicate are used |
| Merged R1 | same main, @Jakeybakeypants PR #89518 | Coefficient-3 descent, pairwise coprimality, congruence restrictions, reduction into H1/H2/H3 | Already contains Vieta descent; the present work does not claim that method as new |
| H1 proof | @mattdorman PR #163861, `45378eabf670959e36cbfd0eae026a39aab39e8d` | Odd-prime-power largest-entry uniqueness, characteristic-number binary tree | Stronger uniqueness statement in a restricted coefficient-3 setting; not superseded by this package |
| H2 proof | @7fff-zip PR #163921, `ee1c2fc7500cc8a4d94a29c05d84f0e50ae24216` | Twice-odd-prime-power uniqueness; `OMA.MarkovTwicePrimePower.complete` generates normalized coefficient-3 triples with largest entry above 2 | Already has a tree-completeness theorem; our additional scope is arbitrary positive coefficients and their two seed orbits |

The H1 and H2 PRs were open at inspection. Their GitHub metadata is preserved
in `source/pr-*.json`; open/merged state is separate from local validity.
`verify_comparison.py` compiles the unmodified source bodies with appended axiom
queries in an isolated output directory under the public mutex. Its actual
`verification/comparison-verdict.json` and logs are the evidence for local
acceptance, not a fabricated platform verdict. This package imports neither
R1 nor these H1/H2 proofs.

The local comparison run completed at 2026-12-01 13:36:26 UTC: all three
source files compiled with exit code 0. The R1 coprimality theorem and reduction,
H1 proof, and H2 tree-completeness theorem and proof all had only the permitted
three axioms. This is an observed local result, not an upstream CI claim.

For `k=3`, our generation theorem alone adds no new uniqueness case. For
arbitrary `k`, it proves that every positive solution comes from exactly one
of the two **coefficient families**, and that no other positive coefficient
has a solution. It does not assert uniqueness of paths or uniqueness of the
largest coordinate, even within one family. This distinction is essential.

The independently written proof was saved before retrieving the actual main
reduction and PR proof bodies. Search descriptions already disclosed existing
descent and tree completeness, so no claim of ignorance of these ideas is made.
Both inspected PRs use Frobenius characteristic numbers and cite Zhang,
arXiv:math/0606283; none of their characteristic-number arguments or code is
used in `Proof.lean`.

The comparison is scoped to the current selected upstream sources and the
two relevant valid proof submissions, not an exhaustive survey of all public
Lean repositories. This work claims a concrete parameter generalization in
that comparison, not global priority.

The classical mathematical scope is independently corroborated by primary
mathematical publications/author manuscripts: Arthur Baragar, *The Markoff–Hurwitz
Equations over Number Fields* (2005), introduction, describes generation of
the coefficient-3 solutions; *The Markoff-Fibonacci Numbers*, Fibonacci Quarterly
58(5), December 2020, section 2 (pp. 223–224), explicitly treats arbitrary
positive integer coefficients and concludes only 1 and 3 are possible.
Michel Waldschmidt's author-hosted *On Markoff Numbers* seminar slides of
January 9, 2024, slides 49–50, also state `K₃={1,3}` and the solution-tree context.
The independently obtained descent here was not derived by copying those
texts; these references were checked after the first Lean proof had passed.
Bibliographic URLs are in `source/literature.json`.

Source links:

- <https://github.com/lefttosolve2/open-math-agents/pull/2063>
- <https://github.com/lefttosolve2/open-math-agents/pull/89518>
- <https://github.com/lefttosolve2/open-math-agents/pull/163861>
- <https://github.com/lefttosolve2/open-math-agents/pull/163921>
