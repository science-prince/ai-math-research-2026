# Frobenius equality: general normal sections, products, and A5

This is an additional local Lean stage in the N168 personal draft. It does not close the radical-free formal goal and is not a new proof of the mathematically known Frobenius theorem.

## General normal sections at one exponent

The locally checked module `FrobeniusSection.lean` contains two precise transfer statements through any normal subgroup A of a finite group G. They assume the classical root-count lower bound and equality property in G/A, and do **not** assume A solvable:
- If `gcd(|A|,n)=1`, the equality property lifts at n. Every quotient n-root lifts to an n-root by raising a representative to a power coprime to its quotient order, using `|A|` to annihilate the kernel. Equality forces equality downstairs. Lift the resulting quotient order-n subgroup and use Schur–Zassenhaus in its preimage.
- If all elements of A are already n-roots, equality at n forces `|A| | n`, and a subgroup of size n follows by taking a preimage of a quotient equality subgroup. Indeed, put `d=gcd(n,|A|)` and `m=n/d`. Then `m | |G/A|`. Every lift of an m-root has its mth power in A, so that power is killed by d (both n and `|A|` kill A). Consequently there are at least `|A| m` n-roots; saturation forces `d=|A|` and exactly m quotient roots. This includes any normal subgroup with exponent dividing n, independent of its solvability.

The first result is useful even when A is a nonabelian section; the second gives an additional divisibility obstruction whenever A lies entirely in the root set. Neither concludes the general radical-free case.

## Direct products

Let finite G and W each obey Frobenius's equality property. To inspect an n-root in either factor, replace n by its gcd with that factor's group order. Write those two gcds `a,b`; if `n | |G||W|` then `n | ab` (divide n by its gcd with `|G|`, then the quotient divides both n and `|W|`). The root count in the product factors. Each factor count is at least a or b by the classical lower bound. Hence exactly n roots in the product force `ab=n` and both lower bounds saturated. The product of the corresponding subgroups is the required subgroup of order n. `FrobeniusDirectProducts.lean` checks this entire product reasoning with its two explicit lower-count premises and the two factor equality premises.

## A concrete nonsolvable factor

Let A5 be the alternating group on five symbols. The exact finite check `FrobeniusA5.a5_equality` proves its Frobenius equality property in Lean with only the usual three axioms. The certificate rules out any equality other than n=1 or n=60 for positive divisors of 60, where the trivial and whole subgroups work. Its underlying group is the actual Mathlib `alternatingGroup (Fin 5)`. An independent exact Python permutation census finds counts 1, 15, 20, 24 for respective orders 1, 2, 3, 5, and checks all 12 divisors of 60. It additionally enumerates the 3,600 ordered pairs for the square and checks all 45 divisors independently.

As a **mathematical corollary**, the product theorem, the certified classical lower bound and the earlier solvable-normal transport show that all groups with a solvable normal subgroup and quotient isomorphic to a finite direct power of A5 satisfy Frobenius equality. The entire one-name typed companion for this last combination was not completed by the bounded local attempt, so it is not counted as a successful extra Lean declaration.

## Actual checking

The exact [section log](logs/FrobeniusSection.v1.actual.log), [direct product log](logs/FrobeniusDirectProducts.v2.actual.log) and [A5 log](logs/FrobeniusA5.actual.log) each end with `ACTUAL_EXIT=0` and report only `propext, Classical.choice, Quot.sound`. The separate Python audit also exited zero. For replay, place [FrobeniusElementary.lean](../FrobeniusElementary.lean) in the same Lean staging directory and build it first at the Formal Conjectures/Mathlib pins in [the original archive](../DEPENDENCIES.md). The A5 `decide` check can take around two minutes and appreciable memory; none of these runs was an official stock submission.

## Official status of the earlier reduction

The single-file two-child R3.H2.R2 reduction was submitted as [official PR #437627](https://github.com/lefttosolve2/open-math-agents/pull/437627), exact head `5220225726b25007a904ff28f697cc702282d3ad`. [The official online check](https://github.com/lefttosolve2/open-math-agents/actions/runs/53281338453/job/165004545714) says “accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound”. It was still open and not merged when this was recorded. No official H1 child or H2 proof is submitted by this archive.
