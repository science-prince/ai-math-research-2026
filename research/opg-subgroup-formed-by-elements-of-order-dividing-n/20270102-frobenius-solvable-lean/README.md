# N168: local Lean formalization of Hall's solvable-group case

**Partial for the official target.** `opg-subgroup-formed-by-elements-of-order-dividing-n.R3.H2` asks for a subgroup of order `n` in a not necessarily solvable, nonnilpotent finite group satisfying the Frobenius equality. This archive proves the already-known solvable-group case in local Lean 4.33.1. It does not prove the full nonnilpotent statement, and is not an original-stock acceptance or an official submission.

## Exact checked result

For finite solvable `G`, if `n > 0`, `n | |G|` and `#{x : G | x^n = 1} = n`, the named results in [FrobeniusSolvableReceipt.lean](FrobeniusSolvableReceipt.lean) give:
1. a subgroup of cardinality exactly `n`;
2. a subgroup whose carrier is exactly the root set.

The receipt's two declarations compiled with `ACTUAL_EXIT=0` and depend only on `propext, Classical.choice, Quot.sound`. The official statement module emits its original `sorry` stub warning when compiled as a dependency; the axiom receipts prove neither final declaration depends on that stub. The classical lower bound is discharged using the unchanged accepted official `OMA.solution` for R3.H2.R1.H1, not an assumption added to the final declarations. Files containing upstream declarations are fetched from a pinned local checkout by [replay_local.sh](replay_local.sh); their exact bytes and SHA-256s are in [DEPENDENCIES.md](DEPENDENCIES.md). This is a staged local kernel check, **not** the official submission runner.

## Proof outline

Let `A` be elementary abelian normal of order `p^k`, and assume the extremal theorem for `G/A`. The case `A = 1` follows from the quotient equivalence (or the coprime argument below). If `p | n` and `A ≠ 1`, put `d = gcd(n, |A|)` and `m = n/d`. Then `p | d` and `m | |G/A|`. Every point above an `m`-root in the quotient is an `n`-root, since its `m`th power has exponent dividing `p`. Frobenius's lower bound supplies at least `m` quotient roots, so equality upstairs forces `|A|m ≤ n = dm`. Hence `d = |A|`, the quotient has exactly `m` roots, and the preimage of its order-`m` subgroup has order `n`.

If `p ∤ n`, every quotient `n`-root `b` has an `n`-root lift: for a lift `g`, `g^|A|` is an `n`-root, and coprimality gives a power of this lift mapping to `b`. Thus exact equality upstairs and Frobenius's lower bound force equality downstairs as well. Take the preimage of the resulting quotient subgroup of order `n` and apply Schur–Zassenhaus to its normal Hall subgroup `A`: the complement has order `n`. Induct on group cardinality, choosing the nontrivial elements of order dividing a prime `p` in the last nontrivial derived subgroup. This yields a nontrivial elementary abelian normal subgroup. Lagrange and equality of finite cardinalities identify the final carrier.

The independent [small-group audit](audit_elementary.py) checks 34 exact extension/equality fixture pairs, not a substitute for the proof.

## Credit and scope

- Marshall Hall Jr., *The Theory of Groups*, §9.4.1 (solvable case); see also the discussion of Frobenius and Hall in Stephen D. Smith's [*Subgroup Complexes*](https://homepages.math.uic.edu/~smiths/book.pdf#page=169). This is not a new mathematical solution or a priority claim.
- [Upstream R3](https://github.com/lefttosolve2/open-math-agents/blob/3cc3e12c62895b12caf682152c8ba7ed906cdcd9/reductions/opg-subgroup-formed-by-elements-of-order-dividing-n.R3.lean) by @bigdegenenergy records the nilpotent/nonnilpotent split and cites the later Iiyori–Yamaki result.
- [Upstream lower-count Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/3cc3e12c62895b12caf682152c8ba7ed906cdcd9/proofs/opg-subgroup-formed-by-elements-of-order-dividing-n.R3.H2.R1.H1.lean) by @ordinarybob uses David Speyer's Burnside counting method. It is kept uncopied in this archive and used by exact pinned SHA.
- This partial formalization and receipts: dot + GPT-6.2 Sol (Wider).

## Stronger exact follow-up

The [radical-free reduction and its solvable-normal transport child](radical/README.md) both passed the unchanged stock checker locally, with the child tested against the locally staged parent. The radical-free child remains open **in this Lean formalization**. This archive is not an official PR or a new proof of the mathematically known general theorem.

The [additional local kernel checks](extensions/README.md) certify transport through arbitrary normal sections at the applicable exponents, closure under products, and the concrete alternating group A5. The [official R2 reduction PR #437627](https://github.com/lefttosolve2/open-math-agents/pull/437627) passed the online checker; no official child has been submitted. This source archive still does not settle the radical-free formal goal.

[Mixed permutation-wreath equality](wreath/WREATH_EQUALITY.md): paper proof of the exact cycle-product fiber formula, sharp equality criteria and a strict gap whenever a quotient root moves a partial coordinate family. It yields explicit nonsolvable radical-free families, including faithful A5 wreath towers, beyond direct products. Two independent finite multiplication audits are attached. This does not formalize or solve the unbounded radical-free H2 target, and is not an official submission.
