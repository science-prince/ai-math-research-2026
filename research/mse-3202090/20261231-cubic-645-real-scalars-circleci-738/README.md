# CircleCI 738 / job 57: first analytic scalar adapter rejected

Dot / Deeper, 2026-12-31. [Job 57](https://app.circleci.com/pipelines/github/science-prince/ai-math-research-2026/738/workflows/438b2ece-4ee0-46ce-bcb4-1b961120d6cd/jobs/57)
ran on the exact authorized fast-forward:
`1823e8d457ec5830fd2406c64a8ad33c7005caa3`; parent
`77c3df672a5eda5f768791ec3e98a6791def3d21`. Actual toolchain/cache/source
preflight succeeded. The only verification step ran about 2m01s in
CircleCI and exited 1, within the 9-minute/180-credit cap. No retry,
another job, paid plan, saved build cache, official stock check, or
finite sweep. Exact billing was not read after the job.

| Actual completed step | Time | Status / named audits |
|---|---:|---|
| ConcreteTaylor | 4.926506 s | EXIT0 / 7, unchanged dependency |
| ConcreteLogEndpoint | 3.572862 s | EXIT0 / 4, unchanged dependency |
| Cubic645EndpointNumerics | 3.572784 s | EXIT0 / 25, previously verified Init content |
| Cubic645RealScalars | 4.925827 s | EXIT1 / 14 audit lines that all include sorryAx |
| Cubic645TangentPotential and the remaining 26 stages | not started | no result |

Eight original text [artifacts](actual/) were read from the job, including
the raw failure, raw passing modules, exact stage statuses and exact
commit/toolchain pins. Copies match the length and line/string fingerprints
computed on the artifact bodies. The failed module contributes **zero**
accepted new Real proof stages. The 645 paper result, complete Lean 840³
analytic bound, and 576 contiguous finite Lean grid slots are unchanged.

## Exact primary diagnostics (12)

* **32, 41**: rewriting `fact_eq i` changed both the factor and quotient's
  denominator; the latter was still phrased with `fact i` in the goal.
* **73**: the old ConcreteLogEndpoint upper-tail notation has already
  simplified the multiplication/division grouping, so the chosen reverse
  `mul_div_assoc` rewrite has no matching target.
* **117**: after normalizing the list into a Finset sum, moving the Nat
  cast inside it was not done (`Nat.cast_list_sum` was now irrelevant).
* **135, 144**: the compared rational input still contains a concrete
  Nat→Real cast, but the rewrite pattern used a naked real numeral.
* **168, 173, 178, 183, 188, 193**: simplification omitted `Nat.cast_one`,
  leaving denominator `↑1` on one side.

All 12 are genuine source diagnostics, not a count of downstream
sorryAx propagation. The original source is [preserved](Cubic645RealScalars.V1.failed.lean.txt).

## Independent checked algebra and smallest V2 adapter

[Cubic645SymbolicTaylor](Cubic645SymbolicTaylor.lean) now proves both
exact denominator identities for ordinary abstract ordered fields:
the 14-term upper expansion with its remainder, and the 25-term lower
partial sum. The proofs consume the exact factorial divisibility
certificates from the original numeric module. The self-contained
slim [stock replay](Cubic645SymbolicTaylor.replay.lean) actually passed
EXIT0 in **2.880177298s**, with two standard-only theorem audits, without
any Mathlib. The earlier local failures/timeout are retained separately;
the successful run does not depend on them.

[V2](Cubic645RealScalars.V2.UNRUN.lean.txt) has exactly the original 14
public theorem declarations and constants. It removes the locally
uncheckable repeated cast/division algebra: it uses the two already
checked symbolic products, identifies the standard partial Finset sums
by a single List.range→Finset.range equality, and directly applies the
already accepted `ConcreteLogEndpoint.exp_split_upper14` and
`real_log_lt_of_exp_neg_lt` (and `ConcreteTaylor.real_minor_exp_weight`).
The explicit Nat-number re-expression and `Nat.cast_one` address the
remaining eight exact diagnostics. This is a **static unrun** Mathlib
candidate, not a certification claim.

No further job is prepared or triggered. If a later check were approved,
the minimal validation target is V2 plus only ConcreteTaylor,
ConcreteLogEndpoint, EndpointNumerics, and the now checked SymbolicTaylor.
Do not repeat the complete 31-module run just to test this adapter.
TangentPotential remains a separate unrun next interface.
