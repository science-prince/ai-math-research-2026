# Left to Solve: A020495, MSE 158293 and A004061 stage results

None of the original conjectures is solved by this archive. The Lean results below were independently replayed with the pinned Lean 4.33.1 kernel and leanchecker. Candidate reductions use local mirrors of official definitions; this replay is not the official verifier.

## Original item 16: [OEIS A020495](https://lefttosolve.com/p/oeis-a020495)

Three standalone Lean modules verify finite-product identities, the logarithm error estimate, and a dilation lemma. In particular, after assuming positive pointwise limits of the finite Euler products, a diagonal ratio tending to 1 is equivalent to the uniform prime-tail subgoal R1.H1. Paper arguments further investigate the single window n < p ≤ n², real quadratic character zeros, and sparse square lifts; they do not prove the required vanishing, and are not claimed as Lean-verified. The complete inner archive and its exact finite test program document the distinction.

## Original item 18: [MSE 158293](https://lefttosolve.com/p/mse-158293)

The collision subgoal R1.H2 is equivalent to two balance conditions in each fixed triadic residue class (residues 0 vs. 2 and 1 vs. 3 modulo 4). It also has an adaptive-depth characterization: for each c > 0 and cutoff N, every sufficiently large sample length K must admit a depth L ≥ N such that E(L,K) ≤ exp(cL). The diagonal term E(L,K) ≥ 2^(L+1)/K prevents arbitrarily large depth from making the criterion vacuous. The original fixed-orbit density is not proved. The forward and inverse finite calculations, reproduced locally, find first full coverage of residues modulo 2²² at prefix length 100,719,256. This finite result does not establish an asymptotic density.

## Original item 19: [OEIS A004061](https://lefttosolve.com/p/oeis-a004061)

For base-five repunits, each prime value gives exactly 1/4 to a weighted sum over ordinary primes grouped by the multiplicative order of 5. The finite decomposition and converse were checked in a local definition mirror (8 modules including a separate sharp threshold test). The paper proof bounds the total off-diagonal mass by 1513/384 < 4 via a uniform two-linear-form sieve; the sieve's finite algebra is checked, not the full analytic bound. Thus the prime-repunit infinitude question is equivalent to divergence of the order-weighted sum, which remains unproved. The paper's typical-index proper divisor bound and the separately reproduced 19-entry regression audit do not certify the OEIS probable primes. The inner archive and independent replay log state exact verification scope.

## Reproduction

The three inner ZIPs contain proofs, source acknowledgements, hash manifests and replay scripts. Extract each separately, use the pinned prebuilt Mathlib and Lean 4.33.1, verify SHA256SUMS, and run replay.sh. The MSE 158293 finite calculation also uses g++ and GMP. Independent MSE 158293 and A004061 replay logs are included. Local check outcomes: A004061 8 modules including the supplemental threshold; A020495 3 standalone modules plus isolated mirror/candidate, 9 standard-axiom audits; MSE 158293 11 modules, 56 standard-axiom audits, and exact finite replay.

The official-statement import and current reduction slot must be checked before considering official submission. No upstream PR or acceptance is asserted here.


## Upstream submission update (2026-12-17)

Personal archive [#210](https://github.com/science-prince/ai-math-research-2026/pull/210) is merged. The related A020495 diagonal-ratio reduction was filed as [official PR #303346](https://github.com/lefttosolve2/open-math-agents/pull/303346), open at the status check. The archive's isolated-mirror replay is not an official verdict; the submitted file and the archived auxiliary results must be assessed separately. No filing is claimed for the other two research stages.
