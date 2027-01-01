# MSE-3202090 cubic branch: how the local proof is organized

This guide describes the proof architecture. The immutable typed Lean receipts, not the guide or the numeric cross-checks, determine which cases have actually passed.

## Scope

The exact target is the official leaf `mse-3202090.R1.H2.R3.H1`. In its statement, `p` is one more than `nthRoot 3 (q^m)`, and the assumptions include odd primality, `q < p`, `m ≥ 14`, `Nat.Coprime 3 m`, and the original divisibility and size conditions. `ExactCubicH1.lean` copies that proposition and preserves the credited upstream R2/R3 reductions. The checked `local_test` bridge turns a counterexample to the exact modular claim into `p^3 = q^m + (p-q)`. This does not claim to solve arbitrary exponents or other branches of the original problem.

## External provenance

The official repository has [open verification issue #371155](https://github.com/lefttosolve2/open-math-agents/issues/371155), opened December 26, 2026, linking a different author’s claimed broader solution of the original MSE problem with an additional `OpenAI/math` dependency. It is an issue, not an accepted PR; its description explicitly distinguishes the claim from ordinary stock-checker acceptance, and at the January 1 preflight it had no comments. An exact H1 PR search returned no results and its main proof/reduction paths did not yet exist. The present finite method is independent of that external package. No first-proof-of-the-original-problem claim is made.

## Why a finite search suffices

The older odd-exponent reduction closes the odd case. For the even case the exact modular reductions put a possible base at `q = 25 + 24*j` and `m % 6` in `{2,4}`. The locally verified analytic theorem `Cubic590FullAnalytic.q_upper_even_590` gives `q < 590^3 = 205,379,000`; hence `j < 8,557,458`. The analytic proof works in the cubic order attached to `X^3-X+q`: it lifts `p ≡ ±1 (mod q)`, constructs a nonzero minor, and bounds the same minor jointly across its three embeddings. A certified bound on the denominator loss and the archimedean comparison contradict the normalization once `q ≥ 590^3`. Compared with `645^3`, this removes about 23.5% of the base grid before finite checking. Some retained analytic source comments date to before compilation; the immutable raw terminal receipts report what actually ran.

## How infinite exponent classes are checked

The equation is equivalent to `p^3-p = q^m-q`. For a modulus `l`, the cubic image is the finite set `{a^3-a mod l : a ∈ {0,…,l-1}}`. For known exponent period `D`, a certificate checks that the step `q^D` has a specified small order modulo `l` and tests every resulting value of `q^m-q`. If every value misses the cubic image, the contradiction applies to the entire exponent class, not just to sampled `m`. The coarse classes use `D=360`; cases not settled there are refined to the seven subclasses modulo `2520`. Since there are 120 legal residues modulo 360, the finite obligation contains 840 fine classes.

In every class, checked periodic masks remove composites and bases already excluded by short modular witnesses. The Lean file for the cover proves inclusion of **all** still-retained grid positions in the certificate keys. Separate kernel checks then link those keys exactly to the concrete packet records whose witnesses prove impossibility. A producer in Python and an independently implemented C++ arithmetic checker generate/cross-check data, but neither is trusted as a proof. The cache recovery stores only periodic seed words whose value has separately been proved in Lean. The negative control removes an actual retained key and demonstrates that the checker notices the gap.

## What constitutes completion

The 378- and 588-class archives are exact intermediate results, not solutions. The last stage requires every one of its remaining 36 coarse phase terminals, the exhaustion of the 120 legal coarse classes, and a separate typed Lean receipt for the precise original `H1`. An optional second receipt states the directly useful cubic equation consequence under odd primality, `q<p`, `m≥14`, and `Nat.Coprime 3 m`. The local research environment retains standard axioms only in the terminal declarations. A local multi-module verification is not original stock acceptance, official submission, official merge, or external peer review.
