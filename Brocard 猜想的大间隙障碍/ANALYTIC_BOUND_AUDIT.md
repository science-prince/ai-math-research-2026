# Analytic bridge audit — 2026-12-01

## Scope and verification boundary

The finite charging inequalities are kernel-checked in [AllResults.lean](AllResults.lean).
This file checks the mathematical substitution into an external analytic theorem.
Neither that analytic theorem nor the Big-O deductions below are formalized in Lean here.
These deductions reconstruct an existing approach; no mathematical novelty is claimed.

## Primary source checked

Olli Järviniemi, *On large differences between consecutive primes*,
arXiv:2212.10965v2, revised 29 December 2022, Theorem 1.1:

- Abstract/version record: https://arxiv.org/abs/2212.10965
- Full theorem (Theorem 1.1): https://arxiv.org/html/2212.10965v2
- The upstream HTML snapshot is not bundled; use the versioned primary-source link above.

For each fixed eta > 0, it states

    sum_{r prime in [x,2x], next(r)-r >= sqrt(x)} (next(r)-r)
        <<_eta x^(57/100 + eta).

The important fact is that this is a **sum of gap lengths**, not just a count of gaps.
The work is computer-assisted; its arXiv record includes two C++ ancillary files.
The paper and ancillary computations have not been independently formalized or rerun here.
The preprint is used as an explicitly identified external mathematical input, not a Lean axiom.

The older Heath-Brown exponent 3/5 is described in this source's introduction.
The cited original is *The differences between consecutive primes, V*,
DOI https://doi.org/10.1093/imrn/rnz295. The publisher returned HTTP 403 during
this continuation, so no fresh independent verification of its exact theorem wording is claimed.
The 57/100 derivation below uses Järviniemi's directly checked statement only.

## From dyadic gaps to the canonical mass

Write d(r) = next(r)-r. The Lean function is

    S(X,D) = sum_{r prime <= X, d(r)>=D, r<d(r)^2} (d(r)-1).

Partition its left endpoints r into disjoint dyadic bins [x,2x). In each bin,
`r < d(r)^2` implies `d(r) > sqrt(r) >= sqrt(x)`. Thus every charged gap
meets the threshold of Theorem 1.1; also `d(r)-1 <= d(r)`. Dropping the
additional restriction d(r)>=D only increases the analytic upper bound.
Summing the resulting geometric series gives

    S(X,D) <<_eta X^(57/100 + eta),

uniformly in the extra threshold D. A fixed initial segment contributes only a
constant. A gap whose right endpoint exceeds 2x or X causes no boundary problem:
Theorem 1.1 indexes by the **left prime**, and includes the whole gap.
There is no need to prove that r is close to the failing square interval.

## Exponent conversion

Let F(P) count failed Brocard intervals with P <= p_n <= 2P (P>=3).
The Lean theorem `brocard_failure_count_le_gap_mass` gives

    (P+1) F(P) <= S((2P+2)^2,P+2).

Consequently

    F(P) <<_eta ((2P+2)^2)^(57/100+eta) / (P+1)
         <<_eta P^(7/50+2 eta).

Choose eta=epsilon/2. This is F(P)=O_epsilon(P^(7/50+epsilon)).
The Lean range has inclusive endpoints; overlap at dyadic boundary primes only
increases an upper bound. A further geometric summation over prime ranges yields
the same exponent for the total number of failures with 3<=p_n<=Y.

## What this does not establish

- A bound by a positive power of Y does not imply zero failures, or even finitely many.
- The Big-O constant and cutoff have not been made explicit here.
- The small-mass sufficient condition in Lean needs S((U+2)^2,P+2)<P+1.
  The stated estimate has scale P^(1.14+epsilon), which cannot establish that
  inequality uniformly as P grows. It bounds exceptional counts instead.
- This route therefore still does not prove eventual or universal Brocard.
- Ferreira's claimed eventual result is not used; its declaration remains a
  proof placeholder in the supplied formal-conjectures statement.

The main unresolved requirement is control of **every** potential exceptional
interval, or an independent reason why the allowed exceptional set is empty.
