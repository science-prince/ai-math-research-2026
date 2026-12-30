# Effective absolute box for the cubic leaf

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

[Proof](AbsoluteLaurentDirect.md): the norm identity is a power of a single fully split principal prime ideal in a cubic field. The linked real and complex embeddings make the resulting unit relation a weighted form in two real logarithms. Laurent's Theorem 2 gives an absolute bound on the cubic base, and Louboutin's regulator estimate bounds the exponent when the base is large.

For the outstanding **even** scope of `mse-3202090.R1.H2.R3.H1`, the prior verified intervals and the new upper bounds leave only:

- `10^10 < q < 18,108,570,376,000`;
- `33,058 < m < 3*10^21`;
- the previously imposed prime, parity, and congruence restrictions.

The box has **not been checked**. This is a paper-only necessary restriction, not a proof of the registered hypothesis, not a formalization and not an official submission. `python3 -B AbsoluteLaurentConstants.py` replays the exact rational parameter and endpoint arithmetic; it does not validate or replace the cited number-theory theorems. [Actual stdout](AbsoluteLaurentConstantsActual.log); [independent review](IndependentReview.md).
