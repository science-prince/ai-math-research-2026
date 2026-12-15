# A one-sided pointwise bound

The [separate paper archive](OEIS-A020495-pointwise-upper-paper.zip) derives `limsup r(n) log n / (√n S(n)) ≤ 6576/833 < 7.9` over nonsquares, with the official conventions for the representation count and ordered singular product. It uses a lower bound on the primitive real Dirichlet L-function logarithmic derivative, retaining near-zero weights, then a change of scale using a nonnegative convolution and a Selberg upper-bound sieve. This does not give a positive lower bound, the limit 1, or finiteness of exceptions. There is no claim that the constant is a record.

The source and analytic steps were reviewed separately. Exact finite sanity checks and the Lean 4.33.1 arithmetic inequalities were independently replayed, not the analytic estimates or their final theorem. This is a personal paper supplement, not an official submission.

Archive SHA-256: `c3c8f6208c33180d98a9c1a1d06573408bebda88d65081dc8dd08314ca6657e7`.
