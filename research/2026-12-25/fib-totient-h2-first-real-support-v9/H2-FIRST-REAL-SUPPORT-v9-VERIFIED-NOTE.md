# First actual residual support (n=4531, m=4532) — verified H2 ingredient

Lean 4.33.1, trust=0, threads=1, warnings as errors: EXIT0, no guard, 17.806 s, max aggregate sampled RSS 3,340,748 KiB. All 35 named audits use only standard axioms or none. The 15-bit fast-doubling evaluation is proved equal to Nat.fib in its range, and the cofactor/gcd wheel checks are proved equivalent for the fast evaluation.

The theorem actual4532_small_support verifies **exactly** the seven prime divisors {3,43,89,199,307,619,1031} of F4532 up to 12,001; this uses the actual arithmetic checks, not an assertion of factorization. The capped cofactor, listed primes, exact fixed LCM coprimality, width, power cap and small integer gap all pass. This is the first real lower-side prime-support theorem in the residual table. The separate totient inequality and all-row Lean/stock proof are not claimed by this packet.
