# Strict Fibonacci neighbor-scalar proof

For prime p>5 take χ=5^(⌊p/2⌋) modulo p. We compiled the exact lemmas:
* if χ=1, then p divides F(p−1) and F(p)=1 modulo p;
* if χ=−1, then p divides F(p+1) and F(p+2)=−1 modulo p;
* if a large prime divides a Fibonacci value at an odd index, that prime is 1 mod 4.

The first two conclusions preserve the **value at the following entry**, not only the vanishing entry. Let w²=w+1 in the quadratic algebra and δ=2w−1. Since δ²=5, ordinary characteristic-p Frobenius gives δ^p=χδ and 2w^p=1+χδ. The two Fibonacci coefficients of w^p then give 2F(p−1)=1−χ and F(p)=χ modulo p. The adjacent pair follows by the recurrence. This is a base-field-output version of classical rank/period results; see [Vinson 1963](https://www.fq.math.ca/Scanned/1-2/vinson.pdf), Theorem 2 and Lemma 3. The exact proof will be reused with our already verified half-rank scalar and conditional congruences, rather than credited as an original Fibonacci identity.

Lean 4.33.1 trust=0 and warnings as errors, one bounded core: EXIT0 in 7.0906 s, peak 2,203,112 KiB, no guard or diagnostics, all three theorem audits using only conventional axioms. No new complete comparisons or official verifier result. The step connecting χ to p mod5 and the end-to-end explicit n=23869 certificate are still separate.
