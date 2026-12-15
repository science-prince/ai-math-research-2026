# Further constraints on hypothetical odd solutions

These are separate from the independently audited five-prime obstruction. The original existence question remains open here.

- [Weighted support thresholds](MSE-3779447-weighted-audit.zip): with no prime below the indicated threshold dividing `N = σ(x²)`, the number of distinct prime factors is at least 6, 10, 17, 1024 for thresholds 5, 7, 11, 97 respectively. The threshold itself need not divide N. The proof combines a support-dependent multiplicative bound and rigorous tails with two independently replayed exact-arithmetic implementations. This is not a Lean proof.
- [Least-prime growth](MSE-3779447-least-prime-growth.zip): paper bounds for hypothetical solutions as the least prime divisor Q of N tends to infinity, including `ω(N) ≥ li(Q²) − O(Q² exp(−0.6√log Q))` and `log N > (1+10⁻¹⁵) Q²` for sufficiently large Q. No practical threshold is asserted.
- [Uniqueness of the prime-power source](MSE-3779447-source-unique-Lean.zip): a separately kernel-checked Lean 4.33.1 arithmetic lemma for a prime `t ≥ 7`, showing uniqueness of the source of `p²+p+1 = 3t^a` with positive exponent. This checks one ingredient, not the whole five-prime result or the threshold theorems.

None of these is a new official submission.
