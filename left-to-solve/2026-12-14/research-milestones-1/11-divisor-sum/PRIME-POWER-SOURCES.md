# Prime inputs and distributed prime-power sources

The [Lean replay archive](MSE-3779447-prime-power-sources-Lean.zip) excludes all odd prime inputs x = p. It also shows that, for a hypothetical odd prime-power input x = p^k, no individual exact factor q^e of N = σ(x²) supplies all of p^k through σ(q^e); at least two distinct prime bases must contribute a factor of p. This does not exclude a distributed solution with k ≥ 2 or settle the original existence question.

Seven modules were independently rebuilt and checked by Lean 4.33.1 and leanchecker. The verified statement uses a list of distinct positive prime powers and the product of their geometric sums. The ordinary divisor-sum interpretation is justified in the accompanying paper explanation; its Mathlib ArithmeticFunction.sigma bridge is not formalized. This is a personal research supplement, not an official result.

Archive SHA-256: `29ba52bdbf1ea036d0ce081c2049bb64b774850c96a72d172e2484c516d953e9`.
