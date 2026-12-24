# Mathematical Derivation: `oeis-a210531.R1.H2.R1`

## Target (`OMA.R_oeis_a210531_R1.H2`)
For every `n > 3000`, there exists `k < n` such that `Practical (n + k ^ 3)`.

## Unconditionally Proved Structure in `R1`
Proves from first principles the sufficient direction of the **Stewart–Sierpiński theorem** (`practical_of_stewart`):
- **`practical_one`**: `Practical 1`.
- **`sum_divisors_mul_prime_le`**: `σ(a * p) ≤ (p + 1) * σ(a)` for `a > 0` and prime `p`.
- **`practical_mul_prime`**: If `Practical a`, `p` is prime, and `p ≤ σ(a) + 1`, then `Practical (a * p)` (via Euclidean division `m = p * q + r`, disjointness of `sr` and `sq.image (· * p)`, and divisor-set complementation `(a * p).divisors \ s` for the upper half).
- **`practical_mul_prime_pow`**: Inductive extension to `a * p ^ e`.
- **`practical_of_stewart`**: For any `m > 0`, if every prime `p ∈ m.primeFactors` satisfies `p ≤ σ(∏_{q ∈ m.primeFactors, q < p} q^{v_q(m)}) + 1`, then `Practical m`.

## Remaining Hypotheses (`H1`, `H2`)
Eliminates the subset-sum quantifier `Practical (n + k ^ 3)` completely (exact equivalence, zero false strengthening) and splits `n > 3000` into the two distinct 2-adic regimes:
- **`H1`**: `n % 4 = 2` (rigid regime where `v_2(n + k^3) = 1` and `3 ∣ n + k^3` are forced).
- **`H2`**: `n % 4 ≠ 2` (higher 2-adic valuations accessible).
