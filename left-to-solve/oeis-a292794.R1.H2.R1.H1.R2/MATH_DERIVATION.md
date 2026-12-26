# Mathematical Derivation: `oeis-a292794.R1.H2.R1.H1.R2`

## Target (`OMA.R_oeis_a292794_R1_H2_R1.H1`)
For `n ≥ 4` and prime `p` with `n < p ≤ n²` and `F_p ≤ fibLcm n`, `¬ (fibLcm n ≡ F_{p-1} [MOD F_p])`.

## Unconditionally Proved Structure in `R2` (Distinct from `R1` on `main`)
1. **Sharpened LCM-halving cutoff (`le_sum_upper_half_of_fib_le`, `eight_mul_sum_upper_half_le`)**: Proves `fibLcm n = (Icc (n/2+1) n).lcm Nat.fib ≤ Nat.fib (∑ k ∈ Icc (n/2+1) n, k)`, dropping the `+ 1` from `R1` and establishing `p ≤ ∑_{k=n/2+1}^n k` with `8 ∑ k ≤ 3n² + 6n`.
2. **Coprime Fibonacci divisor saving (`coprime_fib_divisors_saving`)**: For `n ≥ 14`, proves `(2^{c₃-1} · 3^{c₄-1} · 5^{c₅-1} · 13^{c₇-1}) · fibLcm n ∣ ∏_{k=n/2+1}^n F_k`.
3. **Cassini quadratic-residue constraint (`fib_dvd_fibLcm_sq_add_one`)**: From Cassini's identity `F_{p-1} F_{p+1} - F_p² = (-1)^p = -1` for odd prime `p`, any solution forces `F_p ∣ (fibLcm n)² + 1`.

## Remaining Hypotheses (`H1`, `H2`)
Splits on the Legendre-symbol residue `p % 5` (distinct from `R1`'s `p % 4`), supplying both the sharpened cutoff and `F_p ∣ (fibLcm n)² + 1`:
- **`H1`**: `p % 5 = 1 ∨ p % 5 = 4` (split primes, `(5/p) = 1`).
- **`H2`**: `p % 5 = 0 ∨ p % 5 = 2 ∨ p % 5 = 3` (`p = 5` or inert primes, `(5/p) = -1`).
