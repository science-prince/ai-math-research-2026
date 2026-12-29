# Mathematical Derivation: `oeis-a229110.R3` (Euler + Odd-Square + 21-Prime Reduction)

- **Problem**: OEIS A229110 (`https://lefttosolve.com/p/oeis-a229110`)
- **Target**: `type_of% @OMA.S_oeis_a229110.main` (strictly strengthens both existing `R1` and `R2` on `main`).

## Unconditionally Proved Inside `R3`
1. **Complete even case & odd equivalence**: proves `a229110 n = 0 ↔ n = 1 ∨ Hemiperfect n` for all even $n \ge 1$, and reduces all odd $n > 1$ to `¬ n ∣ sigmaFun n`.
2. **Euler's Theorem for Odd Perfect Numbers ($k = 2$)**: every odd perfect number satisfies $n = p^e m^2$ with $p$ prime, $p \equiv e \equiv 1 \pmod 4$, $\gcd(p, m) = 1$, and $\omega(n) \ge 3$ (since $\frac{3}{2}\cdot\frac{5}{4} = \frac{15}{8} < 2$).
3. **Odd-Square Theorem for Odd $k \ge 3$**: if $n, k$ are odd and $\sigma(n) = kn$, then $\sigma(n)$ is odd, so $n = m^2$ is an odd perfect square and $\omega(n) \ge 8$ (since $\prod_{p \in \{3..19\}} \frac{p}{p-1} < 3$).
4. **21-Prime Lower Bound for Even $k \ge 4$**: if $n$ is odd and $\sigma(n) = kn$ with even $k \ge 4$, then $\omega(n) \ge 21$ (since $\prod_{p \in \{3..73\}} \frac{p}{p-1} < 4$, verified via `decide +kernel`).
