# Mathematical Derivation: `oeis-a281292.R1.H2.R1`

## Target Proposition
In `OMA.R_oeis_a281292_R1`, the open tail `H2` states:
> For every natural number $n > 500$, there exist $x, y \in \mathbb{Z}$ such that $n = |x| + |y|$ and $x^2 + y^2 \in \mathrm{A281292}$, where $m \in \mathrm{A281292}$ iff $m$ is squarefree and has a unique representation $m = u^2 + v^2$ with $0 \le u \le v$.

## Unconditional Structural Theorems Proved in Lean 4

1. **`prime_inA281292`**: Every prime $p = a^2 + b^2$ ($0 \le a \le b$) lies in `InA281292`.
   - *Squarefreeness*: If $q^2 \mid p$, primality forces $q^2 = 1$ (so $q = 1$) or $q^2 = p$ (impossible since $q \mid p \implies q \in \{1, p\}$ and $p \ge 2$).
   - *Uniqueness* (elementary Brahmagupta-Fibonacci proof, avoiding Gaussian integers): If $u^2 + v^2 = a^2 + b^2 = p$ with $u \le v$ and $a \le b$, then
     $$(av + bu)(au + bv) = p(uv + ab),$$
     so $p$ divides either $av + bu$ or $au + bv$. Combined with the Brahmagupta-Fibonacci identities
     $$(av + bu)^2 + (au - bv)^2 = p^2, \qquad (au + bv)^2 + (av - bu)^2 = p^2,$$
     the divisible factor lies in $[1, p]$ and hence equals $p$, forcing the complementary difference to vanish ($au = bv$ or $av = bu$). Multiplying through yields $p u = p b$ (forcing $a = b = u = v$) or $p u = p a$ (forcing $u = a, v = b$).

2. **`two_mul_prime_inA281292`**: For every odd prime $p = k^2 + d^2$ ($0 \le d < k$), $2p = (k - d)^2 + (k + d)^2$ lies in `InA281292`.
   - *Squarefreeness*: If $q^2 \mid 2p$, then $p \nmid q$ (else $p^2 \mid 2p \implies p \le 2$), so $p$ divides the cofactor and $q^2 \mid 2$, forcing $q = 1$.
   - *Uniqueness*: Any $u^2 + v^2 = 2p$ with $u \le v$ forces $u \equiv v \pmod{2}$. Setting $r = (v - u)/2$ and $s = (v + u)/2$ gives $r \le s$ and $r^2 + s^2 = p$. By `prime_two_sq_unique`, $(r, s) = (d, k)$, hence $(u, v) = (k - d, k + d)$.

## Reduction to Pure Prime-Value Hypotheses
Splitting $n > 500$ by parity eliminates `Squarefree`, `ExistsUnique`, `Int`, absolute values, and `InA281292`:
- **`H1` (Odd $n = 2k + 1$, $k \ge 250$)**: $\exists a \le k,\; (a^2 + (2k + 1 - a)^2).\mathrm{Prime}$. Take $x = a$, $y = 2k + 1 - a$.
- **`H2` (Even $n = 2k$, $k \ge 251$)**: $\exists d < k,\; (k^2 + d^2).\mathrm{Prime}$. Take $x = k - d$, $y = k + d$, so $|x| + |y| = 2k$ and $x^2 + y^2 = 2(k^2 + d^2)$.

Both `H1` and `H2` were numerically verified with 0 failures across $250 \le k \le 2000$ ($251 \le k \le 2000$ for `H2`).
