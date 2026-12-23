# Mathematical Derivation: `OeisA38552.mod_24_of_isA038552.R1.H3.R1.H1.R1`

## Target Statement (`OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1.H1`)
For all $h, k, u, v, d \in \mathbb{N}$ with $\operatorname{Squarefree}(k)$, $\operatorname{HasClassNumber}(k, 2h)$, $k \equiv 7 \pmod 8$, $u, v$ odd and coprime, $u + v = 2^{h+2}$, and $u v = k d^2$, there exists a squarefree $m > k$ with $\operatorname{HasClassNumber}(m, 2h)$.

## Structural Reduction Proved in Lean 4
1. **Sharp AM-GM Upper Bound ($k \le 4^{h+1} - 1$)**:
   Since $u, v$ are odd and coprime with $u + v = 2^{h+2} \ge 4$, we have $u \ne v$ and thus $|u - v| \ge 2$. From $(u+v)^2 = 4uv + (u-v)^2$ we obtain $4uv \le 4 \cdot 4^{h+1} - 4$, so $u v \le 4^{h+1} - 1$. Since $u, v \ge 1$, we have $d \ge 1$, hence $k \le k d^2 = u v \le 4^{h+1} - 1$.
2. **Unconditional Elimination of $h = 0$**:
   For $h = 0$, $k \le 4^1 - 1 = 3$ contradicts $k \equiv 7 \pmod 8$.
3. **Complete Finite Classification for $h = 1, 2$**:
   - $h = 1$: $k \le 15$ and $k \equiv 7 \pmod 8 \implies k \in \{7, 15\}$.
   - $h = 2$: $u + v = 16$ with $u, v$ odd forces $u v \in \{15, 39, 55, 63\}$. Since $k$ is squarefree ($9 \nmid k$) and $k \equiv 7 \pmod 8$, $k \in \{7, 15, 39, 55\}$.
   This collapses all $h \le 2$ cases to 6 concrete class-number values (`H1`).
4. **Exact Coprime Squarefree-Square Factorization ($h \ge 1$)**:
   Setting $d_1 = \gcd(u, d), d_2 = \gcd(v, d)$, coprimality $\gcd(u, v) = 1$ yields $d_1^2 \mid u$, $d_2^2 \mid v$, and $d_1 d_2 \mid d$. Writing $u = k_1 d_1^2, v = k_2 d_2^2, d = d_1 d_2 r$ gives $k_1 k_2 = k r^2$; any common divisor $g \mid \gcd(r, k_1)$ satisfies $g d_1 \mid \gcd(u, d) = d_1 \implies g = 1$, forcing $r = 1$. Hence:
   $$u = k_1 d_1^2, \quad v = k_2 d_2^2, \quad k = k_1 k_2, \quad d = d_1 d_2, \quad \gcd(k_1, k_2) = 1,$$
   with $k_1, k_2, d_1, d_2$ all odd and $k_1 + k_2 \equiv k_1 d_1^2 + k_2 d_2^2 = 2^{h+2} \equiv 0 \pmod 8$.
5. **Clean Structural Split for $h \ge 3$**:
   - `H2` (unsplit, $k_1 = 1$ or $k_2 = 1$): $a^2 + k b^2 = 2^{h+2}$ with odd coprime $a, b$ and $k \le 4^{h+1} - 1$.
   - `H3` (composite split, $k_1 > 1, k_2 > 1$): $k = k_1 k_2$ with $\gcd(k_1, k_2) = 1$, $k_1 + k_2 \equiv 0 \pmod 8$, $k_1 d_1^2 + k_2 d_2^2 = 2^{h+2}$, and $k_1 k_2 \le 4^{h+1} - 1$.
