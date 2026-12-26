# Mathematical Derivation: `opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2.R1`

- **Target Problem**: `opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2` (9 pts)
- **URL**: https://lefttosolve.com/p/opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2
- **Origin**: Buchholz–MacDougall Conjecture (Open Problem Garden: https://www.openproblemgarden.org/op/quartic_rationally_derived_polynomials)
- **Status**: Open conjecture slice ($c > 0$, $3 \nmid d$). Exhaustive search found no counterexample for $d \le 2200$ (89,180 primitive sphere solutions) or $d_0 \le 20000$ ($g = 1$). The tuple $(1,1,1,1,1,1,1)$ satisfies all algebraic/parity/primitivity/$3 \nmid d$ congruences, showing no pure modular obstruction exists at any prime power.

## Proven Structural Reductions (`main : H1 → H2 → parent.H2`)

1. **Coordinate 3-adic Exclusion (`three_not_dvd_coords`)**:
   From $x_1^2 + x_2^2 + x_3^2 = 3 d^2$ and $3 \nmid d$, none of $x_1, x_2, x_3$ is divisible by $3$ (if $3 \mid x_i$, the remaining two squares sum to $0 \pmod 3$, forcing all three divisible by $3$, hence $9 \mid 3 d^2 \implies 3 \mid d$).

2. **Archimedean Bounds (`archimedean_bounds`)**:
   From the reverse triangle inequality $x_1 + x_2 < x_3$ and $x_1^2 + x_2^2 + x_3^2 = 3 d^2$:
   - $3 d^2 < 2 x_3^2$, and
   - $2 (x_1 x_2 x_3)^2 < d^6$ (proved by exact polynomial factorizations on $x_3^2 \le 2 d^2$ and $2 d^2 < x_3^2 < 3 d^2$).

3. **Elimination of Auxiliary Denominator $e$ (`eliminate_ellipse_den`)**:
   Dividing $(e, y_1, y_2)$ by $g = \gcd(\gcd(|y_1|, |y_2|), e)$ yields primitive $(e', v_1, v_2)$ with $v_1^2 + v_1 v_2 + v_2^2 = 3 e'^2$. Any prime $p \mid \gcd(e', |v_1 v_2 (v_1 + v_2)|)$ must divide $v_1$ and $v_2$, contradicting primitivity. Hence $\gcd(e', |v_1 v_2 (v_1 + v_2)|) = 1$, forcing $e'^3 \mid d^3 \implies e' \mid d$. Scaling by $q = d / e'$ completely eliminates $e$, giving $(u_1, u_2) \in \mathbb{Z}^2$ with:
   $$u_1^2 + u_1 u_2 + u_2^2 = 3 d^2, \qquad |u_1 u_2 (u_1 + u_2)| = 2 x_1 x_2 x_3.$$

4. **Exact $(k, n)$ Parametrization (`extract_kn_params`)**:
   Among $u_1, u_2, -(u_1 + u_2)$, pick the unique even element $2 s$ and set $k = |s|$. Because $2 x_1 x_2 x_3 \equiv 2 \pmod 4$, $k$ is odd and $k > 0$. Writing $a - b = 6 r$ with $m = |r|$ gives $d^2 = k^2 + 3 m^2$; mod 8 forces $4 \mid m$, so $m = 4 n$ and:
   $$d^2 = k^2 + 48 n^2, \qquad x_1 x_2 x_3 = k \cdot |k^2 - 144 n^2|, \qquad 0 < k, \; \mathrm{Odd}(k), \; 3 \nmid k, \; 0 < n.$$
   ($n = 0$ is ruled out by $2 (x_1 x_2 x_3)^2 < d^6$.)

5. **Exact 3-adic Rigidity (`mod_243_rigidity`)**:
   Using the identity $k(k^2 - 144 n^2) - \varepsilon d^3 = (k - \varepsilon d)(2k + \varepsilon d)^2$ for $\varepsilon \in \{\pm 1\}$ with $3 \mid (k - \varepsilon d)$:
   - If $3 \mid n$: $27 \mid (k - \varepsilon d)$ and $3 \mid (2k + \varepsilon d)$, giving $243 \mid (x_1 x_2 x_3 \mp d^3)$.
   - If $3 \nmid n$: $3 \mid (k - \varepsilon d)$ and $9 \mid (2k + \varepsilon d)$ (verified via `ZMod 3` + `decide +kernel`), again giving $243 \mid (x_1 x_2 x_3 \mp d^3)$.

6. **Prime Obstructions (`seven_not_dvd` & `prime_mod12_11_not_dvd`)**:
   - $7 \nmid d$ (via `ZMod 7` + `decide +kernel` contradicting primitivity).
   - For every prime $p \equiv 11 \pmod{12}$, $p \nmid d$: quadratic reciprocity gives $\left(\frac{-3}{p}\right) = -1$, forcing $p \mid k \implies p \mid x_1 x_2 x_3$, and $p \equiv 3 \pmod 4$ then forces $p \mid x_1, x_2, x_3$, contradicting $\gcd(x_1, x_2, x_3, d) = 1$.

7. **Disjoint Exhaustive Split (`H1` vs `H2`)**:
   Since $x_1 x_2 x_3 > 0$, $k \ne 12 n$, cleanly splitting into:
   - **`H1`**: $12 n < k$ and $x_1 x_2 x_3 = k(k^2 - 144 n^2)$,
   - **`H2`**: $k < 12 n$ and $x_1 x_2 x_3 = k(144 n^2 - k^2)$.
