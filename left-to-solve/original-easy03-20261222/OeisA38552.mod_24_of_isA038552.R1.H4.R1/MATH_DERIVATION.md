# Mathematical Derivation: `OeisA38552.mod_24_of_isA038552.R1.H4.R1`

## Target Statement (`OMA.R_OeisA38552_mod_24_of_isA038552_R1.H4`)
For all $n, k \in \mathbb{N}$ and $x, y \in \mathbb{Z}$, if:
- $\operatorname{Squarefree}(k)$,
- $\operatorname{HasClassNumber}(k, n)$,
- $k \equiv 3 \pmod 8$,
- $3 \nmid y$, and
- $x^2 + k y^2 = 4 \cdot 3^n$,

then there exists a squarefree $m > k$ with $\operatorname{HasClassNumber}(m, n)$.

## Structural Reduction Proved in Lean 4
1. **Exact Classification of Base Cases ($n \le 1$)**:
   Since $3 \nmid y$, we have $y \ne 0$ so $y^2 \ge 1$, hence $k \le k y^2 \le x^2 + k y^2 = 4 \cdot 3^n$.
   - For $n = 0$: $k \le 4$ and $k \equiv 3 \pmod 8$ forces $k = 3$.
   - For $n = 1$: $k \le 12$ and $k \equiv 3 \pmod 8$ forces $k \in \{3, 11\}$.
   This reduces all $n \le 1$ instances to the 3 concrete finite checks in `H1`.

2. **3-Adic Valuation Obstruction ($n \ge 2 \implies 3 \nmid k$)**:
   If $3 \mid k$ and $n \ge 2$, then $9 \mid 4 \cdot 3^n$ and $3 \mid x^2$, hence $3 \mid x$ and $9 \mid x^2$, so $9 \mid k y^2$. Since $3 \nmid y$, this forces $9 \mid k$, contradicting $\operatorname{Squarefree}(k)$.

3. **Even Class Number ($n = 2h, h \ge 1$): 2-Adic Parity Descent & Coprime Factorization**:
   Write $4 \cdot 3^{2h} = (2 \cdot 3^h)^2$.
   - **Even branch ($2 \mid y$)**: Reducing mod 2 forces $2 \mid x$. Setting $x = 2x', y = 2y'$ gives $(x')^2 + k(y')^2 = (3^h)^2 \equiv 1 \pmod 8$. Because $k \equiv 3 \pmod 8$ and squares mod 8 lie in $\{0, 1, 4\}$, an odd $y'$ would require $(x')^2 \equiv 1 - 3 \equiv 6 \pmod 8$, impossible. Thus $y' = 2y''$ is even and $x'$ is odd. Factoring $(3^h - x')(3^h + x') = 4 k (y'')^2$ and setting $u = (3^h - x')/2, v = (3^h + x')/2, d = |y''|$ yields coprime $u, v$ with $u + v = 3^h$ and $u v = k d^2$ (`H2`).
   - **Odd branch ($2 \nmid y$)**: Mod 2 forces $x$ odd. Setting $u = 2 \cdot 3^h - x, v = 2 \cdot 3^h + x, d = |y|$ yields coprime odd $u, v$ with $u + v = 4 \cdot 3^h$ and $u v = k d^2$ (`H3`).

4. **Odd Class Number ($n = 2h + 1, h \ge 1$): Quadratic Residue Obstruction**:
   Rewriting $x^2 + k y^2 = 3 (2 \cdot 3^h)^2$ shows that for every divisor $r > 1$ of $k$, $r \mid x^2 - 3(2 \cdot 3^h)^2$ with $\gcd(2 \cdot 3^h, r) = 1$ (as $2 \nmid k$ and $3 \nmid k$), so $3$ is a quadratic residue modulo every divisor $r > 1$ of $k$ (`H4`).

## Non-Triviality
The reduction strictly strengthens every remaining branch with non-trivial arithmetic invariants ($3 \nmid k$, exact coprime sum-product decompositions $u + v \in \{3^h, 4 \cdot 3^h\}$ with $u v = k d^2$, and quadratic-residue conditions modulo every divisor of $k$), while collapsing all $n \le 1$ cases to 3 concrete class-number values.
