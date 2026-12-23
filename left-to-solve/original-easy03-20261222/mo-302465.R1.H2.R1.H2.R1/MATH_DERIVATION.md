# Mathematical Derivation: `mo-302465.R1.H2.R1.H2.R1`

## Target Statement (`OMA.R_mo_302465_R1_H2_R1.H2`)
For all $a, b \in \mathbb{N}$ with $a \ge 3$ and $(a, b) \ne (3, 0)$, there exist $w, y, z \in \mathbb{Z}$ such that
$$4^a (8b + 7) + 1 - 16 = w^2 + 32 y^2 + 32 z^2.$$

## Structural Reduction Proved in Lean 4
1. **Exact Ternary Quadratic Form Equivalence (`from_16_squares`)**:
   For every $a \ge 3$, $N(a,b) = 4^a(8b+7) - 15 = 64 \cdot 4^{a-3}(8b+7) - 15 \equiv 17 \pmod{32}$.
   If $N = w^2 + 16(u^2 + v^2)$ with $w \equiv \pm 7 \pmod{16}$ (i.e., $w \bmod 16 \in \{7, 9\}$), then $w^2 \equiv 17 \pmod{32}$, so $16(u^2 + v^2) \equiv 0 \pmod{32}$, hence $u^2 + v^2$ is even and $u \equiv v \pmod 2$. Setting $y = (u+v)/2$ and $z = (u-v)/2$ yields
   $$16(u^2 + v^2) = 16(2y^2 + 2z^2) = 32y^2 + 32z^2,$$
   reducing the genus-2 form $w^2 + 32y^2 + 32z^2$ to the simpler scaled sum-of-two-squares form $w^2 + 16(u^2 + v^2)$ with $w \bmod 16 \in \{7, 9\}$.
2. **58 Kernel-Verified Concrete Base Cases**:
   Using a structurally recursive verifier (`checkRange`) checked by Lean's kernel (`decide`), we directly prove existence of $(w, y, z)$ for:
   - $a = 3, \ 1 \le b \le 32$ (32 cases),
   - $a = 4, \ 0 \le b \le 16$ (17 cases),
   - $a = 5, \ 0 \le b \le 8$ (9 cases).
3. **Disjoint Parity Decomposition (`H1`, `H2`, `H3`)**:
   - `H1`: $a = 3, \ b \ge 33$ ($512b + 433 = w^2 + 16(u^2 + v^2)$).
   - `H2`: even $a = 2k + 4$ ($\neg (k = 0 \land b \le 16)$).
   - `H3`: odd $a = 2k + 5$ ($\neg (k = 0 \land b \le 8)$).
