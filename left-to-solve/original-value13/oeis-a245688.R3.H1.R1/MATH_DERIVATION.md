# Mathematical Derivation: `oeis-a245688.R3.H1.R1` (Quadratic-Residue & Divisibility Obstruction)

- **Problem**: OEIS A245688 (`https://lefttosolve.com/p/oeis-a245688`)
- **Target Subgoal**: `OMA.R_oeis_a245688_R3.H1` ($n^2 + 1 = F_i F_j F_k$, $1 < F_i < F_j < F_k$, $i \neq 5$).

## Unconditionally Proved Inside `R3.H1.R1`
1. `no_prime_three_mod_four_dvd_sq_add_one`: no prime $p \equiv 3 \pmod 4$ divides $n^2 + 1$, hence none divides $F_i, F_j$, or $F_k$.
2. `no_four_dvd_sq_add_one` & `no_two_dvd_3`: $4 \nmid n^2 + 1$, so at most one of $i, j, k$ is divisible by $3$ (since $2 = F_3 \mid F_m$ whenever $3 \mid m$).
3. `index_filters`: for all $m \in \{i, j, k\}$, $4 \nmid m$ ($3 \mid F_4$), $6 \nmid m$ ($4 \mid F_6$), $10 \nmid m$ ($11 \mid F_{10}$), and $22 \nmid m$ ($199 \mid F_{22}$).
4. Cleanly partitions remaining triples into `H1` ($i = 3$, $3 \nmid j, k$), `H2` (odd $i \ge 7$), and `H3` (even $i \ge 14$, $i \bmod 12 \in \{2, 10\}$).
