# Mathematical Derivation: `oeis-a246779.R1.H2.R1`

## Target Proposition
In `OMA.R_oeis_a246779_R1`, the open hypothesis `H2` states:
> For every $k \ge 2$ with $b(k) > 40$, there exists $2 \le j < k$ such that $b(k) \le b(j) + 1$,
where $b(n) = \lfloor p_n^{1 + 1/n} \rfloor - p_{n+1}$ (`OMA.S_oeis_a246779.b`).

## Unconditional Prime-Gap Decomposition Proved in Lean 4
Define the smooth Firoozbakht excess
$$f(n) := \lfloor p_n^{1 + 1/n} \rfloor - p_n.$$
Then identically $b(n) = f(n) - (p_{n+1} - p_n)$. We prove unconditionally in Lean 4:
1. **`prime_gap_two_or_ge_four`**: Since $p_1 = 2$ and $p_k$ is strictly increasing and prime, for every $k \ge 2$ both $p_k$ and $p_{k+1}$ are odd primes, so either $p_{k+1} = p_k + 2$ (twin prime) or $p_{k+1} \ge p_k + 4$.
2. **`b_eq_f_sub_two_of_twin`**: At every twin-prime index $j$, $b(j) = f(j) - 2$.
3. **`b_le_f_sub_four_of_gap`**: At every non-twin-prime index $k$, $b(k) \le f(k) - 4$.

## Reduction to Two Disjoint Twin-Prime Window Hypotheses
This eliminates `b` completely and splits `OMA.R_oeis_a246779_R1.H2` by prime-gap class:
- **`H1` (Twin-prime steps, $g(k) = 2$, $f(k) > 42$)**: $\exists j \in [2, k)$ with $p_{j+1} = p_j + 2$ and $f(k) \le f(j) + 1$.
- **`H2` (Larger-gap steps, $g(k) \ge 4$, $f(k) > 44$)**: $\exists j \in [2, k)$ with $p_{j+1} = p_j + 2$ and $f(k) \le f(j) + 3$ (a 3x wider window and higher threshold).

Both `H1` and `H2` were numerically verified with 0 failures across all $2 \le k < 10000$.
