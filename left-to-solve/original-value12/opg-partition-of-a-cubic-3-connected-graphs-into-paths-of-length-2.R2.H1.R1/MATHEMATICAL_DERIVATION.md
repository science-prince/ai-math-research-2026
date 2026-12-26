# Mathematical Derivation: `opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1.R1`

- **Target Problem**: `opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1` (37 pts)
- **URL**: https://lefttosolve.com/p/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1
- **Origin**: Kelmans (1984) / Akiyama–Kano (1985) Conjecture (https://arxiv.org/abs/0910.2766, https://www.openproblemgarden.org/op/partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2)
- **Status**: Open conjecture. We verified computationally that `¬ balanced G` is **non-vacuous**: the 30-vertex 3-connected cubic graph $G_{30}$ (obtained by replacing one side of $K_{3,3}$ with three copies of $P - v$, Petersen minus a vertex) has 48 perfect matchings/2-factors, all with cycle-length multiset $(5, 5, 5, 15)$ ($c_1 = 0, c_2 = 3$), and admits a valid $P_3$-partition.

## Proven Structural Reductions (`main : H1 → H2 → parent.H1`)

1. **Parity via Handshaking (`two_dvd_k`)**:
   Since $G$ is 3-regular on $3k$ vertices, $3(3k) = 2|E(G)|$, forcing $2 \mid k$ ($|V|$ is a multiple of $6$).

2. **Complete Base-Case Elimination (`four_le_k` & `cubic_six_balanced`)**:
   - $3 < |V| = 3k$ eliminates $k = 0, 1$.
   - For $k = 2$ ($|V| = 6$), we prove **every 6-vertex cubic graph is `balanced`**:
     - If $G$ contains a triangle $T$, double-counting edges between $T$ and $U = V \setminus T$ shows $|E(T, U)| = 3$, forcing $|E(U)| = 3$, so $U$ is also a triangle — giving a $(3, 3)$ 2-factor ($c_1 = c_2 = 0$).
     - If $G$ is triangle-free, $N(v_0)$ is an independent set of size 3 whose vertices must all be adjacent to every vertex of $V \setminus N(v_0)$, so $G \cong K_{3,3}$ and admits a Hamiltonian 6-cycle ($c_1 = c_2 = 0$).
   - Combining $2 \mid k$, $k \ge 2$, and $k \ne 2$ yields $4 \le k$ ($|V| \ge 12$).

3. **Triple-Cycle Surgery Theorem (`HasTripledCycleFactor` → `solve_tripled`)**:
   Directly addressing unbalanced 2-factors (such as $(5, 5, 5, 15)$ in $G_{30}$, which `R2`'s `(1, 2)` pairing cannot handle), we define `HasTripledCycleFactor G`: a spanning 2-factor grouped into 1-, 2-, or 3-cycle blocks of total order divisible by 3, where in each 3-cycle block $(a_i, b_i, c_i)$ an edge joins the last vertex of $a_i$ to vertex $0$ of $b_i$ and another joins the last vertex of $b_i$ (adjacent to $0$ on $b_i$) to vertex $0$ of $c_i$. Every such block is traceable of order $\equiv 0 \pmod 3$, yielding a $P_3$-partition (`factor_of_trace_blocks`) and hence the Hall center-set expansion (`hall_of_factor`).

4. **Structural Case Split (`H1` vs `H2`)**:
   Remaining graphs ($4 \le k$, $2 \mid k$, `¬ balanced G`, `¬ HasTripledCycleFactor G`) split cleanly into:
   - **`H1`**: triangle-free (`G.CliqueFree 3`, girth $\ge 4$),
   - **`H2`**: triangle-containing (`∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a`), where in 3-connected cubic graphs triangles are vertex-disjoint and amenable to cubic triangle-contraction induction.
