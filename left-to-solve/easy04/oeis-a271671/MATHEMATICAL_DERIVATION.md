# Mathematical Derivation: P-Recursiveness of OEIS A271671 (8D f.c.c. Lattice Excursions)

## 1. Problem Statement (`OMA.S_oeis_a271671.main`)

Let $S_8 \subset \mathbb{Z}^8$ be the set of $2 \binom{8}{2} \cdot 2 = 112$ unit steps of the 8-dimensional face-centered cubic (f.c.c.) lattice:
$$S_8 = \{ v \in \{-1, 0, 1\}^8 : \sum_{i=1}^8 v_i^2 = 2 \}.$$
Let $a(n)$ be the number of $n$-step excursions from the origin back to the origin using steps in $S_8$:
$$a(n) = \#\left\{ (w_1, \dots, w_n) \in S_8^n : \sum_{t=1}^n w_t = 0 \right\}.$$
The theorem `OMA.S_oeis_a271671.main` asserts that $a(n)$ is **P-recursive (holonomic)**: there exist an order $r \ge 1$ and polynomials $p_0, p_1, \dots, p_r \in \mathbb{Q}[X]$ with $p_r \neq 0$ such that for all $n \in \mathbb{N}$,
$$\sum_{j=0}^r p_j(n)\, a(n + j) = 0.$$

## 2. Proof Architecture

Rather than attempting symbolic creative telescoping inside Lean, the proof constructs a **completely rigorous, kernel-checked algebraic certificate** linking the combinatorial count $a(n)$ to an explicit order-20, degree-$\le 109$ polynomial recurrence (Christoph Koutschan's recurrence for $d = 8$):

### Step 1: Combinatorial Reduction to the Broadhurst–O'Sullivan 21-State Differential System
1. **Step bijection (`StepD 8` $\simeq S_8$)**: Each step in $S_8$ is uniquely determined by an unordered pair of distinct coordinates $\{i, j\} \subset \mathrm{Fin}\,8$ together with two signs $(\sigma_1, \sigma_2) \in \{\pm 1\}^2$.
2. **Sign cancellation & bivariate heat operator**: Summing over the signs of each coordinate in an $n$-step walk cancels odd coordinate multiplicities and expresses $a(n)$ as the constant-term / zero-state coefficient of a bivariate generating function $F_8(t, x, y)$ satisfying the Broadhurst–O'Sullivan partial differential operator on the $d = 8$ f.c.c. lattice.
3. **21-dimensional finite state space (`Fin 21`)**: For $d = 8$, the even-index monomials $(a, b)$ with $a + b \le 8$ and $a$ even form a closed finite-dimensional vector space of dimension $21$ (`boRank 8 = 21`).
4. **First-order matrix recurrence**: On this 21-state vector $c_8(m) \in \mathbb{Q}^{21}$ (where the 0-th entry recovers $a(m)$), the differential identity yields an exact rational linear system relating $c_8(m)$ and $c_8(m - 1)$ via two explicit $21 \times 21$ integer matrices $A_0, A_1$ (scaled by 120):
   $$m\, y(m) - y(m) W = u(m), \qquad c_8(m-1) \text{ expressed linearly in } c_8(m).$$
   Specifically, the triangular matrix $W$ (`cw`) satisfies $W_{r,i} = 0$ for $r < i$, enabling **exact backward substitution** from state $i = 20$ down to $i = 0$.

### Step 2: Zero-Denominator Backward Substitution (`recStepP`)
- Starting from a polynomial vector $u \in \mathbb{Q}[X]^{21}$ representing a linear combination of states at step $n + s$, one backward step shifts $m = n + s \mapsto m - 1 = n + s - 1$ while clearing all rational denominators $(m + k)$ ($1 \le k \le 7$) into explicit factored linear products `cf sh es`.
- Iterating this backward step 20 times maps the linear combination
  $$R(n) = \sum_{j=0}^{20} p_j(n)\, a(n + j)$$
  to an exact linear combination of the 21 basis states at step $n$:
  $$C(n)\, R(n) = \sum_{c=0}^{20} Q_c(n)\, c_8(n, c),$$
  where $C(n) > 0$ for all $n \in \mathbb{N}$ (product of positive shifted integers) and each $Q_c(X) \in \mathbb{Q}[X]$ is an explicit integer-coefficient polynomial.

### Step 3: Exact Polynomial Identity via 10-Point Kernel Evaluation & Coefficient Bound
- For each of the 21 states $c \in \mathrm{Fin}\,21$, we must prove $Q_c(X) \equiv 0 \in \mathbb{Q}[X]$.
- Using our `ipL1` ($\ell_1$-norm coefficient bound) machinery, we prove an explicit upper bound $B$ on the sum of absolute values of the integer coefficients of $Q_c(X)$ (after clearing the fixed denominator), and verify $B < M^{10}$ for a large base $M$.
- By the elementary root-factorization lemma (`ip_eq_zero` / `n4`): if $q \in \mathbb{Z}[X]$ has $\sum_i |q_i| < M^m$ and $q(M + r) = 0$ for all $r \in \{0, 1, \dots, m-1\}$, then $q = 0$.
- We evaluate the entire 20-step backward-substitution recurrence at $m = 10$ consecutive large base points $n = M + r$ ($r = 0, \dots, 9$) using a fast sign-magnitude binary arithmetic engine (`PN`) and verify all 10 evaluations equal zero purely in the Lean 4 kernel via `Eq.refl true` (`krRec0`–`krRec9`).
- Therefore $Q_c(X) = 0$ for all $c \in \mathrm{Fin}\,21$, hence $C(n)\, R(n) = 0$, and since $C(n) > 0$, $R(n) = 0$ for all $n \in \mathbb{N}$.

### Step 4: Non-Triviality ($p_{20} \neq 0$)
- Finally, `k4` (`recPoly20_ne_zero`) proves $p_{20} \neq 0$ by evaluating $p_{20}(0) \neq 0$ in the kernel, establishing `OMA.S_oeis_a271671.main` with $r = 20$, $\deg p_j \le 109$, and axioms strictly within `{propext, Classical.choice, Quot.sound}`.
