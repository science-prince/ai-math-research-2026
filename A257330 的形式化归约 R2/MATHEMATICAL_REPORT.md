# Mathematical Report: OEIS A257330 Independent Reduction (R2)

## 1. Problem & Faithfulness Audit
OEIS A257330 concerns the 4-arm coprime spiral starting at 2, 3, 5, 7, where each new cell takes the least unused integer > 1 coprime to all previously filled 8-king-move neighbors. The Lean 4 statement `OMA.S_oeis_a257330.main` is 100% faithful to the OEIS conjecture: `basePosition`/`position` bijectively covers $[-M, M-1]^2$ in $4M^2$ steps, and simulation matches OEIS A257329–A257332 and A257347.

## 2. Numerical Verification (N = 2,000,000 cells)
- No counterexample found; `min_miss(N) / N -> 3/8`, `max_val(N) / N -> 27/16`.
- Every cell $n \ge 4$ has `deg_prev(n) ∈ {2, 3, 4}`.
- Primes 2 and 3 form deterministic 2×2 checkerboard cellular automata at density 1/4 each.

## 3. Orthogonal R2 Architecture (Radical Dominance)
Unlike `R1` (which uses geometric `Avoids a P` induction), `R2` proves unconditionally:
- `greedy_exists`, `greedy_unique`, `greedy_gt_one`, `greedy_injective`
- `radical_dominance`: $1 < v < a(n)$ and $(\forall p\text{ prime}, p \mid v \to p \mid a(n)) \implies \exists j < n, a(j) = v$
- `surjective_of_squarefree_occurs`: if every squarefree $s > 1$ occurs, then every $v > 1$ occurs (via $s' = \mathrm{rad}(v) \cdot q$ for prime $q > \max(v, 7)$).

This cleanly splits `OMA.S_oeis_a257330.main` into two purely arithmetic hypotheses:
- `H1`: Every odd squarefree integer $> 1$ occurs.
- `H2`: Doubling closure on odd squarefree integers ($s$ occurs $\implies 2s$ occurs), isolating the $p=2$ blocking barrier.
