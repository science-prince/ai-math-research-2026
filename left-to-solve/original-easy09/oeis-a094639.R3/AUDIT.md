# oeis-a094639.R3 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a094639_R3/REVIEW_AUDIT.md

```
# Independent Cross-Group Review Audit — oeis-a094639.R3

- **Target Exactness**: PASS (`type_of% @OMA.S_oeis_a094639.main`).
- **Mathematical Soundness**: PASS (Catalan log-convexity and even-degree positivity over $\mathbb{Q}$ are completely sound; `H1` and `H2` are true necessary consequences of irreducibility).
- **Hygiene & Lint**: PASS (0 errors, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py` ok=true).
- **Important Upstream PR Note**: Open (unmerged) PR `#312350` (`R2`) already proves `no_linear_factor` for all $n \ge 2$ and `small_n_irred` for $n \le 7$. While `R3` is non-colliding in filename and uses an independent real/rational positivity proof via Catalan log-convexity, check the merge status of PR `#312350` before submitting.

```

## oeis-a094639_R3/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide — oeis-a094639_R3

1. Fork/clone `https://github.com/lefttosolve2/open-math-agents`.
2. Place `oeis-a094639.R3.lean` at `reductions/oeis-a094639.R3.lean`.
3. Run `python3 -I tools/lint.py reductions/oeis-a094639.R3.lean data/catalog.json` and `lake env lean reductions/oeis-a094639.R3.lean`.
4. Verify no open PR collides with this reduction path before opening a PR.

```

## oeis-a094639_R3/VERIFICATION.log

```
Lean 4.33.1 kernel compilation: PASS (0 errors, 0 warnings)
#print axioms: 'OMA.R_oeis_a094639_R3.main' depends on axioms: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"ok": true, "problem": "oeis-a094639.R3", "errors": []}

```

## oeis-a094639_R3/WRITEUP.md

```
# Mathematical Writeup — OEIS A094639 (Reduction R3)

Sun's conjecture asks whether $P_n(x) = \sum_{k=0}^n C_k^2 x^k$ is irreducible over $\mathbb{Q}$ for all $n \ge 1$.

## Unconditional Results Proved in Lean 4.33.1
1. **Catalan strict log-convexity**: $C_{r+1}^2 < C_r C_{r+2}$ for all $r \in \mathbb{N}$, proved from the central binomial recurrence $(k+2)C_{k+1} = 2(2k+1)C_k$.
2. **Strict positivity for all even degrees**: $P_{2m}(x) > 0$ for all $m \in \mathbb{N}$ and all $x \in \mathbb{Q}$, proved by pairing consecutive terms into positive-definite quadratics $C_{2j}^2 + 2 C_{2j+1}^2 x + C_{2j+2}^2 x^2 \ge 0$ via $C_{2j+1}^2 < C_{2j} C_{2j+2}$.
3. **Unconditional elimination of rational roots for even $n$ and irreducibility for $n = 1, 2$**, reducing `OMA.S_oeis_a094639.main` to `H1` (no rational roots for odd $n \ge 3$) and `H2` (no factorization into two degree-$\ge 2$ factors for $n \ge 4$).

```
