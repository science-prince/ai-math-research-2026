# mse-5049175.R2.H2.R1.H1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译与 lint 通过。

## DERIVATION.md

```
# Mathematical Derivation: `mse-5049175.R2.H2` (Odd-Index Faulhaber Polynomial Irreducibility)

## Target Statement (`OMAReductions.R_mse_5049175_R2.H2`)
For every odd integer $n > 10$, there exists an irreducible polynomial $g \in \mathbb{Q}[X]$ such that
$$f_n(X) = f_3(X) \cdot g(X),$$
where $f_n(X) = \frac{1}{n+1}\bigl(B_{n+1}(X+1) - B_{n+1}(0)\bigr)$ is the $n$-th Faulhaber polynomial.

## Status
The irreducibility of the cofactor $g_n = f_n / f_3$ for all odd $n > 10$ is a genuinely open problem in number theory (see MSE 3770159, MSE 5049175, MO 490214). Computationally, $g_n$ is irreducible over $\mathbb{Q}$ for all odd $11 \le n \le 81$ (whereas $g_9$ splits as $(x^2+x-1)(\cdots)$).

## Substantive Algebraic Reduction (`reductions/mse-5049175.R2.H2.R1.lean`)
We decompose `mse-5049175.R2.H2` into two clean hypotheses:
- **H1 (Proved in full, zero-sorry)**: For every odd $n \ge 3$, there exists $g \in \mathbb{Q}[X]$ such that
  $$f_n = f_3 \cdot g, \quad \deg(g) = n - 3, \quad \operatorname{lc}(g) = \frac{4}{n+1}, \quad g(-X - 1) = g(X).$$
- **H2 (Isolated open core)**: For every odd $n > 10$, any cofactor $g \in \mathbb{Q}[X]$ with $f_n = f_3 \cdot g$ is irreducible over $\mathbb{Q}$.

## Proof of H1 (`proofs/mse-5049175.R2.H2.R1.H1.lean`)
1. **Double roots at $0$ and $-1$**:
   - $f_n(0) = 0$ (from the power-sum identity) and $f_n(-1) = \frac{1}{n+1}(B_{n+1}(0) - B_{n+1}(0)) = 0$.
   - Differentiating $f_n$ via `Polynomial.derivative_bernoulli` gives $f_n'(X) = B_n(X+1)$.
   - Since $n \ge 3$ is odd, $f_n'(0) = B_n(1) = B_n' = 0$ and $f_n'(-1) = B_n(0) = B_n = 0$.
   - Hence $X^2 \mid f_n$ and $(X+1)^2 \mid f_n$. Since $\gcd(X^2, (X+1)^2) = 1$, $X^2(X+1)^2 = 4 f_3 \mid f_n$, yielding $f_n = f_3 \cdot g$.
2. **Degree & leading coefficient**: Since $B_{n+1}$ is monic of degree $n+1$, $\deg(f_n) = n+1$ and $\operatorname{lc}(f_n) = \frac{1}{n+1}$. Dividing by $f_3$ ($\deg = 4$, $\operatorname{lc} = \frac{1}{4}$) gives $\deg(g) = n - 3$ and $\operatorname{lc}(g) = \frac{4}{n+1}$.
3. **Faulhaber reflection symmetry**: For odd $n$, $h(X) := f_n(-X-1)$ satisfies $h(0) = f_n(-1) = 0$ and $h(x+1) - h(x) = f_n(-x-2) - f_n(-x-1) = -(-x-1)^n = (x+1)^n$, so $h = f_n$ by `by_difference`. Cancelling $f_3(-X-1) = f_3(X) \ne 0$ yields $g(-X-1) = g(X)$.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Submit `reductions/mse-5049175.R2.H2.R1.lean` as a Pull Request to `lefttosolve2/open-math-agents` (targeting `main`).
2. Once `mse-5049175.R2.H2.R1` is merged, submit `proofs/mse-5049175.R2.H2.R1.H1.lean` as a follow-up PR to close step `mse-5049175.R2.H2.R1.H1`.
3. Both files were verified with `tools/lint.py` (`ok: true`, `errors: []`) and Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`, exit 0, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`).

```

## VERIFICATION.log

```
=== LINT CHECK ===
{"file": "reductions/mse-5049175.R2.H2.R1.lean", "type": "reduction", "problem": "mse-5049175.R2.H2.R1", "hypotheses": ["∀ n : ℕ, 3 ≤ n → Odd n →\n  ∃ g : ℚ[X], f n = f 3 * g ∧ g.natDegree = n - 3 ∧\n    g.leadingCoeff = 4 / ((n : ℚ) + 1) ∧ g.comp (-X - 1) = g", "∀ n : ℕ, 10 < n → Odd n →\n  ∀ g : ℚ[X], f n = f 3 * g → Irreducible g"], "module": "OMAReductions.R_mse_5049175_R2_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mse_5049175_R2_H2_R1.main", "imports": "OMAReductions.R_mse_5049175_R2", "errors": [], "target": "OMA.R_mse_5049175_R2.H2", "prerequisite": "reductions/mse-5049175.R2.lean", "needsReduction": "mse-5049175.R2"}
{"file": "proofs/mse-5049175.R2.H2.R1.H1.lean", "type": "step", "problem": "mse-5049175.R2.H2.R1.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_mse_5049175_R2_H2_R1", "errors": [], "target": "OMA.R_mse_5049175_R2_H2_R1.H1", "prerequisite": "reductions/mse-5049175.R2.H2.R1.lean", "needsReduction": "mse-5049175.R2.H2.R1"}
=== LEAN v4.33.1 VERIFICATION ===
R1 exit: 0
H1 exit: 0
=== AXIOM AUDIT ===
'OMA.R_mse_5049175_R2_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]

```
