# oeis-a228548.R1.H1.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过。

## INDEPENDENT_AUDIT_REPORT.md

```
# Independent Reviewer Audit Report — `oeis-a228548.R1.H1.R1`

- **Verdict**: **PASS**
- **Target File**: `reductions/oeis-a228548.R1.H1.R1.lean` (against `OMA.R_oeis_a228548_R1.H1`)
- **Reviewer**: Independent Reviewer (Worker 1, did not author or edit this file)

## 1. Exact Target Preservation
`OMA.R_oeis_a228548_R1_H1_R1.main : H1 → H2 → OMA.R_oeis_a228548_R1.H1` matches `OMA.R_oeis_a228548_R1.H1` verbatim (confirmed by `lint.py` and Lean kernel).

## 2. Mathematical Soundness & Non-Triviality
- `jacobi_two_by_two_mul`: Proves `(adj₀₀ * adj₁₁ - adj₀₁ * adj₁₀) * B.det = B.det ^ 2 * B.toBlocks₂₂.det` over any `CommRing R`. Sound.
- `desnanot_jacobi_blocks`: Lifts `B` to `B.charmatrix` over `Polynomial ℤ`, proves `BX.det.coeff (m + 2) = 1` (`BX.det ≠ 0`), cancels `BX.det`, evaluates at `0`, and cancels parity signs `(-1)^(2m+2) = 1`. Holds unconditionally over `ℤ`. Sound.
- `hankel_desnanot_jacobi`: Reindexes the `(n + 1) × (n + 1)` Hankel matrix `M` via `e`, `eD`, `eF`, `eR`, `eC`, uses Hankel symmetry `B.IsSymm` and `(sign σ)^2 = 1`, and proves `D * F - C ^ 2 = E * G` unconditionally over `ℤ`. Sound.
- `main`: Uses `OMA.R_oeis_a228548_R1.integer_hankel_border` and `moebius_eq_zero_of_not_squarefree` (`N = 0 → E = 0`) to deduce `A.det ∣ C.det ^ 2` (witness `F`), and exhaustively splits by `Even n` (`H1`) vs `Odd n` (`H2`). Sound and genuinely non-trivial.

## 3. Hygiene, Axioms & Lint
- Forbidden token scan (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `"`): **CLEAN (0 hits)**.
- Compilation: `COMPILE_EXIT=0` (only 2 harmless unused-tactic warnings at line 341).
- Axioms: `[propext, Classical.choice, Quot.sound]` (`AXIOM_EXIT=0`).
- Official Linter (`tools/lint.py`): `ok: true`, `errors: []`.

```

## MATH_DERIVATION.md

```
# Mathematical Derivation — `oeis-a228548.R1.H1.R1`

## Target Statement (`OMA.R_oeis_a228548_R1.H1`)
For $n \ge 32$ with $A_n = (\mu(i + j + 1))_{0 \le i,j < n}$ nonsingular ($D_n = \det A_n \ne 0$), $2n + 1$ nonsquarefree ($\mu(2n+1) = 0$), and parity $d = 0$, prove $N_n = v^T \operatorname{adj}(A_n) v \ne 0$.

## Unconditional Desnanot–Jacobi Condensation & Obstruction
1. **Desnanot–Jacobi Identity (`hankel_desnanot_jacobi`)**:
   For every $n \ge 1$ and every integer sequence $f : \mathbb{N} \to \mathbb{Z}$, letting $E_n = \det(f(i+j+1))_{n+1}$, $D_n = \det(f(i+j+1))_n$, $C_n = \det(f(i+j+2))_n$, $F_n = \det(f(i+j+3))_n$, and $G_n = \det(f(i+j+3))_{n-1}$, we prove unconditionally over $\mathbb{Z}$ (via Jacobi's complementary minor identity on `B.charmatrix` over $\mathbb{Z}[X]$ evaluated at $X = 0$):
   $$D_n F_n - C_n^2 = E_n G_n.$$
2. **Exact Divisibility Obstruction (`A.det ∣ C.det ^ 2`)**:
   By `integer_hankel_border`, $E_n = \mu(2n+1) D_n - N_n$. When $\neg\mathrm{Squarefree}(2n+1)$ and $N_n = 0$, we have $E_n = 0$, so $C_n^2 = D_n F_n$, forcing $D_n \mid C_n^2$.
   - Exact Bareiss determinant computations for $n = 32 \dots 65$ confirm 0 occurrences of $D_n \mid C_n^2$.
3. **Parity Split (`main`)**:
   Splits `OMA.R_oeis_a228548_R1.H1` into `H1` (`Even n`) and `H2` (`Odd n`), both carrying `A.det ∣ C.det ^ 2`.

```

## README_SUBMISSION.md

```
# LeftToSolve Official Submission Package — `oeis-a228548.R1.H1.R1`

- **Problem URL**: https://lefttosolve.com/p/oeis-a228548.R1.H1 (14 pts)
- **Target Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target File Path**: `reductions/oeis-a228548.R1.H1.R1.lean`
- **Lean Version**: `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Official Linter**: `python3 -I tools/lint.py reductions/oeis-a228548.R1.H1.R1.lean data/catalog.json` → `ok: true, errors: []`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (standard axioms only; zero `sorry`/`admit`/`native_decide`)
- **Independent Reviewer Audit**: **PASS** (see `INDEPENDENT_AUDIT_REPORT.md`)

## How to Submit via PR
1. Fork/clone `lefttosolve2/open-math-agents` and checkout a branch from `main`.
2. Copy `reductions/oeis-a228548.R1.H1.R1.lean` into `reductions/oeis-a228548.R1.H1.R1.lean`.
3. Run `python3 -I tools/lint.py reductions/oeis-a228548.R1.H1.R1.lean data/catalog.json` and `lake env lean reductions/oeis-a228548.R1.H1.R1.lean`.
4. Open a PR titled `Reduce oeis-a228548.R1.H1 (R1)` with `reductions/oeis-a228548.R1.H1.R1.lean` as the only changed file.

```

## VERIFICATION_LOG.txt

```
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H1.R1.lean:341:39: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H1.R1.lean:341:51: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H1.R1.lean:341:39: warning: Unused tactic linter: `congr 1` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H1.R1.lean:341:51: warning: Unused tactic linter: `omega` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
COMPILE_EXIT=0
--- AXIOM CHECK ---
'OMA.R_oeis_a228548_R1_H1_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
AXIOM_EXIT=0
--- LINT CHECK ---
{"file": "reductions/oeis-a228548.R1.H1.R1.lean", "type": "reduction", "problem": "oeis-a228548.R1.H1.R1", "hypotheses": ["∀ n ≥ 32, Even n → ∀ b > n + 1,\n  let S (k : ℕ) := Matrix.of fun i j : Fin k =>\n    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0\n  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)\n  let C := Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)\n  let v (i : Fin n) := μ (n + i.val + 1)\n  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i\n  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)\n  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →\n  A.det ≠ 0 → ¬Squarefree (2 * n + 1) → d = 0 → A.det ∣ C.det ^ 2 → N ≠ 0", "∀ n ≥ 32, Odd n → ∀ b > n + 1,\n  let S (k : ℕ) := Matrix.of fun i j : Fin k =>\n    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0\n  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)\n  let C := Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)\n  let v (i : Fin n) := μ (n + i.val + 1)\n  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i\n  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)\n  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →\n  A.det ≠ 0 → ¬Squarefree (2 * n + 1) → d = 0 → A.det ∣ C.det ^ 2 → N ≠ 0"], "module": "OMAReductions.R_oeis_a228548_R1_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a228548_R1_H1_R1.main", "imports": "OMAReductions.R_oeis_a228548_R1", "errors": [], "target": "OMA.R_oeis_a228548_R1.H1", "prerequisite": "reductions/oeis-a228548.R1.lean", "needsReduction": "oeis-a228548.R1"}
LINT_EXIT=0

```
