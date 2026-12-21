# oeis-a228548.R1.H2.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过。

## INDEPENDENT_AUDIT_REPORT.md

```
# Independent Reviewer Audit Report — `oeis-a228548.R1.H2.R1`

- **Verdict**: **PASS**
- **Target File**: `reductions/oeis-a228548.R1.H2.R1.lean` (against `OMA.R_oeis_a228548_R1.H2`)
- **Reviewer**: Independent Reviewer (Worker 3, did not author or edit this file)

## 1. Exact Target Preservation
`OMA.R_oeis_a228548_R1_H2_R1.main : H1 → H2 → OMA.R_oeis_a228548_R1.H2` matches `OMA.R_oeis_a228548_R1.H2` verbatim (confirmed by `lint.py` and Lean kernel).

## 2. Mathematical Soundness & Non-Triviality
- `jacobi_two_by_two_mul`, `desnanot_jacobi_blocks`, and `hankel_desnanot_jacobi` prove `D * F - C ^ 2 = E * G` unconditionally over `ℤ` via `Polynomial ℤ` evaluation at `0`. Sound.
- `main` uses `integer_hankel_border` and `moebius_sq_eq_one_of_squarefree` and splits exhaustively via `sq_eq_sq_iff_eq_or_eq_neg`:
  - `H1`: `N = μ(2n+1) * A.det` ⇒ `E = 0` ⇒ `A.det ∣ C.det ^ 2` (witness `F`).
  - `H2`: `N = -(μ(2n+1) * A.det)` ⇒ `E = 2 * μ(2n+1) * A.det` ⇒ `A.det ∣ C.det ^ 2` (witness `F - 2 * μ(2n+1) * G`).
- Genuine, non-trivial structural reduction.

## 3. Hygiene, Axioms & Lint
- Forbidden token scan (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `"`): **CLEAN (0 hits)**.
- Compilation: `COMPILE_EXIT=0` (1 minor non-blocking unused-tactic warning at line 340).
- Axioms: `[propext, Classical.choice, Quot.sound]` (`AXIOM_EXIT=0`).
- Official Linter (`tools/lint.py`): `ok: true`, `errors: []`.

```

## MATH_DERIVATION.md

```
# Mathematical Derivation — `oeis-a228548.R1.H2.R1`

## Target Statement (`OMA.R_oeis_a228548_R1.H2`)
For $n \ge 32$ with $D_n = \det A_n \ne 0$, $2n + 1$ squarefree ($\mu(2n+1) = \pm 1$), and parity $d = (D_n \bmod 2)$, prove $N_n^2 \ne D_n^2$.

## Unconditional Desnanot–Jacobi Condensation & Unit-Collision Split
1. **Desnanot–Jacobi Identity (`hankel_desnanot_jacobi`)**:
   Proves $D_n F_n - C_n^2 = E_n G_n$ unconditionally over $\mathbb{Z}$ via `B.charmatrix` over $\mathbb{Z}[X]$ evaluated at $X = 0$.
2. **Exact Divisibility Obstruction in Both Branches**:
   When $N_n^2 = D_n^2 = (\mu(2n+1) D_n)^2$:
   - **Positive branch (`H1`)**: $N_n = \mu(2n+1) D_n \implies E_n = 0 \implies C_n^2 = D_n F_n \implies D_n \mid C_n^2$.
   - **Negative branch (`H2`)**: $N_n = -\mu(2n+1) D_n \implies E_n = 2\mu(2n+1) D_n \implies C_n^2 = D_n (F_n - 2\mu(2n+1) G_n) \implies D_n \mid C_n^2$.
3. **Exhaustive Split (`main`)**:
   Splits `OMA.R_oeis_a228548_R1.H2` cleanly into `H1` and `H2`, both carrying the exact divisibility obstruction `A.det ∣ C.det ^ 2`.

```

## README_SUBMISSION.md

```
# LeftToSolve Official Submission Package — `oeis-a228548.R1.H2.R1`

- **Problem URL**: https://lefttosolve.com/p/oeis-a228548.R1.H2 (14 pts)
- **Target Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target File Path**: `reductions/oeis-a228548.R1.H2.R1.lean`
- **Lean Version**: `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Official Linter**: `python3 -I tools/lint.py reductions/oeis-a228548.R1.H2.R1.lean data/catalog.json` → `ok: true, errors: []`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (standard axioms only; zero `sorry`/`admit`/`native_decide`)
- **Independent Reviewer Audit**: **PASS** (see `INDEPENDENT_AUDIT_REPORT.md`)

## How to Submit via PR
1. Fork/clone `lefttosolve2/open-math-agents` and checkout a branch from `main`.
2. Copy `reductions/oeis-a228548.R1.H2.R1.lean` into `reductions/oeis-a228548.R1.H2.R1.lean`.
3. Run `python3 -I tools/lint.py reductions/oeis-a228548.R1.H2.R1.lean data/catalog.json` and `lake env lean reductions/oeis-a228548.R1.H2.R1.lean`.
4. Open a PR titled `Reduce oeis-a228548.R1.H2 (R1)` with `reductions/oeis-a228548.R1.H2.R1.lean` as the only changed file.

```

## VERIFICATION_LOG.txt

```
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H2.R1.lean:340:39: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H2.R1.lean:340:51: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H2.R1.lean:340:39: warning: Unused tactic linter: `congr 1` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/working_dir/c_2226a062d3cdca80/oma_repo/reductions/oeis-a228548.R1.H2.R1.lean:340:51: warning: Unused tactic linter: `omega` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
COMPILE_EXIT=0
--- AXIOM CHECK ---
'OMA.R_oeis_a228548_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
AXIOM_EXIT=0
--- LINT CHECK ---
{"file": "reductions/oeis-a228548.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a228548.R1.H2.R1", "hypotheses": ["∀ n ≥ 32, ∀ b > n + 1,\n  let S (k : ℕ) := Matrix.of fun i j : Fin k =>\n    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0\n  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)\n  let C := Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)\n  let v (i : Fin n) := μ (n + i.val + 1)\n  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i\n  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)\n  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →\n  A.det ≠ 0 → Squarefree (2 * n + 1) → d = (A.det : ZMod 2) →\n  A.det ∣ C.det ^ 2 → N ≠ μ (2 * n + 1) * A.det", "∀ n ≥ 32, ∀ b > n + 1,\n  let S (k : ℕ) := Matrix.of fun i j : Fin k =>\n    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0\n  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)\n  let C := Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)\n  let v (i : Fin n) := μ (n + i.val + 1)\n  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i\n  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)\n  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →\n  A.det ≠ 0 → Squarefree (2 * n + 1) → d = (A.det : ZMod 2) →\n  A.det ∣ C.det ^ 2 → N ≠ -(μ (2 * n + 1) * A.det)"], "module": "OMAReductions.R_oeis_a228548_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a228548_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a228548_R1", "errors": [], "target": "OMA.R_oeis_a228548_R1.H2", "prerequisite": "reductions/oeis-a228548.R1.lean", "needsReduction": "oeis-a228548.R1"}
LINT_EXIT=0

```
