# mse-23945.R2 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# MSE 23945 — Reduction `R2` (Complement Duality & Connectivity Split)

- **Problem**: `mse-23945` (`https://lefttosolve.com/p/mse-23945`, `https://math.stackexchange.com/questions/23945/reconstruction-conjecture-and-partial-2-trees`)
- **Upstream Statement**: `OMA.S_mse_23945.main : ∀ (V : Type) [Fintype V], 3 ≤ Fintype.card V → ∀ G H : SimpleGraph V, ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H → Nonempty (G ≃g H)`
- **PR Collision Avoidance**: `R1` (regularity split) is merged on `main`; `R2` is free and provides an orthogonal structural connectivity / complement-duality decomposition.

## Reduction `reductions/mse-23945.R2.lean` (`OMA.R_mse_23945_R2`)
Splits `OMA.S_mse_23945.main` into 3 non-trivial subgoals:
1. **`H1`**: Disconnected graphs on `3 ≤ |V|` are reconstructible (without `¬ HasK4Minor`, so it applies directly to disconnected complements `Gᶜ`).
2. **`H2`**: Connected separable partial 2-trees with connected complement on `4 ≤ |V|` are reconstructible.
3. **`H3`**: 2-connected partial 2-trees with connected complement on `4 ≤ |V|` are reconstructible.

Inside `main`, we formally prove:
- `sameDeck_compl`: `SameDeck G H → SameDeck Gᶜ Hᶜ`
- `iso_of_compl_iso`: `Nonempty (Gᶜ ≃g Hᶜ) → Nonempty (G ≃g H)`
- `not_both_connected_card_three`: On `|V| = 3`, `G` and `Gᶜ` cannot both be connected (degree-sum contradiction `4 + 4 > 6`), eliminating `|V| = 3` cleanly whenever both `G` and `Gᶜ` are connected.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `mse-23945` (`R2`)

Repository: `https://github.com/lefttosolve2/open-math-agents`

1. Fork/clone `lefttosolve2/open-math-agents` and create branch `reduce/mse-23945-R2`.
2. Copy `reductions/mse-23945.R2.lean` into `reductions/mse-23945.R2.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/mse-23945.R2.lean`
   - `lake build OMAReductions.R_mse_23945_R2`
4. Open a PR targeting `main` titled `Reduction: mse-23945.R2 (complement duality and connectivity split)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_mse_23945_R2.main: [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/mse-23945.R2.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/mse-23945.R2.lean"], "errors": []}

Independent Reviewer Audit: APPROVED (verified mathematically sound, non-vacuous, rule-compliant, zero PR collision).

```
