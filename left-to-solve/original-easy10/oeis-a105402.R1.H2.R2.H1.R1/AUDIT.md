# oeis-a105402.R1.H2.R2.H1.R1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# OEIS A105402 — Reduction `oeis-a105402.R1.H2.R2.H1.R1`

- **Problem**: `oeis-a105402.R1.H2.R2.H1` (`https://lefttosolve.com/p/oeis-a105402.R1.H2.R2.H1`)
- **Upstream Target**: `OMA.R_oeis_a105402_R1_H2_R2.H1`
- **PR Collision Check**: No open or merged PR targets `oeis-a105402.R1.H2.R2.H1.R1`.

## Mathematical Derivation & Reduction
Proves four reusable elementary number-theory lemmas inside `reductions/oeis-a105402.R1.H2.R2.H1.R1.lean`:
1. `not_dvd_geom_sum`: `p ∤ ∑_{i<m} p^i` for `p ≥ 2, m ≥ 1`.
2. `three_dvd_geom_sum_three_of_mod_three_eq_one`: if `p ≡ 1 (mod 3)`, then `3 ∣ 1 + p + p^2`, forcing `5 ≤ m` whenever `3 ∉ S`.
3. `geom_sum_prime_dvd_imp`: via `ZMod q` and `orderOf`, every prime `q ∣ ∑_{i<m} p^i` satisfies `q = m ∨ m ∣ q - 1`.
4. `card_ge_two_of_closed`: any nonempty closed support `S` satisfies `2 ≤ S.card`.

Splits the target into two enriched branches:
- `H1`: all `p ∈ S` satisfy `p ≡ 2 (mod 3)`, with `2 ≤ S.card` and cyclotomic prime-factor constraints.
- `H2`: `∃ p ∈ S, p ≡ 1 (mod 3)`, with `2 ≤ S.card`, `p ≡ 1 (mod 3) → 5 ≤ m`, and cyclotomic prime-factor constraints.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `oeis-a105402.R1.H2.R2.H1`

Repository: `https://github.com/lefttosolve2/open-math-agents`

1. Fork/clone `lefttosolve2/open-math-agents` and create a feature branch from `main`.
2. Copy `reductions/oeis-a105402.R1.H2.R2.H1.R1.lean` into `reductions/oeis-a105402.R1.H2.R2.H1.R1.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/oeis-a105402.R1.H2.R2.H1.R1.lean`
   - `lake build`
4. Open a PR targeting `main` titled: `Reduction: oeis-a105402.R1.H2.R2.H1.R1 (cyclotomic and mod-3 reduction)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_oeis_a105402_R1_H2_R2_H1_R1.main: [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/oeis-a105402.R1.H2.R2.H1.R1.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/oeis-a105402.R1.H2.R2.H1.R1.lean"], "errors": []}

Independent Reviewer Audit: APPROVED

```
