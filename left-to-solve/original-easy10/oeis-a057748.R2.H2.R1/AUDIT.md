# oeis-a057748.R2.H2.R1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# OEIS A057748 — Reduction `oeis-a057748.R2.H2.R1` (Odd Tail)

- **Problem**: `oeis-a057748.R2.H2` (`https://lefttosolve.com/p/oeis-a057748.R2.H2`)
- **Upstream Target**: `OMA.R_oeis_a057748_R2.H2 : ∀ n : ℕ, 3000 < n → Odd n → 0 < a n`
- **Empirical Verification**: Checked through `n = 50000` (0 counterexamples; min `a(n) = 7` at `n = 3039`).

## Mathematical Derivation & Reduction
1. Proves `finite_decomps` (containment in `Iic (2*n - 1) ×ˢ Iic (2*n - 1)`) and `a_pos_of_witness` via `Set.ncard_pos`, completely stripping the noncomputable `Set.ncard` wrapper.
2. Splits `3000 < n ∧ Odd n` into three residue classes modulo 6 (`2n - 1 ≡ 1, 5, 9 (mod 12)`, aligned with the period-6 first stage of Ulam's lucky sieve):
   - `H1`: `∀ k ≥ 500, ∃ p q, p + q = 12*k + 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q`
   - `H2`: `∀ k ≥ 500, ∃ p q, p + q = 12*k + 5 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q`
   - `H3`: `∀ k ≥ 500, ∃ p q, p + q = 12*k + 9 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q`

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `oeis-a057748.R2.H2`

Repository: `https://github.com/lefttosolve2/open-math-agents`

1. Fork/clone `lefttosolve2/open-math-agents` and create a feature branch from `main`.
2. Copy `reductions/oeis-a057748.R2.H2.R1.lean` into `reductions/oeis-a057748.R2.H2.R1.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/oeis-a057748.R2.H2.R1.lean`
   - `lake build`
4. Open a PR targeting `main` titled: `Reduction: oeis-a057748.R2.H2.R1 (odd tail mod-6 split, strip ncard)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_oeis_a057748_R2_H2_R1.main: [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/oeis-a057748.R2.H2.R1.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/oeis-a057748.R2.H2.R1.lean"], "errors": []}

Independent Reviewer Audit: APPROVED

```
