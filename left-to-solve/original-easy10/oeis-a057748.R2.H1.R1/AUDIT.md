# oeis-a057748.R2.H1.R1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# OEIS A057748 — Reduction `oeis-a057748.R2.H1.R1` (Even Tail)

- **Problem**: `oeis-a057748.R2.H1` (`https://lefttosolve.com/p/oeis-a057748.R2.H1`)
- **Upstream Target**: `OMA.R_oeis_a057748_R2.H1 : ∀ n : ℕ, 3000 < n → Even n → 0 < a n`
- **Empirical Verification**: Checked through `n = 50000` (0 counterexamples; min `a(n) = 11` at `n = 3038`).

## Mathematical Derivation & Reduction
1. Proves `finite_decomps` (containment in `Iic (2*n - 1) ×ˢ Iic (2*n - 1)`) and `a_pos_of_witness` via `Set.ncard_pos`, completely stripping `Set.ncard`.
2. Splits `3000 < n ∧ Even n` into three residue classes modulo 6 (`2n - 1 ≡ 11, 3, 7 (mod 12)`):
   - `H1`: `∀ k ≥ 501, ∃ p q, p + q = 12*k - 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q` (`n = 6k ≥ 3006`)
   - `H2`: `∀ k ≥ 500, ∃ p q, p + q = 12*k + 3 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q` (`n = 6k + 2 ≥ 3002`)
   - `H3`: `∀ k ≥ 500, ∃ p q, p + q = 12*k + 7 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q` (`n = 6k + 4 ≥ 3004`)

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `oeis-a057748.R2.H1`

Repository: `https://github.com/lefttosolve2/open-math-agents`

1. Fork/clone `lefttosolve2/open-math-agents` and create a feature branch from `main`.
2. Copy `reductions/oeis-a057748.R2.H1.R1.lean` into `reductions/oeis-a057748.R2.H1.R1.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/oeis-a057748.R2.H1.R1.lean`
   - `lake build`
4. Open a PR targeting `main` titled: `Reduction: oeis-a057748.R2.H1.R1 (even tail mod-6 split, strip ncard)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_oeis_a057748_R2_H1_R1.main: [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/oeis-a057748.R2.H1.R1.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/oeis-a057748.R2.H1.R1.lean"], "errors": []}

Independent Reviewer Audit: APPROVED

```
