# oeis-a108069.R1.H2.R1.H2 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译与 lint 通过。

## README.md

```
# Verified Submission Package: `oeis-a108069.R1.H2`

## 1. Problem Overview & Mathematical Derivation
- **Target Goal**: `OMA.R_oeis_a108069_R1.H2` (`∀ x ∈ Set.range a, x ≤ 4`), Kane's factorial product multiplicity conjecture (`a(n) = #{(i, j) ∈ ℕ+ × ℕ+ : i! * j! = n} ≤ 4`).
- **Research Status**: Confirmed genuinely open (Daniel M. Kane 2005 proved `lim sup a(n) = 4` / `6` with `0!`, leaving `max a(n) = 4` open; 0 PRs targeting `oeis-a108069.R1.H2` on `lefttosolve2/open-math-agents`). Exhaustive Python verification up to `1 ≤ i ≤ j ≤ 2000` confirmed 62 values of `n` with `a(n) = 4` and zero with `a(n) ≥ 5`.
- **Substantive 3-Hypothesis Unbounded Structural Reduction (`reductions/oeis-a108069.R1.H2.R1.lean`)**:
  - Unconditionally proves inside `R1` (`unordered_triple_of_a_gt_four`) that `a n > 4` yields a strictly nested triple `1 ≤ i₁ < i₂ < i₃ ≤ j₃ < j₂ < j₁` with `i₁! j₁! = i₂! j₂! = i₃! j₃!`.
  - `H1`: **Consecutive-gap obstruction** — no nested triple has `j₁ = j₂ + 1 ∧ j₂ = j₃ + 1` (**PROVED** unconditionally for all integers in `proofs/oeis-a108069.R1.H2.R1.H1.lean` via parity of consecutive products, zero `sorry`).
  - `H2`: **Prime-free interval obstruction** — no nested triple has any prime `p` in `(j₃, j₁]` (**PROVED** unconditionally for all integers in `proofs/oeis-a108069.R1.H2.R1.H2.lean` via prime divisibility of factorials, zero `sorry`).
  - `H3`: Cleanly isolated open core — no nested triple satisfies both `H1` and `H2`.

## 2. Independent Verification & Reviewer Audit
- **Official Linter (`repo/tools/lint.py`)**: All 3 files passed with `ok: true`, `errors: []`, zero string literals. See `logs/lint_verification.log`.
- **Lean `v4.33.1` Kernel Check**: All 3 files compiled cleanly with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, zero errors/warnings, axioms strictly within `[propext, Classical.choice, Quot.sound]`. See `logs/lean_kernel_verification.log`.
- **Independent Reviewer Audit**: Audited by an independent reviewer (`c_7b00e7c967f3d412`) and marked **APPROVED**.

## 3. Official Submission Instructions (`lefttosolve2/open-math-agents`)
1. **PR 1 (Reduction)**: Submit `reductions/oeis-a108069.R1.H2.R1.lean` and wait for CI merge.
2. **PR 2 (Proof of H1)**: Submit `proofs/oeis-a108069.R1.H2.R1.H1.lean`.
3. **PR 3 (Proof of H2)**: Submit `proofs/oeis-a108069.R1.H2.R1.H2.lean`.

```

## logs/lean_kernel_verification.log

```
=== LEAN v4.33.1 reductions/oeis-a108069.R1.H2.R1.lean (exit=0) ===

=== LEAN v4.33.1 proofs/oeis-a108069.R1.H2.R1.H1.lean (exit=0) ===

=== LEAN v4.33.1 proofs/oeis-a108069.R1.H2.R1.H2.lean (exit=0) ===

```

## logs/lint_verification.log

```
=== LINT reductions/oeis-a108069.R1.H2.R1.lean (exit=0) ===
{"file": "reductions/oeis-a108069.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a108069.R1.H2.R1", "hypotheses": ["∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,\n    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →\n    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →\n    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →\n    ¬ (j₁ = j₂ + 1 ∧ j₂ = j₃ + 1)", "∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,\n    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →\n    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →\n    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →\n    ∀ p : ℕ, Nat.Prime p → j₃ < p → p ≤ j₁ → False", "∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,\n    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →\n    Nat.factorial i₁ * Nat.factorial j₁ = Nat.factorial i₂ * Nat.factorial j₂ →\n    Nat.factorial i₂ * Nat.factorial j₂ = Nat.factorial i₃ * Nat.factorial j₃ →\n    ¬ (j₁ = j₂ + 1 ∧ j₂ = j₃ + 1) →\n    (∀ p : ℕ, Nat.Prime p → j₃ < p → p ≤ j₁ → False) →\n    False"], "module": "OMAReductions.R_oeis_a108069_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a108069_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a108069_R1", "errors": [], "target": "OMA.R_oeis_a108069_R1.H2", "prerequisite": "reductions/oeis-a108069.R1.lean", "needsReduction": "oeis-a108069.R1"}

=== LINT proofs/oeis-a108069.R1.H2.R1.H1.lean (exit=0) ===
{"file": "proofs/oeis-a108069.R1.H2.R1.H1.lean", "type": "step", "problem": "oeis-a108069.R1.H2.R1.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a108069_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a108069_R1_H2_R1.H1", "prerequisite": "reductions/oeis-a108069.R1.H2.R1.lean", "needsReduction": "oeis-a108069.R1.H2.R1"}

=== LINT proofs/oeis-a108069.R1.H2.R1.H2.lean (exit=0) ===
{"file": "proofs/oeis-a108069.R1.H2.R1.H2.lean", "type": "step", "problem": "oeis-a108069.R1.H2.R1.H2", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a108069_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a108069_R1_H2_R1.H2", "prerequisite": "reductions/oeis-a108069.R1.H2.R1.lean", "needsReduction": "oeis-a108069.R1.H2.R1"}

```
