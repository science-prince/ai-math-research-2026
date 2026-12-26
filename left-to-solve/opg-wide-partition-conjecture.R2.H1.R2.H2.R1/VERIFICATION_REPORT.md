# Verification Report — `opg-wide-partition-conjecture.R2.H1.R2.H2.R1`

- **Date**: 2026-12-25
- **Lean Toolchain**: `leanprover/lean4:v4.33.1`
- **File**: `reductions/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean` (445 lines, 22,149 bytes)
- **SHA-256**: `64c2976b60570575d68f2703e2a2f9f46e3a9e78e3c2349081931d20bff4a657`
- **Independent Reviewer Audit**: **PASS** (0 defects; cross-group independent audit confirmed all `private` helpers precede `def H1`, `H1` = 471 chars, `H2` = 345 chars, zero `sorry`/`admit`/`axiom`/`native_decide`, exact target type match).

## 1. Strict Lean Kernel Compilation
Command:
```bash
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o /tmp/oma_olean/OMAReductions/R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1.olean work/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean
```
Result: **Exit code 0** (0 errors, 0 warnings).

## 2. Official OMA Guard & Axiom Check
```text
OMA guard: ok
'OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 3. Official `tools/lint.py` Output
```json
{"file": "reductions/opg-wide-partition-conjecture.R2.H1.R2.H2.R1.lean", "type": "reduction", "problem": "opg-wide-partition-conjecture.R2.H1.R2.H2.R1", "hypotheses": ["∀ (n : ℕ) (lam : Nat.Partition n),\n    (¬ ∃ d : ℕ, 2 ≤ d ∧ ∀ p ∈ lam.parts, d ∣ p ∧ lam.parts.count p ≤ d) →\n    (∃ a b r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ b < a ∧\n      lam.parts = Multiset.replicate r a + Multiset.replicate s b ∧\n      a < b + r + s - 1) →\n    IsWide lam.parts → IsLatin lam.parts", "∀ (n : ℕ) (lam : Nat.Partition n),\n    (¬ ∃ d : ℕ, 2 ≤ d ∧ ∀ p ∈ lam.parts, d ∣ p ∧ lam.parts.count p ≤ d) →\n    (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →\n    (∃ c ∈ lam.parts, ∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b ∧\n      c ≠ a ∧ c ≠ b) →\n    IsWide lam.parts → IsLatin lam.parts"], "module": "OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1.main", "imports": "OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R2", "errors": [], "target": "OMA.R_opg_wide_partition_conjecture_R2_H1_R2.H2", "prerequisite": "reductions/opg-wide-partition-conjecture.R2.H1.R2.lean", "needsReduction": "opg-wide-partition-conjecture.R2.H1.R2"}
```
