# Erdos931.erdos_931.variants.additional_condition.R3.H2.R1 审计记录

原包独立审计结论见批次 AUDIT_SUMMARY.md；以下为单项包内记录原文。

## VERIFY_SUMMARY.txt

```
Problem: Erdos931.erdos_931.variants.additional_condition.R3.H2 (17 pts)
Deliverable: reductions/Erdos931.erdos_931.variants.additional_condition.R3.H2.R1.lean
Status: STRICTLY VERIFIED (Pending Independent Reviewer Audit)

Verification Results:
- Lean v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false): EXIT=0, 0 warnings, 0 errors
- #print axioms OMA.R_Erdos931_erdos_931_variants_additional_condition_R3_H2_R1.main: [propext, Classical.choice, Quot.sound]
- tools/lint.py: "ok": true, "errors": []

Unconditionally Proved Theorems Inside R1.lean:
1. Finite small-box discharge (n₁ ≤ 2k₁ + k₂).
2. second_block_prime_free: [n₂ + 1, n₂ + k₂] is unconditionally prime-free for all equal-prime-factor pairs with n₁ + k₁ ≤ n₂.
3. Tight doubling window discharge: for n₁ > 2k₁ + k₂, any prime p ∈ [n₁ + 1, n₁ + k₁] forces 2p ∈ [n₂ + 1, n₂ + k₂] (via R3.double_in_second_block) and therefore 2(n₁ + 1) ≤ n₂ + k₂ ∧ n₂ + 1 ≤ 2(n₁ + k₁).
4. double_of_large_prime_factor (Smoothness Theorem): inside the prime-present tight window, every n₁ + i whose double 2(n₁ + i) misses [n₂ + 1, n₂ + k₂] is unconditionally (2k₁ + k₂ - 3)-smooth (all prime factors < 2k₁ + k₂ - 2).

Residual Disjoint Non-Vacuous Hypotheses (n₁ > 2k₁ + k₂):
- H1: both blocks are prime-free (witnessed by (3,3,33,48), (3,3,53,97), (3,3,54,74), (3,3,168,322), (4,3,53,74))
- H2: prime-present tight window with doubled-prime containment, prime-free second block, and (2k₁ + k₂ - 3)-smoothness outside half-window (witnessed by (3,3,11,25), (4,3,13,33), (4,3,21,43))

```
