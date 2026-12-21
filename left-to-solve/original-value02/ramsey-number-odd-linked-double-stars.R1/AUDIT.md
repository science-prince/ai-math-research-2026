# ramsey-number-odd-linked-double-stars.R1 审计记录

原包独立审计结论见批次 AUDIT_SUMMARY.md；以下为单项包内记录原文。

## VERIFY_SUMMARY.txt

```
Problem: ramsey-number-odd-linked-double-stars (56 pts)
Deliverable: reductions/ramsey-number-odd-linked-double-stars.R1.lean
Status: STRICTLY VERIFIED (Pending Independent Reviewer Audit)

Verification Results:
- Lean v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false): EXIT=0, 0 warnings, 0 errors
- #print axioms OMA.R_ramsey_number_odd_linked_double_stars_R1.main: [propext, Classical.choice, Quot.sound]
- tools/lint.py: "ok": true, "errors": []

Unconditionally Proved Theorems Inside R1.lean:
1. Symmetry: oddLinkedDoubleStar n m p ⊑ G ↔ oddLinkedDoubleStar m n p ⊑ G via Fin.rev path reversal (reduces to m ≤ n).
2. Connectivity & exact bipartition cardinalities: |colorOf = true| = p + 1, |colorOf = false| = n + m + p, total n + m + 2p + 1.
3. Exact Ramsey Lower Bound 1: 2n + 2m + 2p - 1 ≤ N for all N ∈ ramseyOrders (witnessed by K_a ⊔ K_a and K_{a,a} for a = n + m + p - 1).
4. Exact Ramsey Lower Bound 2: n + m + 3p + 1 ≤ N for all N ∈ ramseyOrders (witnessed by K_{n+m+2p} ⊔ K_p and K_{n+m+2p, p}).

Residual Disjoint Non-Vacuous Upper-Bound Hypotheses (m ≤ n):
- H1: p + 2 ≤ n + m (2n + 2m + 2p - 1 regime)
- H2: m = 2, n + 1 ≤ p (n + 3p + 3 regime)
- H3: 3 ≤ m ≤ n, n + m ≤ p + 1 (n + m + 3p + 1 regime)

```
