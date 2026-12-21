Blocked & Cautionary Items — LeftToSolve Original Easy 01
1. HARD BLOCKED (Do NOT Submit PR)
Problem #7: oeis-a029766
Upstream Statement: statements/oeis-a029766.lean

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card (UnaryBinary n) = n.factorial * a040039 (n - 1)

Why Blocked: Confirmed formalization bug (Active Statement Audit Flag).
Upstream GitHub issues: #157239, #174734 (flagged 2026-12-01).
Existing unmerged disproof PRs: #154882, #214875.
Mathematical discrepancy at n = 3:
LHS = Nat.card (UnaryBinary 3) = 9 (3 trees on Fin 3 × 3 choices of root, all having max degree ≤ 2 so every vertex has ≤ 2 children).
RHS = 3! * a040039 (3 - 1) = 6 * binaryPartitions 2 = 6 * 2 = 12.
Thus 9 ≠ 12, making the Lean statement literally false at n = 3.
Furthermore, the OEIS A029766 prose description itself conflicts with its data table starting at n = 4 (related to A040039 / A033485).
Repository Policy (join.txt:71): Translation / formalization mismatches must NEVER be submitted as disproof PRs; they belong to statement-audit issues, not proofs/. Therefore, we explicitly withhold any disproof PR for oeis-a029766.


2. CAUTIONARY ITEMS (Verified, But Check Upstream Audit / Competing PRs Before Submitting)
Problem #1: mse-4848183
Status: proofs/mse-4848183.lean passed tools/lint.py (ok: true) and Lean v4.33.1 kernel compilation (0 errors, 0 warnings).
Caution: Active Statement Audit Flag (2026-11-30) noting that statements/mse-4848183.lean omits the tree property and optimality condition from the original MSE question, plus 5 open unmerged PRs (#122384, #127427, #149606, #213803, #315708). Do not submit unless the upstream audit resolves in favor of keeping the current statement.
Problem #2: mo-103196
Status: proofs/mo-103196.lean passed tools/lint.py (ok: true) and Lean v4.33.1 kernel compilation (0 errors; 2 minor warnings cleaned).
Caution: The upstream statement formalizes only the author's side-remark example (N ≥ 6, 4 + 4 = 8 < 5 + 6 = 11) rather than the open existence question, and there are already 5 open unmerged PRs (#165085, #166783, #167505, #215740, #224805).
Problem #8: oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3
Status: proofs/oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3.lean written and passed tools/lint.py (ok: true); pending Lean v4.33.1 kernel compile after VM restart.
Caution: Open unmerged PR #311088 (@vavo) targets this exact step. Check whether #311088 is merged before opening a duplicate PR.
