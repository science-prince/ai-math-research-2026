# Mathematical Report: `oeis-a307087.R1.H2.R1`

## 1. Target Problem & Node Status
- **Problem**: `#15` `oeis-a307087` (`lefttosolve2/open-math-agents`)
- **Parent Node**: `OMA.R_oeis_a307087_R1.H2` (0 competing PRs as of 2026-12-15)
- **Statement**: `∀ k : ℕ, ∃ B : ℕ, ∃ᶠ j : ℕ in atTop, let u := step^[j] (3*k+3, 6*k+6); u.1 + u.2 ≤ B`

## 2. Eliminated Affine Congruence Families (5 Disjoint Infinite Classes)
Using strong induction (`Nat.strong_induction_on`) and explicit multi-step affine orbit lemmas (`step_affine`), we unconditionally eliminate 5 disjoint infinite congruence classes:
1. `k = 4563 * t + 1306` — reaches `(0, 0)` in 5 steps (bounded by `B = 0`).
2. `k = 3978 * t + 1672` — reaches `(0, 0)` in 6 steps (bounded by `B = 0`).
3. `k = 59163 * t + 7141` — reaches `(0, 0)` in 5 steps (bounded by `B = 0`).
4. `k = 21450 * t + 17152` — contracts in 4 steps to `H2 (10384 * t + 8303)` with `10384 * t + 8303 < k`.
5. `k = 59163 * t + 27343` — contracts in 4 steps to `H2 (3280 * t + 1515)` with `3280 * t + 1515 < k`.

The remaining uncovered residues are cleanly partitioned by parity (`k % 2 = 0` into `H1`, `k % 2 = 1` into `H2`).

## 3. Verification
- **Lean 4.33.1 Strict Kernel**: `H2_R1_EXIT=0` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Official `lint.py --code`**: `{"ok": true, "errors": []}`
