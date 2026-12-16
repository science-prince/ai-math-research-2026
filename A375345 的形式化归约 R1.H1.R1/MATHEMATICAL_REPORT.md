# Mathematical Report: `oeis-a375345.R1.H1.R1`

## 1. Target Problem & Node Status
- **Problem**: `#18` `oeis-a375345` (`lefttosolve2/open-math-agents`)
- **Parent Node**: `OMA.R_oeis_a375345_R1.H1` (0 competing PRs as of 2026-12-15; 17 pts)
- **Falsification Check**: Full scan for `2 ≤ n ≤ 1,000,000` found 0 counterexamples (only 2 full-step jumps occur: `(5,1,3)` with prime `v=11`, and `(18,4,13)` with `v=51 < 13^2`).

## 2. Unconditionally Proved Lemmas & Eliminated Branch
In `OMA.R_oeis_a375345_R1_H1_R1`, we unconditionally prove:
1. **`n_add_m_le_b`**: Monotonic trajectory lower bound `n + m ≤ b n m`.
2. **`countdown_total_odd`**: Parity invariant `Odd (b n m + (n - 1 - m))` (since every step jump `g - 1` has odd `g ∣ b n m + r`).
3. **`parity_and_two_r_dvd`**: `r ∣ b n m` implies `Odd r`, `Even (b n m)`, and `2 * r ∣ b n m`.
4. **`four_r_le_b` & `r_mul_pred_le_b`**: Eliminates `b n m = 2 * r` (which forces `r = 3`, `v = 11` prime) and tightens to `4 * r ≤ b n m` and `r * (r - 1) ≤ b n m`.
5. **`no_prior_jump_case`**: Completely eliminates the zero-prior-jump case `b n m = n + m` (forcing `2n - 1 = r * p`, `r = p = (2n-1).minFac`, `v = r^2 + r - 1 < (r+1)^2`, hence `v.minFac < r`).

The remaining multi-jump branch (`n + m < b n m`) is cleanly reduced to:
- **`H1`**: Multi-jump linear core small-prime-factor bound (`n + m < b n m < 3 * n`, `Odd r`, `4 * r ≤ b n m`, `r * (r - 1) ≤ b n m`, `r ∣ b n m`).
- **`H2`**: Linear trajectory upper bound `∀ n m, 2 ≤ n → m ≤ n - 1 → b n m < 3 * n` (numerically `max(b/n) = 53/18 < 3` for `n ≤ 5000`).

## 3. Verification
- **Lean 4.33.1 Strict Kernel**: `STRICT_EXIT=0` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Official `lint.py --code`**: `{"ok": true, "errors": []}`
