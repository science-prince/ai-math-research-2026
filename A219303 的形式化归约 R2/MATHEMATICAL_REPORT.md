# Mathematical Report: `oeis-a219303.R2`

## 1. Target Problem & Node Status
- **Problem**: `#19` `oeis-a219303` (`lefttosolve2/open-math-agents`)
- **Statement**: `∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B` where `g x = Nat.sqrt x * (x - Nat.sqrt x ^ 2)`.
- **Orthogonality**: Root reduction `R2` is completely orthogonal to `R1` (`n ≤ 100` vs `100 < n`) and PR `#284809` (`R1.H2.R1`).

## 2. Unconditionally Proved Structural Theorems
In `OMA.R_oeis_a219303_R2`, we unconditionally prove:
1. **Global Growth Bound (`g_lt_two_mul`)**: For all `1 ≤ x`, `g x < 2 * x`.
2. **Exact Contraction Zone (`g_lt_self_iff`)**: For `2 ≤ Nat.sqrt x`, `g x < x ↔ x - Nat.sqrt x ^ 2 ≤ Nat.sqrt x + 1` (covering `r ≤ s + 1` for `x = s^2 + r`).
3. **Complete Fixed-Point Classification (`g_fixed_points`)**: `g x = x ↔ x = 0 ∨ x = 8` over all `ℕ`.

## 3. Safe Reduction (`H1`, `H2`)
- **`H1`**: Orbit boundedness for `n ≤ 1000`.
- **`H2`**: For `1000 < n` outside the contraction zone, either there exists a step `k` with `g^[k] n < n` or the orbit is bounded (avoiding false cycle-collapse traps such as `n = 355`).

## 4. Verification
- **Lean 4.33.1 Strict Kernel**: `COMPILE_EXIT=0` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Official `lint.py`**: `{"ok": true, "errors": []}`, target `type_of% @OMA.S_oeis_a219303.main`
