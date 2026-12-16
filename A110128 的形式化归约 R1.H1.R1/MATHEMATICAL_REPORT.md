# Mathematical Report: `oeis-a110128.R1.H1.R1`

## 1. Target Problem & Node Status
- **Problem**: `#17` `oeis-a110128` (`lefttosolve2/open-math-agents`)
- **Parent Node**: `OMA.R_oeis_a110128_R1.H1` (0 competing PRs as of 2026-12-15; 10 pts)
- **Statement**: Existential statement `∃ q : Fin 34 → Fin 11 → ℚ, (∃ j d, q j d ≠ 0) ∧ ∀ n ≥ 1, ... = 0`.

## 2. Reduction Design
We eliminate the existential quantifier `∃ q` by embedding the exact 34×11 integer-coefficient annihilating operator $Q$ (`operator33.json`, order 33, degree $\le 10$ in $n$, ascending power order $d = 0 \dots 10$) as `private def Q_data : List (List ℤ)` and `private def Q (j : Fin 34) (d : Fin 11) : ℚ`.
- Non-triviality `Q 0 0 ≠ 0` is proved directly via `Int.cast_ne_zero.mpr (by decide)`.
- `OMA.R_oeis_a110128_R1.H1` is reduced to two clean subgoals for the fixed explicit operator `Q`:
  - **`H1`** (finite window): `Q` annihilates `a(n)` for all `1 ≤ n ≤ 374`.
  - **`H2`** (asymptotic tail): `Q` annihilates `a(n)` for all `375 ≤ n`.

## 3. Verification
- **Lean 4.33.1 Strict Kernel**: `EXIT=0` (45.3s, `-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Official `lint.py` (full & `--code`)**: `{"ok": true, "errors": []}`, target `OMA.R_oeis_a110128_R1.H1`
