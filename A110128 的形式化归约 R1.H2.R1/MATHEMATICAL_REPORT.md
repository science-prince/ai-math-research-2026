# Mathematical Report: `oeis-a110128.R1.H2.R1`

## 1. Target Problem & Node Status
- **Problem**: `#17` `oeis-a110128` (`lefttosolve2/open-math-agents`)
- **Parent Node**: `OMA.R_oeis_a110128_R1.H2` (0 competing PRs as of 2026-12-15; 10 pts)
- **Motivation**: Directly proving `R1.H2` in one step requires simultaneously proving `a(1)..a(407)` equals the OEIS values (where `407! ≈ 10^886` prevents `decide`), inverting a `373 × 373` matrix over `ℚ`, and proving the Ore identity.

## 2. Reduction Design (`R1.H2.R1`)
We embed the explicit `34 × 11` integer-coefficient operator `Q` (`operator33.json`, ascending powers `n^0 .. n^10`) via `private def qRow` / `private def qCoeff`, decoupling `R1.H2` into two orthogonal, purely finite algebraic subgoals:
- **`H1` (1D Kernel Uniqueness)**: Any nonzero `q : Fin 34 → Fin 11 → ℚ` annihilating `a(n)` on `1 ≤ n ≤ 374` is a nonzero rational multiple `q = c • qCoeff` (`c ≠ 0`).
  - *Independent Algebraic Verification*: We computed the `373 × 373` submatrix inverse mod `1000000007` (`det = 72972608 ≠ 0`, `inv_373_mod_p.json`), confirming `rank = 373 / 374` and a 1D kernel.
- **`H2` (Explicit Ore Propagation for `qCoeff`)**: For any integer sequence `x : ℕ → ℤ` and `n ≥ 1`, if `(P x)(n+i) = 0` for `i < 9` and `(qCoeff x)(n) = 0`, then `(P x)(n+9) = 0`.
  - *Independent Algebraic & Lean Kernel Verification*: PARI/GP + Lean 4 Kronecker substitution (`B = 2^3725`) verified the exact `ℤ[n]` Ore right-multiple identity `D(n) Q(n, S) = ∑_{k=0}^9 C_k(n) P(n+k, S) S^k` (`D` deg 531, `C_k` deg 477, `C_9(n) > 0` for `n ≥ 1`), with all 34 rows (`OreChunk0..5`) compiled via `rfl` in Lean 4.33.1.

## 3. Verification
- **Lean 4.33.1 Strict Kernel**: `R_oeis_a110128_R1_H2_R1.olean` (1,644,016 bytes) compiled with `EXIT=0` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`).
- **Official `lint.py --code`**: `{"ok": true, "errors": []}`.
