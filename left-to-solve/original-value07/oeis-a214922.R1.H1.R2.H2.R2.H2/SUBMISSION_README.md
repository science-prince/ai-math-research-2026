# LeftToSolve Submission Package: `oeis-a214922.R1.H1.R2.H2.R2`

- **Parent problem**: `oeis-a214922.R1.H1.R2.H2` (7 points, sparsity of ternary exceptions $m \equiv 2 \pmod 8$ to $m = x^2 + y^2 + z^3$)
- **Repository**: `lefttosolve2/open-math-agents`
- **Naming note**: Uses `R2` (`reductions/oeis-a214922.R1.H1.R2.H2.R2.lean`) to avoid colliding with open PR #252346.
- **Lean toolchain**: `leanprover/lean4:v4.33.1` (Mathlib `v4.33.1`)
- **Verification**: `lint.py --code` passes (`"ok": true`, `"errors": []`) on all three files; Lean `v4.33.1` kernel compilation exits `0` with zero warnings and standard axioms only (`[propext, Classical.choice, Quot.sound]`).

## Included Files

1. `reductions/oeis-a214922.R1.H1.R2.H2.R2.lean`
   - Declares `OMA.R_oeis_a214922_R1_H1_R2_H2_R2.{H1, H2, H3, main}` proving `H1 → H2 → H3 → OMA.R_oeis_a214922_R1_H1_R2.H2`.
   - Zero extra `def`/`structure`, `3` hypotheses (`2 ≤ k ≤ 4`).
2. `proofs/oeis-a214922.R1.H1.R2.H2.R2.H1.lean`
   - Complete proof of `H1`: for $m \equiv 2 \pmod 8$, if $m - (4t+1)^3$ is prime (hence $\equiv 1 \pmod 4$), then $m = x^2 + y^2 + z^3$ via `Nat.Prime.sq_add_sq`.
3. `proofs/oeis-a214922.R1.H1.R2.H2.R2.H2.lean`
   - Complete proof of `H2`: for $m \equiv 2 \pmod 8$, if $(m - (2t)^3)/2$ is prime (hence $\equiv 1 \pmod 4$), then $m = x^2 + y^2 + z^3$ via `Nat.Prime.sq_add_sq` and $2(a^2+b^2) = (a+b)^2 + |a-b|^2$.

## C++ Empirical Scan (`4,000,000 ≤ m ≤ 20,000,000`, `m % 8 = 2`, 2,000,000 integers)

- Exceptions to $m = x^2 + y^2 + z^3$: `0`
- Not $p + (4t+1)^3$ (prime $p$): `3,708`
- Not $2p + (2t)^3$ (prime $p$): `17`
- Not either (`H3` exceptions): `1`

## Verification Logs (`verification/`)

- `lint_results.log`: `python3 research/meta/lint.py --code` output for all three files (`ok: true`).
- `lean_verify.log`: Lean `v4.33.1` kernel compilation + `#print axioms` (`[propext, Classical.choice, Quot.sound]`, `LEAN_EXIT=0`).
- `A214922_H2_R2_verify.lean`: Self-contained targeted-import verification mirror (`Mathlib.NumberTheory.SumTwoSquares`, `Mathlib.Data.Finset.Card`, `Mathlib.Tactic`).
