# Mathematical Derivation: `oeis-a245688.R3.H3.R1` (Complete Even-Even Branch Exclusion)

- **Problem**: OEIS A245688 (`https://lefttosolve.com/p/oeis-a245688`)
- **Target Subgoal**: `OMA.R_oeis_a245688_R3.H3` (from `reductions/oeis-a245688.R3.lean`, covering $n^2 + 1 = 5 F_j F_k$ with $5 < F_j < F_k$, $(k - j) \bmod 2 = 0$, $3j < k$).
- **Attribution**: Proof credit `@cngilliland` (formalized from `writeups/2026-12-17-A245688/EvenEven.md` with reusable quadratic-character, sieve, and Lucas-identity helpers adapted from `MixedParity.lean`).

## Key Result
Unconditionally proves `even_even_false`: for all $n, j, k \in \mathbb{N}$ with $5 < F_j < F_k$, $j \equiv k \equiv 0 \pmod 2$, and $n^2 + 1 = 5 F_j F_k$, **`False`** holds!

This completely eliminates the even-even branch of `OMA.R_oeis_a245688_R3.H3`, reducing it to the two remaining odd-odd branches:
- **`H1`**: $j \equiv 1 \pmod 4$, $k \equiv 1 \pmod 2$, $3j < k$
- **`H2`**: $j \equiv 3 \pmod 4$, $k \equiv 1 \pmod 2$, $3j < k$

## Notable Algebraic Corrections Caught & Fixed During Formalization
1. `case2_ee`: $105 \bmod 16 = 9$ (not $1$), requiring exact multipliers `q := if d = 1 then 105 else if d = 5 then 21 else 15`.
2. `case3_ee`: exact Lucas identity $L(4 - 2u) = -3Y + 5X$ (prose had $4X$).
3. `case4_ee`: swapped $s \equiv 6 \pmod{16}$ ($w = -2$) and $s \equiv 10 \pmod{16}$ ($w = 2$), with final Jacobi symbol checks bridged via `js_ok 40` + `decide +kernel`.
4. `even_even_false`: for negative even indices $(J, K) = (-j, -k)$, used $F_J F_K = (-F_j)(-F_k) = F_j F_k$.
