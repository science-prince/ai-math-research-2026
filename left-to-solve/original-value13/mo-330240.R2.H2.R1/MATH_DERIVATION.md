# Mathematical Derivation: `mo-330240.R2.H2.R1` (Mod-512 Lucas Band Closure of `R2.H2`)

- **Problem**: MathOverflow #330240 (`https://lefttosolve.com/p/mo-330240`)
- **Target Subgoal**: `OMA.R_mo_330240_R2.H2` (from `reductions/mo-330240.R2.lean`, which covers the 5 odd residue classes `{31, 43, 47, 59, 63} mod 64` = 20 residue classes mod 256).

## Key Result
Unconditionally proves the existence of a monic polynomial pivot $p \in \operatorname{span}_{\mathbb{F}_2}(\operatorname{range} A)$ of exact degree $d$ for **9 out of 20 (45.0%)** residue classes mod 256 inside `OMA.R_mo_330240_R2.H2`:
- **Proved unconditionally (9/20)**: `d % 256 ∈ {31, 43, 47, 59, 63, 95, 107, 159, 175}`
- **Remaining `H1` (5/20, `d % 16 = 11`)**: `d % 256 ∈ {123, 171, 187, 235, 251}` (down from 8/20, −37.5%)
- **Remaining `H2` (6/20, `d % 16 = 15`)**: `d % 256 ∈ {111, 127, 191, 223, 239, 255}` (down from 12/20, −50.0%)

## Proof Method
1. Establishes the exact reflected coefficient formula $(\operatorname{reflect}_n A(n+2))_k = \binom{n+k+2}{3k+2} \bmod 2$ and translates it via Lucas's theorem to the bitwise mask condition `(3*(n-d)+2) &&& (n+(n-d)+2) = 3*(n-d)+2`.
2. Extends the Lucas band width from `W = 42` (mod 64 in `R2`) to `W = 117` (mod 512, since `3 * 116 + 2 = 350 < 512 = 2^9`).
3. Certifies explicit sparse $\mathbb{F}_2$-linear combinations `s : List (Fin 117)` via kernel reduction (`decide +kernel`, zero `native_decide`) for all 18 mod-512 lifts of `{31, 43, 47, 59, 63, 95, 107, 159, 175} mod 256`, proving `p.coeff d = 1` and `p.coeff m = 0` for all $m > d$.
