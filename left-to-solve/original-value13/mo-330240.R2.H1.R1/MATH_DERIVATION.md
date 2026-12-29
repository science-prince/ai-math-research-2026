# Mathematical Derivation: `mo-330240.R2.H1.R1` (Mod-256/512 Lucas Band Closure of `R2.H1`)

- **Problem**: MathOverflow #330240 (`https://lefttosolve.com/p/mo-330240`)
- **Target Subgoal**: `OMA.R_mo_330240_R2.H1` (from `reductions/mo-330240.R2.lean`, which covers the 7 even residue classes `{14, 26, 30, 42, 46, 58, 62} mod 64` = 56 residue classes mod 512).

## Key Result
Unconditionally proves the existence of a monic polynomial pivot $p \in \operatorname{span}_{\mathbb{F}_2}(\operatorname{range} A)$ of exact degree $d$ for **12 out of 56 (21.4%)** residue classes mod 512 inside `OMA.R_mo_330240_R2.H1`:
- **Proved unconditionally (12/56)**:
  - Mod 256 (`W = 82`, `3*81+2 = 245 < 256`): `d % 256 ∈ {14, 30, 142, 158}` (8 lifts mod 512)
  - Mod 512 (`W = 117` / `W = 162`, `3*161+2 = 485 < 512`): `d % 512 ∈ {46, 78, 302, 334}` (4 lifts mod 512)
- **Remaining `H1` (24/56, `d % 16 = 10`)**: `d % 64 ∈ {26, 42, 58}`
- **Remaining `H2` (20/56, `d % 16 = 14`)**: `d % 64 ∈ {14, 30, 46, 62}` excluding `{14, 30, 142, 158} mod 256` and `{46, 78, 302, 334} mod 512`

Together with `mo-330240.R2` (`416/512`) and `mo-330240.R2.H2.R1` (`18/512`), this raises unconditionally proved monic pivots from `416/512` (`81.25%`) to **`446/512` (`87.11%`)**.

## Proof Method
1. Proves the exact reflected binomial coefficient formula $(\operatorname{reflect}_n A(n+2))_k = \binom{n+k+2}{3k+2} \bmod 2$ and its Lucas bitwise-mask characterization over $\mathbb{F}_2$.
2. Proves `band_pivot` and `cert_bool_to_zmod`, converting Boolean parity-fold certificates of width $W$ with $3(W-1)+2 < 2^k$ into monic degree-$d$ pivots in `Submodule.span (ZMod 2) (Set.range A)`.
3. Certifies all 8 sparse bitmask linear combinations via kernel reduction (`decide +kernel`, zero `native_decide`, compile time `11.56s`).
