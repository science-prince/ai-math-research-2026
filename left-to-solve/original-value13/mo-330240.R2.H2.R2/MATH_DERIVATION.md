# Mathematical Derivation: `mo-330240.R2.H2.R2` (Mod-1024 Lucas Band Closure of `R2.H2`)

- **Problem**: MathOverflow #330240 (`https://lefttosolve.com/p/mo-330240`)
- **Target Subgoal**: `OMA.R_mo_330240_R2.H2` (5 odd classes `{31, 43, 47, 59, 63} mod 64` = 80 lifts mod 1024).

## Key Result
Upgrades `R2.H2.R1` (9/20 = 45.00%) to **42 / 80 (52.50%, i.e., 21/40 classes mod 512)** unconditionally proved via kernel-checked `decide +kernel` (zero `native_decide`):
- Mod 256 (`W = 48`): `{31, 47, 159, 175}` (16 lifts mod 1024)
- Mod 512 (`W ≤ 117`): `{43, 59, 63, 95, 107, 299, 315, 319, 351, 363}` (20 lifts mod 1024)
- Mod 1024 (`W ≤ 337`): `{111, 623, 127, 639, 191, 703}` (6 lifts mod 1024)

Remaining hypotheses:
- `H1` (`d % 16 = 11`): `d % 256 ∈ {123, 171, 187, 235, 251}` (20/80 lifts mod 1024)
- `H2` (`d % 16 = 15`): `d % 512 ∈ {223, 239, 255, 367, 383, 447, 479, 495, 511}` (18/80 lifts mod 1024, down 25% from `R2.H2.R1`)

Combined with `mo-330240.R2` (`832/1024`) and `mo-330240.R2.H1.R2` (`30/1024`), total unconditional monic pivot coverage reaches **`904 / 1024 = 88.28%`**.
