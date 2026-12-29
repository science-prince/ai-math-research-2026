# Mathematical Derivation: `mo-330240.R2.H1.R2` (Mod-1024 Lucas Band Closure of `R2.H1`)

- **Problem**: MathOverflow #330240 (`https://lefttosolve.com/p/mo-330240`)
- **Target Subgoal**: `OMA.R_mo_330240_R2.H1` (7 even classes `{14, 26, 30, 42, 46, 58, 62} mod 64` = 112 lifts mod 1024).

## Key Result
Upgrades `R2.H1.R1` (12/56 = 21.43%) to **30 / 112 (26.79%)** lifts mod 1024 unconditionally proved via kernel-checked `decide +kernel` (zero `set_option`, zero `native_decide`):
- Mod 256 (`W = 82`): `r ∈ {14, 30, 142, 158}` (16 lifts mod 1024)
- Mod 512 (`W = 117, 162`): `r ∈ {46, 78, 302, 334}` (8 lifts mod 1024)
- Mod 1024 (`W = 202`): `r ∈ {26, 282, 538, 794}` — closes ALL of `d % 256 = 26` (4 lifts mod 1024)
- Mod 1024 (`W = 337`): `r ∈ {62, 574}` — closes ALL of `d % 512 = 62` (2 lifts mod 1024)

Remaining hypotheses:
- `H1`: 44 lifts mod 1024 (`d % 64 ∈ {26, 42, 58}`, `d % 256 ≠ 26`)
- `H2`: 38 lifts mod 1024 (`d % 64 ∈ {14, 30, 46, 62}` excluding closed lifts)
