# LeftToSolve Official Submission Guide (`mo-330240.R2.H1.R1`)

## File Placement
Place the single Lean file at the exact repository path:
- `reductions/mo-330240.R2.H1.R1.lean`

## Target & Prerequisite
- **Target**: `OMA.R_mo_330240_R2.H1`
- **Prerequisite (already on `main`)**: `reductions/mo-330240.R2.lean`
- **Theorem**: `OMA.R_mo_330240_R2_H1_R1.main : H1 → H2 → OMA.R_mo_330240_R2.H1`

## Official Verification Commands (Lean 4.33.1)
```bash
python3 tools/lint.py reductions/mo-330240.R2.H1.R1.lean data/catalog.json
tools/check.sh reductions/mo-330240.R2.H1.R1.lean
```

## PR Description Template
- **Title**: `Reduce mo-330240.R2.H1: close 12/56 (21.4%) mod-512 residue classes via Lucas band`
- **Body**:
  Extends the Lucas bitmask band method from `mo-330240.R2` (`W = 42`, mod 64) to mod 256 (`W = 82`) and mod 512 (`W = 117`, `162`), unconditionally proving monic pivots for `{14, 30, 142, 158} mod 256` and `{46, 78, 302, 334} mod 512` (12/56 lifts of `OMA.R_mo_330240_R2.H1`), leaving `H1` (`d % 64 ∈ {26, 42, 58}`) and `H2` (remaining 20/56 `d % 16 = 14` lifts).
  - Verified with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`), `tools/lint.py` (`ok: true`), `tools/oma_guard.lean` (`OMA guard: ok`), and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).
