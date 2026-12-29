# LeftToSolve Official Submission Guide (`mo-330240.R2.H2.R1`)

## File Placement
Place the single Lean file at the exact repository path:
- `reductions/mo-330240.R2.H2.R1.lean`

## Target & Prerequisite
- **Target**: `OMA.R_mo_330240_R2.H2`
- **Prerequisite (already on `main`)**: `reductions/mo-330240.R2.lean`
- **Theorem**: `OMA.R_mo_330240_R2_H2_R1.main : H1 → H2 → OMA.R_mo_330240_R2.H2`

## Official Verification Commands (Lean 4.33.1)
```bash
python3 tools/lint.py reductions/mo-330240.R2.H2.R1.lean data/catalog.json
tools/check.sh reductions/mo-330240.R2.H2.R1.lean
```

## PR Description Template
- **Title**: `Reduce mo-330240.R2.H2: close 9/20 (45%) mod-256 residue classes via mod-512 Lucas band`
- **Body**:
  Extends the Lucas bitmask band method from `mo-330240.R2` (`W = 42`, mod 64) to `W = 117` (mod 512), unconditionally constructing monic pivots for 9 of the 20 mod-256 residue classes in `OMA.R_mo_330240_R2.H2` (`{31, 43, 47, 59, 63, 95, 107, 159, 175}`), leaving `H1` (`{123, 171, 187, 235, 251}`) and `H2` (`{111, 127, 191, 223, 239, 255}`).
  - Verified with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`), `tools/lint.py` (`ok: true`), `tools/oma_guard.lean` (`OMA guard: ok`), and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).
