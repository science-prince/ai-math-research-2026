# LeftToSolve Official Submission Guide (`oeis-a245688.R3.H2`)

## File Placement
Place the single Lean file at the exact repository path:
- `proofs/oeis-a245688.R3.H2.lean`

## Target & Prerequisite
- **Target**: `OMA.R_oeis_a245688_R3.H2`
- **Prerequisite (already on `main`)**: `reductions/oeis-a245688.R3.lean`
- **Theorem**: `OMA.solution : OMA.R_oeis_a245688_R3.H2`

## Official Verification Commands (Lean 4.33.1)
```bash
python3 tools/lint.py proofs/oeis-a245688.R3.H2.lean data/catalog.json
tools/check.sh proofs/oeis-a245688.R3.H2.lean
```

## PR Description Template
- **Title**: `Prove oeis-a245688.R3.H2 (mixed parity exclusion)`
- **Body**:
  Proves `OMA.R_oeis_a245688_R3.H2` (no solutions to $n^2 + 1 = 5 F_j F_k$ with $5 < F_j < F_k$ and odd index gap $(k - j) \bmod 2 = 1$).
  - Credit: `@cngilliland` (adapted from `writeups/2026-12-17-A245688/MixedParity.lean`, building on `broniu155`'s PR #215660).
  - Verified with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`), `tools/lint.py` (`ok: true`), `tools/oma_guard.lean` (`OMA guard: ok`), and `#print axioms OMA.solution` (`[propext, Classical.choice, Quot.sound]`).
