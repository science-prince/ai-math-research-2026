# LeftToSolve Official Submission Guide (`oeis-a245688.R3.H3.R1`)

## File Placement
Place the single Lean file at the exact repository path:
- `reductions/oeis-a245688.R3.H3.R1.lean`

## Target & Prerequisite
- **Target**: `OMA.R_oeis_a245688_R3.H3`
- **Prerequisite (already on `main`)**: `reductions/oeis-a245688.R3.lean`
- **Theorem**: `OMA.R_oeis_a245688_R3_H3_R1.main : H1 → H2 → OMA.R_oeis_a245688_R3.H3`

## Official Verification Commands (Lean 4.33.1)
```bash
python3 tools/lint.py reductions/oeis-a245688.R3.H3.R1.lean data/catalog.json
tools/check.sh reductions/oeis-a245688.R3.H3.R1.lean
```

## PR Description Template
- **Title**: `Reduce oeis-a245688.R3.H3: unconditionally eliminate the even-even branch`
- **Body**:
  Unconditionally eliminates the entire even-even branch ($j \equiv k \equiv 0 \pmod 2$, $5 < F_j < F_k$, $n^2 + 1 = 5 F_j F_k$) of `OMA.R_oeis_a245688_R3.H3`, leaving only the odd-odd branches `H1` ($j \equiv 1 \pmod 4$) and `H2` ($j \equiv 3 \pmod 4$).
  - Credit: `@cngilliland` (formalized from `writeups/2026-12-17-A245688/EvenEven.md`, with helpers adapted from `MixedParity.lean`).
  - Verified with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`), `tools/lint.py` (`ok: true`), `tools/oma_guard.lean` (`OMA guard: ok`), and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).
