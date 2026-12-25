# LeftToSolve Submission: `OeisA4290.conjecture.R2.H2.R2.H2.R1` (v3 — H-length lint & oma_guard verified)

- **Reduction File**: `reductions/OeisA4290.conjecture.R2.H2.R2.H2.R1.lean`
- **Lean Toolchain**: `v4.33.1` with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (0 errors, 0 warnings)
- **Official Statement Guard (`tools/oma_guard.lean`)**: `OMA guard: ok`
- **Axioms Audit**: `[propext, Classical.choice, Quot.sound]`
- **Official Linter (`tools/lint.py`)**: `--code` `ok: true`, all `H` lengths `{1: 559, 2: 611}` (all ≤ 2000 chars), `theorem main` signature exact match (`main_regex=True`).
- **Layout Fix**: All `private lemma`/`private theorem` helpers placed before `def H1`, so `def H1 .. def Hk` are immediately followed by `theorem main`.
