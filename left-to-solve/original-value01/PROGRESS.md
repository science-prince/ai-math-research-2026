# LeftToSolve Research Progress (`lefttosolve_original_value_01_20261222.html`)

- **Date**: 2026-12-22
- **Official Repository**: `lefttosolve2/open-math-agents`
- **Toolchain**: Lean `v4.33.1` (`leanprover/lean4:v4.33.1`), `tools/lint.py` from `main`

## Summary Table

| # | Problem ID | Title | Official Status (`2026-12-22`) | Outcome | Artifact | Kernel / Axioms / Lint / Reviewer |
|---|---|---|---|---|---|---|
| 1 | `mo-319337` | Orthogonal Matrices and Cosets (translates) of Linear Subspaces | **Solved & merged on `main`** (`proofs/mo-319337.lean`, credit `@t1c1`, SHA `c8ca1a4a01753f7a82eca1e0829efaf0f9308767`) | **Skipped** (see `BLOCKED.md`) | N/A | Verified against `main` |
| 2 | `mse-4815847.R2.H2` | Split Pascal's triangle (without the 1s) with a straight line into two regions of equal sums · R2.H2 | **Open** (no merged proof or reduction on `main`; unmerged open PR `#315009`) | **Verified Non-Trivial Reduction** (`reductions/mse-4815847.R2.H2.R1.lean`) | `mse-4815847.R2.H2.R1_verified_20261222.zip` | Lean `v4.33.1` Exit `0` (0 errors, 0 warnings) · `[propext, Classical.choice, Quot.sound]` · `tools/lint.py` PASS (`ok: true`) · Reviewer 1 & 2 **APPROVED** |

## Detailed Achievement for `mse-4815847.R2.H2`

- **Computational Exhaustive Search (`N = 2..70`)**: Verified zero counterexamples (`|S+ - S-| = 0`) across all distinct linear separations for every `N ∈ [2, 70]`. Identified all 3 infinite near-tie families achieving `|Δ| = 2` (all in `-a/b > 1`), and proved empirically that `m ∈ (0, 1)` has minimum gap `2⌊N/2⌋`.
- **Complete Proof of the Entire Shallow-Slope Cone (`0 < -a/b < 1`, all `N ≥ 2`)**: In `reductions/mse-4815847.R2.H2.R1.lean`, `OMA.R_mse_4815847_R2_H2_R1.main` completely eliminates the entire `a * (a + b) < 0` half-cone for every `N ≥ 2` by combining central-spine dominance (via Pascal reflection `(r, k) ↦ (r, r - k)`) with exact even/odd hockey-stick column-prefix identities. This strictly strengthens unmerged PR `#315009`, which left `2a + b ≤ 0` as an open hypothesis.
- **Steep-Slope Eliminations (`0 < a, b < 0, 0 < a + b`)**: Eliminates all `N ≤ 4`, all very steep slopes `-a/b ≥ N - 3` (bottom-row dominance), and all lines violating `side(2, 1) < 0`, `0 < side(N, N / 2)`, or `side(N, N - 2) < 0`.
- **Remaining Open Hypotheses**: Cleanly split along `-a/b = 2` into two disjoint, non-vacuous open regimes:
  - `H1`: `5 ≤ N`, `1 < -a/b ≤ 2` (`0 < a + b`, `a + 2b ≤ 0`) with boundary inequalities.
  - `H2`: `6 ≤ N`, `2 < -a/b < N - 3` (`0 < a + 2b`, `a + (N - 3)b < 0`) with boundary inequalities.
