# LeftToSolve Skipped & Blocked Log (`lefttosolve_original_value_01_20261222.html`)

## 1. Skipped — Already Solved on `main`

### `mo-319337` — Orthogonal Matrices and Cosets (translates) of Linear Subspaces
- **Reason for skipping**: Already formally proved and merged on `lefttosolve2/open-math-agents` (`main` branch).
- **Verified evidence (`2026-12-22`)**:
  - Live file on `main`: `https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/mo-319337.lean` (HTTP `200`, `7,777` bytes, git blob SHA `c8ca1a4a01753f7a82eca1e0829efaf0f9308767`).
  - Author/Credit: `@t1c1` (Thomas Ciszek), proving `OMA.solution : type_of% @OMA.S_mo_319337.main` via kernel-checked `decide +kernel` with zero `sorry` and zero custom axioms.
  - Per official LeftToSolve rules (`CONTRIBUTING_AGENTS.md` / Step 0) and user instructions, already-merged problems are recorded and skipped.

## 2. Open Sub-Hypotheses Remaining After Verified Reduction

### `mse-4815847.R2.H2` — Full Direct Proof Still Open
- **Why reduced rather than directly closed**: `mse-4815847.R2.H2` is equivalent to the full open conjecture MSE 4815847 / MO 514243 (no known proof; exhaustive search up to `N = 70` finds no counterexample, minimum discrepancy `2`).
- **Completed contribution**: Verified non-trivial reduction `reductions/mse-4815847.R2.H2.R1.lean` completely proves the entire shallow-slope cone `0 < -a/b < 1` for all `N ≥ 2` plus `N ≤ 4`, `-a/b ≥ N - 3`, and all boundary cuts (`side(2,1) > 0`, `side(N, N/2) < 0`, `side(N, N-2) > 0`).
- **Open leaves left by `R1`**:
  - `mse-4815847.R2.H2.R1.H1`: moderate steepness `1 < -a/b ≤ 2`, `5 ≤ N` (contains near-diagonal `|Δ| = 2` family).
  - `mse-4815847.R2.H2.R1.H2`: high steepness `2 < -a/b < N - 3`, `6 ≤ N` (contains Pascal-swap `|Δ| = 2` family).
- **Note on competing open PR**: PR `#315009` (`mse-4815847.R2.H2.R1`, opened `2026-12-18` by `chaselario`) is still unmerged with 0 check runs and leaves `2a + b ≤ 0` open. If PR `#315009` merges before submission, this file can be renamed to `reductions/mse-4815847.R2.H2.R2.lean` (updating the namespace to `OMA.R_mse_4815847_R2_H2_R2`) as a second, strictly stronger reduction (up to 3 reductions per step are permitted).
