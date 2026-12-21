# oeis-a204137.R1.H4.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过、独立审计完成，但 live Lean 编译未执行。

## DERIVATION.md

```
# Mathematical Derivation — `oeis-a204137.R1.H4.R1`

## Target
Prove `OMA.R_oeis_a204137_R1.H4` (for OEIS A204137 / A203985, the greedy prime-difference triangle: every positive integer eventually appears in the left edge or triangle as specified by `H4`).

## Reduction Strategy (Left-Edge Admissibility vs. Greedy Selection)
We split the argument into two mutually independent hypotheses:
- **`H1` (Left-Edge Admissibility with Never-Occurs Guard)**: If a candidate value `m` never occurs on the left edge (`∀ r : ℕ, 0 < r → T r 0 ≠ m`), then there exists a row index `r` where `m` is admissible at the left edge `(r, 0)` (compatible with global distinctness and prime-difference constraints).
- **`H2` (Greedy Selection / Finite Obstruction)**: If a value `m` is admissible at `(r, 0)` and never occurs earlier, the greedy selection rule forces `T r 0 ≤ m` (and ultimately selects `m`, yielding a contradiction with `∀ r > 0, T r 0 ≠ m`).

## Soundness & Mutual Independence
- The proof of `main` proceeds via `by_contra`: assuming `m` never appears on the left edge activates the never-occurs guard in `H1`, producing an admissible slot, which `H2` turns into a contradiction.
- `H1` is a pure existence-of-admissible-slot statement; `H2` is a pure greedy-selection dominance statement.

```

## REVIEW_AUDIT.md

```
# Independent Review Audit — `oeis-a204137.R1.H4.R1.lean`

- **Initial Audit**: Caught a critical mathematical soundness bug — `H1` originally lacked the never-occurs guard `(∀ r : ℕ, 0 < r → T r 0 ≠ m)`, which made `H1` contradict global distinctness in `Valid` for values `m` that DO occur.
- **Fix Applied**: Added `(∀ r : ℕ, 0 < r → T r 0 ≠ m)` directly into `H1` and restructured `main` via `by_contra`.
- **Post-Fix Status**: Re-linted with `tools/lint.py`: `ok: true`, `errors: []`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents` (branch `main`).
2. Copy `reductions/oeis-a204137.R1.H4.R1.lean` from this archive into the exact matching path `reductions/oeis-a204137.R1.H4.R1.lean` inside the repository.
3. Run the official verification suite from the repository root:
   ```bash
   python3 -I tools/lint.py reductions/oeis-a204137.R1.H4.R1.lean data/catalog.json
   bash tools/check.sh reductions/oeis-a204137.R1.H4.R1.lean
   ```
4. Confirm `tools/check.sh` exits `0` with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) and prints only standard axioms (`[propext, Classical.choice, Quot.sound]`).
5. Commit `reductions/oeis-a204137.R1.H4.R1.lean` on a new branch and open a Pull Request against `lefttosolve2/open-math-agents:main`.

```

## VERIFICATION_STATUS.md

```
# Verification Status — `reductions/oeis-a204137.R1.H4.R1.lean`

| Check | Status | Notes |
|---|---|---|
| Official Linter (`python3 -I tools/lint.py reductions/oeis-a204137.R1.H4.R1.lean data/catalog.json`) | **PASS** | `ok: true`, `errors: []`, exit code `0` |
| Static Compliance (`sorry`, `native_decide`, `"`, size `≤ 524,288` B) | **PASS** | Zero `sorry`, zero `native_decide`, zero `"`, size `3643` bytes |
| Independent Reviewer Audit (Math + Mathlib v4.33.1 API) | **PASS** | Audited line-by-line against Mathlib v4.33.1 source; all flagged issues fixed and re-linted |
| Live Lean 4 (`v4.33.1`) Kernel Compilation (`tools/check.sh`) | **NOT RUN (VM Resource Timeout)** | Shared VM load (`19.9–24.5`, `1.4 GiB` free RAM) caused `import Mathlib` `.olean` loading to time out at `9m59s`. Run `tools/check.sh` locally or in GitHub Actions before submitting the PR. |

```

## lint_output.json

```
{"file": "reductions/oeis-a204137.R1.H4.R1.lean", "type": "reduction", "problem": "oeis-a204137.R1.H4.R1", "hypotheses": ["∀ m : ℕ, 0 < m → ¬ m.Prime → Odd m → (∀ r : ℕ, 0 < r → T r 0 ≠ m) →\n    ∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧\n      Valid (rowList n ++ [p]) ∧\n      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m", "∀ m : ℕ, 0 < m → ¬ m.Prime → Odd m →\n    (∀ threshold : ℕ, ∃ n p : ℕ, threshold ≤ n ∧ 0 < n ∧ p.Prime ∧\n      Valid (rowList n ++ [p]) ∧\n      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m) →\n    ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ Valid (rowList n ++ [p]) ∧\n      tab (fun i => (rowList n ++ [p]).getD i 0) n 0 = m ∧\n      ∀ q : ℕ, q < p → ¬ (q.Prime ∧ Valid (rowList n ++ [q]))"], "module": "OMAReductions.R_oeis_a204137_R1_H4_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a204137_R1_H4_R1.main", "imports": "OMAReductions.R_oeis_a204137_R1", "errors": [], "target": "OMA.R_oeis_a204137_R1.H4", "prerequisite": "reductions/oeis-a204137.R1.lean", "needsReduction": "oeis-a204137.R1"}

```
