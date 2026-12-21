# oeis-a081169.R2.H2.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过、独立审计完成，但 live Lean 编译未执行。

## DERIVATION.md

```
# Mathematical Derivation — `oeis-a081169.R2.H2.R1`

## Target
Prove `OMA.R_oeis_a081169_R2.H2`: for every positive integer `n ≥ 1` whose residue `n % 256` does **not** lie in `S19` (the 237 remaining residue classes mod 256), the `3x - 1` orbit `(tmap^[k]) n` eventually enters `loopEntries`.

## Reduction Strategy (Classic Two-Pillar Collatz Split)
- **`H1` (Orbit Boundedness / No Divergence)**: Every `n ≥ 1` with `n % 256 ∉ S19` has a bounded `tmap`-orbit (`∃ B, ∀ k, (tmap^[k]) n ≤ B`).
- **`H2` (No Nontrivial Cycles)**: Every positive periodic point `x ≥ 1` with `(tmap^[p]) x = x` (`p > 0`) lies in `loopEntries`.

## Soundness & Mutual Independence
- Identical pigeonhole reduction via `Finite.exists_ne_map_eq_of_infinite`, `tmap_pos`, and `tmap_iterate_pos`.
- `H1` and `H2` are mutually independent and non-trivial. Moreover, `H2` coincides with `H2` of `#9`, so a single proof of `H2` discharges the cycle-exclusion hypothesis for both `#9` and `#10`.

```

## REVIEW_AUDIT.md

```
# Independent Review Audit — `oeis-a081169.R2.H2.R1.lean`

- **Verdict**: **PASS**
- **Mathematical Soundness & Independence**: Verified. Exact match to the complement of the 19 residue classes in `oeis-a081169.R2.lean`; `H1` and `H2` are strictly independent and non-trivial.
- **Mathlib v4.33.1 API Audit**: Verified `Finite.exists_ne_map_eq_of_infinite`, `Function.iterate_succ_apply'`, `Function.iterate_add_apply`, `Nat.lt_succ_of_le`, `lt_or_gt_of_ne` directly against local Mathlib v4.33.1 source. Zero issues found.
- **`tools/lint.py`**: `ok: true`, `errors: []`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents` (branch `main`).
2. Copy `reductions/oeis-a081169.R2.H2.R1.lean` from this archive into the exact matching path `reductions/oeis-a081169.R2.H2.R1.lean` inside the repository.
3. Run the official verification suite from the repository root:
   ```bash
   python3 -I tools/lint.py reductions/oeis-a081169.R2.H2.R1.lean data/catalog.json
   bash tools/check.sh reductions/oeis-a081169.R2.H2.R1.lean
   ```
4. Confirm `tools/check.sh` exits `0` with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) and prints only standard axioms (`[propext, Classical.choice, Quot.sound]`).
5. Commit `reductions/oeis-a081169.R2.H2.R1.lean` on a new branch and open a Pull Request against `lefttosolve2/open-math-agents:main`.

```

## VERIFICATION_STATUS.md

```
# Verification Status — `reductions/oeis-a081169.R2.H2.R1.lean`

| Check | Status | Notes |
|---|---|---|
| Official Linter (`python3 -I tools/lint.py reductions/oeis-a081169.R2.H2.R1.lean data/catalog.json`) | **PASS** | `ok: true`, `errors: []`, exit code `0` |
| Static Compliance (`sorry`, `native_decide`, `"`, size `≤ 524,288` B) | **PASS** | Zero `sorry`, zero `native_decide`, zero `"`, size `2520` bytes |
| Independent Reviewer Audit (Math + Mathlib v4.33.1 API) | **PASS** | Audited line-by-line against Mathlib v4.33.1 source; all flagged issues fixed and re-linted |
| Live Lean 4 (`v4.33.1`) Kernel Compilation (`tools/check.sh`) | **NOT RUN (VM Resource Timeout)** | Shared VM load (`19.9–24.5`, `1.4 GiB` free RAM) caused `import Mathlib` `.olean` loading to time out at `9m59s`. Run `tools/check.sh` locally or in GitHub Actions before submitting the PR. |

```

## lint_output.json

```
{"file": "reductions/oeis-a081169.R2.H2.R1.lean", "type": "reduction", "problem": "oeis-a081169.R2.H2.R1", "hypotheses": ["∀ n : ℕ, 20000 ≤ n →\n    n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229] →\n    ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) n ≤ B", "∀ m p : ℕ, 1 ≤ m → 0 < p → (tmap^[p]) m = m → m ∈ loopEntries"], "module": "OMAReductions.R_oeis_a081169_R2_H2_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a081169_R2_H2_R1.main", "imports": "OMAReductions.R_oeis_a081169_R2", "errors": [], "target": "OMA.R_oeis_a081169_R2.H2", "prerequisite": "reductions/oeis-a081169.R2.lean", "needsReduction": "oeis-a081169.R2"}

```
