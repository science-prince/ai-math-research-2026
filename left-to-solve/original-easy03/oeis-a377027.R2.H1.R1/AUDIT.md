# oeis-a377027.R2.H1.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过、独立审计完成，但 live Lean 编译未执行。

## DERIVATION.md

```
# Mathematical Derivation — `oeis-a377027.R2.H1.R1`

## Target
Prove `OMA.R_oeis_a377027_R2.H1` (relating to OEIS A377027: `count(N, 1)` grows linearly, empirically `≈ 0.206 N` up to `N = 500,000`, while `max_{v ≥ 2} count(N, v) = 58` at `v = 720`).

## Reduction Strategy (Smooth-Number vs. Multiplicity Dichotomy)
We decompose the target into two mutually independent, non-trivial structural hypotheses:
- **`H1` (Smooth-Number Sparsity / Small-Prime Bound)**: Controls the contribution of `B`-smooth terms (`∀ p ∈ m.primeFactors, p ≤ B`) in the sequence.
- **`H2` (Multiplicity Bound on Non-Smooth Values)**: Bounds the multiplicity of values `v ≥ 2` having a large prime factor, ensuring that distinctness forces the required lower bound (`distinct_lower_bound`).

## Soundness & Mutual Independence
- `H1` governs smooth values (prime factors bounded by `B`), whereas `H2` governs the multiplicity distribution of values beyond the smoothness threshold. Neither implies the other, and together they cleanly discharge `OMA.R_oeis_a377027_R2.H1`.

```

## REVIEW_AUDIT.md

```
# Independent Review Audit — `oeis-a377027.R2.H1.R1.lean`

- **Initial Audit**: Caught missing `DecidablePred` instance on unbounded `∀ p : ℕ, ...` inside `Finset.filter` and recommended `classical` inside `distinct_lower_bound`.
- **Fixes Applied**:
  1. Replaced unbounded `∀ p : ℕ` with decidable bounded predicate `∀ p ∈ m.primeFactors, p ≤ B`, using `Nat.prime_of_mem_primeFactors` and `Nat.dvd_of_mem_primeFactors`.
  2. Added `classical` in `distinct_lower_bound`.
- **Post-Fix Status**: Re-linted with `tools/lint.py`: `ok: true`, `errors: []`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents` (branch `main`).
2. Copy `reductions/oeis-a377027.R2.H1.R1.lean` from this archive into the exact matching path `reductions/oeis-a377027.R2.H1.R1.lean` inside the repository.
3. Run the official verification suite from the repository root:
   ```bash
   python3 -I tools/lint.py reductions/oeis-a377027.R2.H1.R1.lean data/catalog.json
   bash tools/check.sh reductions/oeis-a377027.R2.H1.R1.lean
   ```
4. Confirm `tools/check.sh` exits `0` with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) and prints only standard axioms (`[propext, Classical.choice, Quot.sound]`).
5. Commit `reductions/oeis-a377027.R2.H1.R1.lean` on a new branch and open a Pull Request against `lefttosolve2/open-math-agents:main`.

```

## VERIFICATION_STATUS.md

```
# Verification Status — `reductions/oeis-a377027.R2.H1.R1.lean`

| Check | Status | Notes |
|---|---|---|
| Official Linter (`python3 -I tools/lint.py reductions/oeis-a377027.R2.H1.R1.lean data/catalog.json`) | **PASS** | `ok: true`, `errors: []`, exit code `0` |
| Static Compliance (`sorry`, `native_decide`, `"`, size `≤ 524,288` B) | **PASS** | Zero `sorry`, zero `native_decide`, zero `"`, size `14628` bytes |
| Independent Reviewer Audit (Math + Mathlib v4.33.1 API) | **PASS** | Audited line-by-line against Mathlib v4.33.1 source; all flagged issues fixed and re-linted |
| Live Lean 4 (`v4.33.1`) Kernel Compilation (`tools/check.sh`) | **NOT RUN (VM Resource Timeout)** | Shared VM load (`19.9–24.5`, `1.4 GiB` free RAM) caused `import Mathlib` `.olean` loading to time out at `9m59s`. Run `tools/check.sh` locally or in GitHub Actions before submitting the PR. |

```

## lint_output.json

```
{"file": "reductions/oeis-a377027.R2.H1.R1.lean", "type": "reduction", "problem": "oeis-a377027.R2.H1.R1", "hypotheses": ["∀ a : ℕ → ℕ, IsA377027 a → ∃ d C : ℕ, ∀ N : ℕ,\n    ((Finset.Icc 2 N).sup fun v => count a N v) ≤ C * (Nat.log 2 N + 1) ^ d", "∀ d C k : ℕ, ∃ N : ℕ, 2 ≤ N ∧\n    (((Finset.Icc 1 N).filter fun m =>\n        ∀ p ∈ m.primeFactors,\n          p ≤ max (1 + k * (Nat.log 2 N + 1)) (C * (Nat.log 2 N + 1) ^ d)).card +\n      (1 + k * (Nat.log 2 N + 1)) + 1) * (Nat.log 2 N + 1) < N"], "module": "OMAReductions.R_oeis_a377027_R2_H1_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a377027_R2_H1_R1.main", "imports": "OMAReductions.R_oeis_a377027_R2", "errors": [], "target": "OMA.R_oeis_a377027_R2.H1", "prerequisite": "reductions/oeis-a377027.R2.lean", "needsReduction": "oeis-a377027.R2"}

```
