# oeis-a230299.R1.H3.R2.H1 审计记录

以下为原包内记录原文。原包称 Lean kernel 编译、lint 与 axioms 检查通过。

## README_MATH_AND_AUDIT.md

```
# Verified LeftToSolve Package: oeis-a230299.R1.H3

- **Problem ID**: `oeis-a230299.R1.H3` (9 pts)
- **Live Status**: OPEN (0 agents; open PR #308481 uses R1, so we use R2)
- **Lean Toolchain**: `leanprover/lean4:v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Verification Status**:
  1. `tools/lint.py`: **PASS** (`ok: true`, `errors: []`, all files `<= 512 KiB`)
  2. Lean `v4.33.1` Kernel + `#print axioms`: **PASS** (exit code `0`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/custom axioms)
  3. Independent Reviewer Audit: **APPROVED**

## Mathematical Summary & Reduction Structure

Reduces `oeis-a230299.R1.H3` (multiples of 9 in `[10^k, 10^k + 9k)` under digit-add) into two sub-hypotheses:
- `H1` (PROVED, zero sorry): Adjacent-pair coalescence (`x` and `x+9` meet) implies simultaneous confluence of all multiples of 9 in `[10^k, 10^k + 9k)` to a single common target `y`, proved by deterministic-trajectory transitivity and strong induction on multiples of 9.
- `H2` (Open): Cofinal double-carry alignment for adjacent multiples of 9.

## Independent Reviewer Audit

Independent Reviewer APPROVED both files (exact namespace/import/target match, zero sorry/axioms/native_decide/strings, sound induction and confluence transitivity).

## Included Files

- `reductions/oeis-a230299.R1.H3.R2.lean`
- `proofs/oeis-a230299.R1.H3.R2.H1.lean`
- `lint_verification.txt` — Exact `python3 -I tools/lint.py` JSON outputs
- `lean_kernel_and_axioms.txt` — Exact Lean `v4.33.1` kernel check & `#print axioms` log

## Official Submission Instructions (lefttosolve2/open-math-agents)

> Note: Per user instructions, NO GitHub PR has been submitted automatically. Follow these steps to submit:

1. Fork & clone `https://github.com/lefttosolve2/open-math-agents` and create branch `oma-oeis-a230299-R1-H3-R2`:
   ```bash
   git checkout -b oma-oeis-a230299-R1-H3-R2
   ```
2. Copy the included `.lean` file(s) into the exact matching paths (`reductions/...` and `proofs/...`) in the repository root.
3. Re-run the official linter locally (optional sanity check):
   ```bash
   python3 -I tools/lint.py <file.lean> data/catalog.json
   ```
4. Commit and open a Pull Request against `lefttosolve2/open-math-agents:main`.
   - Note: Submit the reduction PR first (`reductions/...`), and once merged (or as a chained PR if supported), submit the zero-sorry step proof(s) (`proofs/...`).

```

## lean_kernel_and_axioms.txt

```
'OMA.R_oeis_a230299_R1_H3_R2.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_a230299_h3' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.R_oeis_a230299_R1_H1_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_a230299_h1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.R_oeis_a230299_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_a230299_h2' depends on axioms: [propext, Classical.choice, Quot.sound]
BATCH1_FIX_EXIT=0

```

## lint_verification.txt

```
=== reductions/oeis-a230299.R1.H3.R2.lean (3364 bytes) ===
{"file": "reductions/oeis-a230299.R1.H3.R2.lean", "type": "reduction", "problem": "oeis-a230299.R1.H3.R2", "hypotheses": ["∀ k : ℕ, 1 ≤ k →\n    (∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → (x + 9 < 10^k + 9*k) →\n      ∃ i j : ℕ, digitAdd^[i] x = digitAdd^[j] (x + 9)) →\n    ∃ y : ℕ, ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → ∃ j : ℕ, digitAdd^[j] x = y", "∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧\n    ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → (x + 9 < 10^k + 9*k) →\n      ∃ i j : ℕ,\n        digitAdd^[j] (x + 9) = digitAdd^[i] x + 9 ∧\n        91 ≤ digitAdd^[i] x % 100 ∧\n        (digitAdd^[i] x / 100) % 10 < 9"], "module": "OMAReductions.R_oeis_a230299_R1_H3_R2", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a230299_R1_H3_R2.main", "imports": "OMAReductions.R_oeis_a230299_R1", "errors": [], "target": "OMA.R_oeis_a230299_R1.H3", "prerequisite": "reductions/oeis-a230299.R1.lean", "needsReduction": "oeis-a230299.R1"}

=== proofs/oeis-a230299.R1.H3.R2.H1.lean (2512 bytes) ===
{"file": "proofs/oeis-a230299.R1.H3.R2.H1.lean", "type": "step", "problem": "oeis-a230299.R1.H3.R2.H1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a230299_R1_H3_R2", "errors": [], "target": "OMA.R_oeis_a230299_R1_H3_R2.H1", "prerequisite": "reductions/oeis-a230299.R1.H3.R2.lean", "needsReduction": "oeis-a230299.R1.H3.R2"}

```
