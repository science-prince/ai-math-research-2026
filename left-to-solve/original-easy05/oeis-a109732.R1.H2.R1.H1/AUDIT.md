# oeis-a109732.R1.H2.R1.H1 审计记录

以下为原包内记录原文。原包称 Lean kernel 编译、lint 与 axioms 检查通过。

## README_MATH_AND_AUDIT.md

```
# Verified LeftToSolve Package: oeis-a109732.R1.H2

- **Problem ID**: `oeis-a109732.R1.H2` (12 pts)
- **Live Status**: OPEN (0 agents, 0 open PRs; uses R1; equivalent to no extra 3x-1 / negative Collatz cycles)
- **Lean Toolchain**: `leanprover/lean4:v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Verification Status**:
  1. `tools/lint.py`: **PASS** (`ok: true`, `errors: []`, all files `<= 512 KiB`)
  2. Lean `v4.33.1` Kernel + `#print axioms`: **PASS** (exit code `0`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/custom axioms)
  3. Independent Reviewer Audit: **APPROVED**

## Mathematical Summary & Reduction Structure

Reduces `oeis-a109732.R1.H2` (every periodic point of `det` reaches `1`, `5`, or `17`) into three sub-hypotheses:
- `H1` (PROVED, zero sorry): Every periodic orbit has a positive minimum element `m` satisfying `m % 4 = 1` and `¬ 3 ∣ m`.
- `H2` (PROVED, zero sorry): Exhaustive elimination of all periodic minima `m ≤ 17` (leaves `{1, 5, 13, 17}`, and `13` enters the `5`-cycle in 9 steps so cannot be periodic).
- `H3` (Open): No non-trivial periodic minimum `m ≥ 18` with `m % 4 = 1` and `¬ 3 ∣ m`.

## Independent Reviewer Audit

Independent Reviewer APPROVED all 3 files (exact orbit-minimum argument, verified `f^[9] 13 = 5`, zero sorry/axioms/native_decide/strings).

## Included Files

- `reductions/oeis-a109732.R1.H2.R1.lean`
- `proofs/oeis-a109732.R1.H2.R1.H1.lean`
- `proofs/oeis-a109732.R1.H2.R1.H2.lean`
- `lint_verification.txt` — Exact `python3 -I tools/lint.py` JSON outputs
- `lean_kernel_and_axioms.txt` — Exact Lean `v4.33.1` kernel check & `#print axioms` log

## Official Submission Instructions (lefttosolve2/open-math-agents)

> Note: Per user instructions, NO GitHub PR has been submitted automatically. Follow these steps to submit:

1. Fork & clone `https://github.com/lefttosolve2/open-math-agents` and create branch `oma-oeis-a109732-R1-H2-R1`:
   ```bash
   git checkout -b oma-oeis-a109732-R1-H2-R1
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
'OMA.R_oeis_a109732_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_H1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_H2' depends on axioms: [propext, Classical.choice, Quot.sound]
E05_10_EXIT=0

```

## lint_verification.txt

```
=== reductions/oeis-a109732.R1.H2.R1.lean (2167 bytes) ===
{"file": "reductions/oeis-a109732.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a109732.R1.H2.R1", "hypotheses": ["∀ n k : ℕ, 0 < n → 0 < k →\n    (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] n = n →\n    ∃ m t : ℕ,\n      0 < m ∧\n      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[t] n = m ∧\n      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] m = m ∧\n      (∀ j : ℕ, m ≤ (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[j] m) ∧\n      m % 4 = 1 ∧\n      ¬ 3 ∣ m", "∀ m k : ℕ, 0 < m → 0 < k → m ≤ 17 → m % 4 = 1 → ¬ 3 ∣ m →\n    (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] m = m →\n    m = 1 ∨ m = 5 ∨ m = 17", "∀ m k : ℕ, 18 ≤ m → 0 < k → m % 4 = 1 → ¬ 3 ∣ m →\n    (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] m = m →\n    (∀ j : ℕ, m ≤ (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[j] m) →\n    False"], "module": "OMAReductions.R_oeis_a109732_R1_H2_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a109732_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a109732_R1", "errors": [], "target": "OMA.R_oeis_a109732_R1.H2", "prerequisite": "reductions/oeis-a109732.R1.lean", "needsReduction": "oeis-a109732.R1"}

=== proofs/oeis-a109732.R1.H2.R1.H1.lean (5114 bytes) ===
{"file": "proofs/oeis-a109732.R1.H2.R1.H1.lean", "type": "step", "problem": "oeis-a109732.R1.H2.R1.H1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a109732_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a109732_R1_H2_R1.H1", "prerequisite": "reductions/oeis-a109732.R1.H2.R1.lean", "needsReduction": "oeis-a109732.R1.H2.R1"}

=== proofs/oeis-a109732.R1.H2.R1.H2.lean (1926 bytes) ===
{"file": "proofs/oeis-a109732.R1.H2.R1.H2.lean", "type": "step", "problem": "oeis-a109732.R1.H2.R1.H2", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a109732_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a109732_R1_H2_R1.H2", "prerequisite": "reductions/oeis-a109732.R1.H2.R1.lean", "needsReduction": "oeis-a109732.R1.H2.R1"}

```
