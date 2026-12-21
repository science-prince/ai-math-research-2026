# oeis-a381464.R2.H1.R1.H3.R1.H1 审计记录

以下为原包内记录原文。原包称 Lean kernel 编译、lint 与 axioms 检查通过。

## README_MATH_AND_AUDIT.md

```
# Verified LeftToSolve Package: oeis-a381464.R2.H1.R1.H3

- **Problem ID**: `oeis-a381464.R2.H1.R1.H3` (1 pts)
- **Live Status**: OPEN (0 agents, 0 open PRs; uses R1)
- **Lean Toolchain**: `leanprover/lean4:v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Verification Status**:
  1. `tools/lint.py`: **PASS** (`ok: true`, `errors: []`, all files `<= 512 KiB`)
  2. Lean `v4.33.1` Kernel + `#print axioms`: **PASS** (exit code `0`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/custom axioms)
  3. Independent Reviewer Audit: **APPROVED**

## Mathematical Summary & Reduction Structure

Reduces `oeis-a381464.R2.H1.R1.H3` (`t(t+1) = q r^2` or `t(t+2) = q r^2` for `r = m q`, `a m = q`) into three sub-hypotheses:
- `H1` (PROVED, zero sorry): When `q = k^2` is a perfect square, both `t(t+1) = (kr)^2` and `(t+1)^2 = (kr)^2 + 1` are unconditionally impossible by squeezing between consecutive squares.
- `H2` (Open): Non-square `q`, `t(t+1) ≠ q(mq)^2`.
- `H3` (Open): Non-square `q`, `(t+1)^2 ≠ q(mq)^2 + 1` (Pell-type branch).

## Independent Reviewer Audit

Independent Reviewer APPROVED both files (exact consecutive-squares squeeze for both shapes, zero sorry/axioms/native_decide/strings).

## Included Files

- `reductions/oeis-a381464.R2.H1.R1.H3.R1.lean`
- `proofs/oeis-a381464.R2.H1.R1.H3.R1.H1.lean`
- `lint_verification.txt` — Exact `python3 -I tools/lint.py` JSON outputs
- `lean_kernel_and_axioms.txt` — Exact Lean `v4.33.1` kernel check & `#print axioms` log

## Official Submission Instructions (lefttosolve2/open-math-agents)

> Note: Per user instructions, NO GitHub PR has been submitted automatically. Follow these steps to submit:

1. Fork & clone `https://github.com/lefttosolve2/open-math-agents` and create branch `oma-oeis-a381464-R2-H1-R1-H3-R1`:
   ```bash
   git checkout -b oma-oeis-a381464-R2-H1-R1-H3-R1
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
Lean 4.33.1 Kernel Verification (from /tmp/verify_batch2a.lean, -DautoImplicit=false -DrelaxedAutoImplicit=false)
Zero errors and zero warnings for both files of oeis-a381464.R2.H1.R1.H3:
'OMA.R_oeis_a381464_R2_H1_R1_H3_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_P_a381464_H1' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0

```

## lint_verification.txt

```
=== reductions/oeis-a381464.R2.H1.R1.H3.R1.lean (1722 bytes) ===
{"file": "reductions/oeis-a381464.R2.H1.R1.H3.R1.lean", "type": "reduction", "problem": "oeis-a381464.R2.H1.R1.H3.R1", "hypotheses": ["∀ q r t : ℕ, 2 ≤ q → 1 ≤ r → (∃ k : ℕ, q = k ^ 2) →\n    (t * (t + 1) = q * r ^ 2 ∨ t * (t + 2) = q * r ^ 2) → False", "∀ m q t : ℕ, 2 ≤ q → 2 ≤ m → a m = q → (¬ ∃ k : ℕ, q = k ^ 2) →\n    t * (t + 1) ≠ q * (m * q) ^ 2", "∀ m q t : ℕ, 2 ≤ q → 2 ≤ m → a m = q → (¬ ∃ k : ℕ, q = k ^ 2) →\n    (t + 1) ^ 2 ≠ q * (m * q) ^ 2 + 1"], "module": "OMAReductions.R_oeis_a381464_R2_H1_R1_H3_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a381464_R2_H1_R1_H3_R1.main", "imports": "OMAReductions.R_oeis_a381464_R2_H1_R1", "errors": [], "target": "OMA.R_oeis_a381464_R2_H1_R1.H3", "prerequisite": "reductions/oeis-a381464.R2.H1.R1.lean", "needsReduction": "oeis-a381464.R2.H1.R1"}

=== proofs/oeis-a381464.R2.H1.R1.H3.R1.H1.lean (1406 bytes) ===
{"file": "proofs/oeis-a381464.R2.H1.R1.H3.R1.H1.lean", "type": "step", "problem": "oeis-a381464.R2.H1.R1.H3.R1.H1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a381464_R2_H1_R1_H3_R1", "errors": [], "target": "OMA.R_oeis_a381464_R2_H1_R1_H3_R1.H1", "prerequisite": "reductions/oeis-a381464.R2.H1.R1.H3.R1.lean", "needsReduction": "oeis-a381464.R2.H1.R1.H3.R1"}

```
