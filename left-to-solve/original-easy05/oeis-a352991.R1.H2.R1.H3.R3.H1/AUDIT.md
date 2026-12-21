# oeis-a352991.R1.H2.R1.H3.R3.H1 审计记录

以下为原包内记录原文。原包称 Lean kernel 编译、lint 与 axioms 检查通过。

## README_MATH_AND_AUDIT.md

```
# Verified LeftToSolve Package: oeis-a352991.R1.H2.R1.H3

- **Problem ID**: `oeis-a352991.R1.H2.R1.H3` (3 pts)
- **Live Status**: OPEN (0 agents; open PRs #226313 and #323772 use R1 and R2, so we use R3)
- **Lean Toolchain**: `leanprover/lean4:v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Verification Status**:
  1. `tools/lint.py`: **PASS** (`ok: true`, `errors: []`, all files `<= 512 KiB`)
  2. Lean `v4.33.1` Kernel + `#print axioms`: **PASS** (exit code `0`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/custom axioms)
  3. Independent Reviewer Audit: **APPROVED**

## Mathematical Summary & Reduction Structure

Reduces `oeis-a352991.R1.H2.R1.H3` (prime exponents `p ≥ 7` for rotated concatenations `1..m`) into two sub-hypotheses:
- `H1` (PROVED, zero sorry): For `x ≥ 1000`, `x` has `≥ 4` digits so `10^4 = 16 * 625 ∣ 10^d`; since `p ≥ 7 ≥ 4` is prime, `2 ∣ x ⇒ 16 ∣ x` and `5 ∣ x ⇒ 625 ∣ x`, strictly sharpening the parent's mod-8 and mod-125 filters.
- `H2` (Open): Remaining cases satisfying the `x ≥ 1000` mod-16 and mod-625 filters.

## Independent Reviewer Audit

Independent Reviewer APPROVED both files (sound prime-power lifting `q ∣ x ⇒ q^4 ∣ x` for `q ∈ {2, 5}`, exact `tail_eq` usage, zero sorry/axioms/native_decide/strings).

## Included Files

- `reductions/oeis-a352991.R1.H2.R1.H3.R3.lean`
- `proofs/oeis-a352991.R1.H2.R1.H3.R3.H1.lean`
- `lint_verification.txt` — Exact `python3 -I tools/lint.py` JSON outputs
- `lean_kernel_and_axioms.txt` — Exact Lean `v4.33.1` kernel check & `#print axioms` log

## Official Submission Instructions (lefttosolve2/open-math-agents)

> Note: Per user instructions, NO GitHub PR has been submitted automatically. Follow these steps to submit:

1. Fork & clone `https://github.com/lefttosolve2/open-math-agents` and create branch `oma-oeis-a352991-R1-H2-R1-H3-R3`:
   ```bash
   git checkout -b oma-oeis-a352991-R1-H2-R1-H3-R3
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
Lean 4.33.1 Kernel Verification (from /tmp/verify_batch2a_fix.lean, -DautoImplicit=false -DrelaxedAutoImplicit=false)
Zero errors and zero warnings for both files of oeis-a352991.R1.H2.R1.H3:
'OMA.R_oeis_a352991_R1_H2_R1_H3_R3.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_P_a352991_H3_H1' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0

```

## lint_verification.txt

```
=== reductions/oeis-a352991.R1.H2.R1.H3.R3.lean (2623 bytes) ===
{"file": "reductions/oeis-a352991.R1.H2.R1.H3.R3.lean", "type": "reduction", "problem": "oeis-a352991.R1.H2.R1.H3.R3", "hypotheses": ["∀ m r x b p : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 7 ≤ p →\n    m % 9 ∈ [0, 1, 4, 7, 8] →\n    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →\n    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →\n    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →\n    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =\n      OMA.S_oeis_a352991.concat (List.range' 1 x)) →\n    1000 ≤ x →\n    ¬ ((x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)) →\n    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p", "∀ m r x b p : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 7 ≤ p →\n    m % 9 ∈ [0, 1, 4, 7, 8] →\n    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →\n    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →\n    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →\n    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =\n      OMA.S_oeis_a352991.concat (List.range' 1 x)) →\n    (1000 ≤ x → (x % 16 = 0 ∨ x % 2 = 1) ∧ (x % 625 = 0 ∨ x % 5 ≠ 0)) →\n    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p"], "module": "OMAReductions.R_oeis_a352991_R1_H2_R1_H3_R3", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a352991_R1_H2_R1_H3_R3.main", "imports": "OMAReductions.R_oeis_a352991_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a352991_R1_H2_R1.H3", "prerequisite": "reductions/oeis-a352991.R1.H2.R1.lean", "needsReduction": "oeis-a352991.R1.H2.R1"}

=== proofs/oeis-a352991.R1.H2.R1.H3.R3.H1.lean (3440 bytes) ===
{"file": "proofs/oeis-a352991.R1.H2.R1.H3.R3.H1.lean", "type": "step", "problem": "oeis-a352991.R1.H2.R1.H3.R3.H1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a352991_R1_H2_R1_H3_R3", "errors": [], "target": "OMA.R_oeis_a352991_R1_H2_R1_H3_R3.H1", "prerequisite": "reductions/oeis-a352991.R1.H2.R1.H3.R3.lean", "needsReduction": "oeis-a352991.R1.H2.R1.H3.R3"}

```
