# oeis-a003016.R1.H2.R1.H1 审计记录

以下为原包内记录原文。原包称 Lean kernel 编译、lint 与 axioms 检查通过。

## README_MATH_AND_AUDIT.md

```
# Verified LeftToSolve Package: oeis-a003016.R1.H2

- **Problem ID**: `oeis-a003016.R1.H2` (17 pts)
- **Live Status**: OPEN (0 agents, 0 open PRs; uses R1)
- **Lean Toolchain**: `leanprover/lean4:v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Verification Status**:
  1. `tools/lint.py`: **PASS** (`ok: true`, `errors: []`, all files `<= 512 KiB`)
  2. Lean `v4.33.1` Kernel + `#print axioms`: **PASS** (exit code `0`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/custom axioms)
  3. Independent Reviewer Audit: **APPROVED**

## Mathematical Summary & Reduction Structure

Reduces `oeis-a003016.R1.H2` (Singmaster near-edge multiplicity bound) into three sub-hypotheses by column depth `k`:
- `H1` (PROVED, zero sorry): Fixed low columns `3 ≤ k ≤ 16` contribute at most 14 left-half solutions, proved via `OMA.R_oeis_a003016_R1.choose_row_inj`.
- `H2` (Open): Polylogarithmic near-edge columns `16 < k ≤ (log r)^2` with strengthened prime-power row ratio `16 * p^{v_p(n)} < s.sup Prod.fst` (discharging `≤ 16` via `near_edge_card_le_row_div_prime_power`).
- `H3` (Open): Intermediate near-edge columns `(log r)^2 < k < exp((log r)^(3/4))` with strengthened `16 * p^{v_p(n)}` ratio.

## Independent Reviewer Audit

Independent Reviewer APPROVED both files (clean 3-way filter partition, valid `choose_row_inj` and `near_edge_card_le_row_div_prime_power` invocations, zero sorry/axioms/native_decide/strings).

## Included Files

- `reductions/oeis-a003016.R1.H2.R1.lean`
- `proofs/oeis-a003016.R1.H2.R1.H1.lean`
- `lint_verification.txt` — Exact `python3 -I tools/lint.py` JSON outputs
- `lean_kernel_and_axioms.txt` — Exact Lean `v4.33.1` kernel check & `#print axioms` log

## Official Submission Instructions (lefttosolve2/open-math-agents)

> Note: Per user instructions, NO GitHub PR has been submitted automatically. Follow these steps to submit:

1. Fork & clone `https://github.com/lefttosolve2/open-math-agents` and create branch `oma-oeis-a003016-R1-H2-R1`:
   ```bash
   git checkout -b oma-oeis-a003016-R1-H2-R1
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
Lean 4.33.1 Kernel Verification (from /tmp/verify_batch2b.lean, -DautoImplicit=false -DrelaxedAutoImplicit=false)
Zero errors for both files of oeis-a003016.R1.H2:
'OMA.R_oeis_a003016_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_P_a003016_H2_H1' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0

```

## lint_verification.txt

```
=== reductions/oeis-a003016.R1.H2.R1.lean (5876 bytes) ===
{"file": "reductions/oeis-a003016.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a003016.R1.H2.R1", "hypotheses": ["∀ n : ℕ, ∀ s : Finset (ℕ × ℕ),\n    (∀ rk ∈ s, 3 ≤ rk.2 ∧ rk.2 ≤ 16 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n) →\n    s.card ≤ 14", "∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →\n    (∀ p : ℕ, (p ^ n.factorization p) ^ 4 < n) →\n    ∀ s : Finset (ℕ × ℕ),\n    (∀ p : ℕ, p.Prime → 16 * p ^ n.factorization p < s.sup Prod.fst) →\n    (∀ rk ∈ s, rk.1 ≤ n ∧ 16 < rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧\n      256 ≤ Real.log (rk.1 : ℝ) ∧\n      (rk.2 : ℝ) ≤ (Real.log (rk.1 : ℝ)) ^ 2) →\n    (∀ x ∈ s, ∀ y ∈ s, x.2 < y.2 →\n      n ∣ (Icc (x.1 - y.1 - (x.2 - 1)) (x.1 - y.1 + (y.2 - 1))).lcm id) →\n    s.card ≤ C", "∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →\n    (∀ p : ℕ, (p ^ n.factorization p) ^ 4 < n) →\n    ∀ s : Finset (ℕ × ℕ),\n    (∀ p : ℕ, p.Prime → 16 * p ^ n.factorization p < s.sup Prod.fst) →\n    (∀ rk ∈ s, rk.1 ≤ n ∧ 16 < rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧\n      256 ≤ Real.log (rk.1 : ℝ) ∧\n      (Real.log (rk.1 : ℝ)) ^ 2 < (rk.2 : ℝ) ∧\n      (rk.2 : ℝ) < Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4))) →\n    (∀ x ∈ s, ∀ y ∈ s, x.2 < y.2 →\n      n ∣ (Icc (x.1 - y.1 - (x.2 - 1)) (x.1 - y.1 + (y.2 - 1))).lcm id) →\n    s.card ≤ C"], "module": "OMAReductions.R_oeis_a003016_R1_H2_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a003016_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a003016_R1", "errors": [], "target": "OMA.R_oeis_a003016_R1.H2", "prerequisite": "reductions/oeis-a003016.R1.lean", "needsReduction": "oeis-a003016.R1"}

=== proofs/oeis-a003016.R1.H2.R1.H1.lean (678 bytes) ===
{"file": "proofs/oeis-a003016.R1.H2.R1.H1.lean", "type": "step", "problem": "oeis-a003016.R1.H2.R1.H1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a003016_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a003016_R1_H2_R1.H1", "prerequisite": "reductions/oeis-a003016.R1.H2.R1.lean", "needsReduction": "oeis-a003016.R1.H2.R1"}

```
