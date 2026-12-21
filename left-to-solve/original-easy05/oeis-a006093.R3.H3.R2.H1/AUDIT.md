# oeis-a006093.R3.H3.R2.H1 审计记录

以下为原包内记录原文。原包称 Lean kernel 编译、lint 与 axioms 检查通过。

## README_MATH_AND_AUDIT.md

```
# Verified LeftToSolve Package: oeis-a006093.R3.H3

- **Problem ID**: `oeis-a006093.R3.H3` (12 pts)
- **Live Status**: OPEN (0 agents; open PR #227349 uses R1, so we use R2)
- **Lean Toolchain**: `leanprover/lean4:v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Verification Status**:
  1. `tools/lint.py`: **PASS** (`ok: true`, `errors: []`, all files `<= 512 KiB`)
  2. Lean `v4.33.1` Kernel + `#print axioms`: **PASS** (exit code `0`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/custom axioms)
  3. Independent Reviewer Audit: **APPROVED**

## Mathematical Summary & Reduction Structure

Reduces `oeis-a006093.R3.H3` (distinct reciprocal-power sums over disjoint shifted-prime intervals) into three sub-hypotheses:
- `H1` (PROVED, zero sorry): 2-adic parity obstruction for even shifts `d ≥ 2` with `i = 1`: `b(1) = 2 + d` is even while all `b(k)` (`k ≥ 2`) are odd, so clearing denominators makes LHS odd and RHS even.
- `H2` (Open): Unit shifts `d = -1` or `d = 1`.
- `H3` (Open): Shifts `d ≥ 2` excluding the solved `i = 1 ∧ Even d` branch.

## Independent Reviewer Audit

Independent Reviewer APPROVED both files (sound 2-adic parity clearing-denominators proof, exact target match, zero sorry/axioms/native_decide/strings).

## Included Files

- `reductions/oeis-a006093.R3.H3.R2.lean`
- `proofs/oeis-a006093.R3.H3.R2.H1.lean`
- `lint_verification.txt` — Exact `python3 -I tools/lint.py` JSON outputs
- `lean_kernel_and_axioms.txt` — Exact Lean `v4.33.1` kernel check & `#print axioms` log

## Official Submission Instructions (lefttosolve2/open-math-agents)

> Note: Per user instructions, NO GitHub PR has been submitted automatically. Follow these steps to submit:

1. Fork & clone `https://github.com/lefttosolve2/open-math-agents` and create branch `oma-oeis-a006093-R3-H3-R2`:
   ```bash
   git checkout -b oma-oeis-a006093-R3-H3-R2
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
'OMA.R_oeis_a006093_R3_H3_R2.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.sol_05_H1' depends on axioms: [propext, Classical.choice, Quot.sound]
E05_05_EXIT=0

```

## lint_verification.txt

```
=== reductions/oeis-a006093.R3.H3.R2.lean (2671 bytes) ===
{"file": "reductions/oeis-a006093.R3.H3.R2.lean", "type": "reduction", "problem": "oeis-a006093.R3.H3.R2", "hypotheses": ["∀ (d : ℤ) (m j s t : ℕ), -1 ≤ d → d ≠ 0 → Even d →\n    0 < m → 1 ≤ j → j < s → s ≤ t →\n    intervalSum d m 1 j ≠ intervalSum d m s t", "∀ (d : ℤ) (m i j s t : ℕ), (d = -1 ∨ d = 1) → 0 < m → 0 < i → i ≤ j →\n    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →\n    let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)\n    let b (k : ℕ) := ((p k : ℤ) + d).toNat\n    let A := Icc i j\n    let B := Icc s t\n    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →\n    b t * (b s) ^ (B.card - 1 - A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →\n    intervalSum d m i j ≠ intervalSum d m s t", "∀ (d : ℤ) (m i j s t : ℕ), 2 ≤ d → ¬ (i = 1 ∧ Even d) → 0 < m → 0 < i → i ≤ j →\n    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →\n    let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)\n    let b (k : ℕ) := ((p k : ℤ) + d).toNat\n    let A := Icc i j\n    let B := Icc s t\n    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →\n    b t * (b s) ^ (B.card - 1 - A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →\n    intervalSum d m i j ≠ intervalSum d m s t"], "module": "OMAReductions.R_oeis_a006093_R3_H3_R2", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a006093_R3_H3_R2.main", "imports": "OMAReductions.R_oeis_a006093_R3", "errors": [], "target": "OMA.R_oeis_a006093_R3.H3", "prerequisite": "reductions/oeis-a006093.R3.lean", "needsReduction": "oeis-a006093.R3"}

=== proofs/oeis-a006093.R3.H3.R2.H1.lean (5935 bytes) ===
{"file": "proofs/oeis-a006093.R3.H3.R2.H1.lean", "type": "step", "problem": "oeis-a006093.R3.H3.R2.H1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a006093_R3_H3_R2", "errors": [], "target": "OMA.R_oeis_a006093_R3_H3_R2.H1", "prerequisite": "reductions/oeis-a006093.R3.H3.R2.lean", "needsReduction": "oeis-a006093.R3.H3.R2"}

```
