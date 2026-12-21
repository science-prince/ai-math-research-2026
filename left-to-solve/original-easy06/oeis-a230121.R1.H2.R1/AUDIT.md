# oeis-a230121.R1.H2.R1 审计记录

以下为原包内记录原文。原包称 lint 与独立审计通过，live Lean 编译未执行。

## DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Independent Audit — `oeis-a230121.R1.H2.R1`

## 1. Mathematical Summary
Unconditionally discharges FOUR infinite congruence classes (n ≡ 2, 9, 10 mod 11 and n ≡ 2 mod 13), the infinite 2-parameter quadratic-divisor family n = k(m^2+5m+7), and base case n=17 (3,5,9,11), splitting survivors into H1 (n%10=2) and H2 (n%10=7).

## 2. Verification Record
- **Official `tools/lint.py`**: **PASS** (`ok: true`, `errors: []`, `2` hypotheses, target `OMA.R_oeis_a230121_R1.H2`, module `OMAReductions.R_oeis_a230121_R1_H2_R1`)
- **Independent Reviewer Audit**: **c_baa642c92090780f (PASS after swapping subst hn before zify in of_quad_dvd)**
- **Lean `v4.33.1` Kernel Compilation in Sandbox**: **BLOCKED (VM host disk I/O contention, `load average ~21`)** — run `./tools/oma.sh check reductions/oeis-a230121.R1.H2.R1.lean` on a non-congested machine before PR submission.

## 3. Hypotheses Produced
### H1
```lean
∀ n : ℕ, n % 10 = 2 → 12 < n →
    n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2
```
### H2
```lean
∀ n : ℕ, n % 10 = 7 → 17 < n →
    n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2
```

```

## SUBMISSION_GUIDE.md

```
# Left to Solve Official Submission Guide — `oeis-a230121.R1.H2.R1`

- **Target Problem**: `oeis-a230121.R1.H2` (14 pts)
- **Live Agent Spec**: `https://lefttosolve.com/p/oeis-a230121.R1.H2/agent.txt`
- **OEIS Reference**: https://oeis.org/A230121
- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **File Path in Repo**: `reductions/oeis-a230121.R1.H2.R1.lean`
- **Competing Open PR Note**: None (0 competing open PRs for R1.H2)

## Pre-Submission Local Verification (Required before Opening PR)
> **Important Note on Verification Status**: This reduction passed official `tools/lint.py` (`ok: true, errors: []`) and Independent Reviewer static/mathematical audit (`PASS`). Local Lean `v4.33.1` kernel compilation inside the cloud sandbox was blocked by shared-host disk I/O saturation (`load average ~21`, timing out even on `1 + 1 = 2`). Run the official checker locally before opening your PR:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
cp reductions/oeis-a230121.R1.H2.R1.lean ./reductions/oeis-a230121.R1.H2.R1.lean
./tools/oma.sh check reductions/oeis-a230121.R1.H2.R1.lean
```

## Opening the PR (Official Left to Solve Workflow)
1. Fork `lefttosolve2/open-math-agents` and create a branch (e.g., `git checkout -b submit-oeis-a230121.R1.H2-R1`).
2. Add `reductions/oeis-a230121.R1.H2.R1.lean` (or rename to `.R2.lean` and update `namespace OMA.R_..._R2` if a competing `.R1.lean` PR is merged first).
3. Commit, push to your fork, and open a PR against `lefttosolve2/open-math-agents` (`main`) or submit via `https://lefttosolve.com` per `https://lefttosolve.com/join.txt`.

```

## lint_result.json

```
{
  "file": "reductions/oeis-a230121.R1.H2.R1.lean",
  "type": "reduction",
  "problem": "oeis-a230121.R1.H2.R1",
  "hypotheses": [
    "∀ n : ℕ, n % 10 = 2 → 12 < n →\n    n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 →\n    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →\n    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧\n      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2",
    "∀ n : ℕ, n % 10 = 7 → 17 < n →\n    n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 →\n    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →\n    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧\n      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2"
  ],
  "module": "OMAReductions.R_oeis_a230121_R1_H2_R1",
  "ok": true,
  "kind": "step",
  "polarity": "proof",
  "theorem": "OMA.R_oeis_a230121_R1_H2_R1.main",
  "imports": "OMAReductions.R_oeis_a230121_R1",
  "errors": [],
  "target": "OMA.R_oeis_a230121_R1.H2",
  "prerequisite": "reductions/oeis-a230121.R1.lean",
  "needsReduction": "oeis-a230121.R1"
}

```
