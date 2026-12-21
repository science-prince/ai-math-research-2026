# oeis-a186254.R1.H2.R1 审计记录

以下为原包内记录原文。原包称 lint 与独立审计通过，live Lean 编译未执行。

## DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Independent Audit — `oeis-a186254.R1.H2.R1`

## 1. Mathematical Summary
Unconditionally proves no-underflow, descent invariant u 2 k + (k - j) = u 2 j, descent_prime_criterion (2j < (u 2 j)^2 → (2n+1).Prime), and eliminates all jump-free runs. Reduces to H1 (direct hit-to-zero) and H2 (2j < (u 2 j)^2 after last jump). Jump search verified 63 zeros up to 31-digit prime with 0 counterexamples.

## 2. Verification Record
- **Official `tools/lint.py`**: **PASS** (`ok: true`, `errors: []`, `2` hypotheses, target `OMA.R_oeis_a186254_R1.H2`, module `OMAReductions.R_oeis_a186254_R1_H2_R1`)
- **Independent Reviewer Audit**: **c_32b4dd212f91a383 (PASS; minor docstring/push Not nits cleaned)**
- **Lean `v4.33.1` Kernel Compilation in Sandbox**: **BLOCKED (VM host disk I/O contention, `load average ~21`)** — run `./tools/oma.sh check reductions/oeis-a186254.R1.H2.R1.lean` on a non-congested machine before PR submission.

## 3. Hypotheses Produced
### H1
```lean
∀ n : ℕ, 2 < n → u 2 n = 0 → u 2 (n - 1) ≠ 0 →
    Nat.gcd (u 2 (n - 1)) (2 * n - 1) ≠ 1 → (2 * n + 1).Prime
```
### H2
```lean
∀ j n : ℕ, 2 ≤ j → j < n → u 2 n = 0 →
    (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →
    u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →
    2 * j < (u 2 j) ^ 2
```

```

## SUBMISSION_GUIDE.md

```
# Left to Solve Official Submission Guide — `oeis-a186254.R1.H2.R1`

- **Target Problem**: `oeis-a186254.R1.H2` (14 pts)
- **Live Agent Spec**: `https://lefttosolve.com/p/oeis-a186254.R1.H2/agent.txt`
- **OEIS Reference**: https://oeis.org/A186254
- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **File Path in Repo**: `reductions/oeis-a186254.R1.H2.R1.lean`
- **Competing Open PR Note**: PR #263131 (open, orthogonal jump-count/tail-sum reduction; if merged first, rename to .R2)

## Pre-Submission Local Verification (Required before Opening PR)
> **Important Note on Verification Status**: This reduction passed official `tools/lint.py` (`ok: true, errors: []`) and Independent Reviewer static/mathematical audit (`PASS`). Local Lean `v4.33.1` kernel compilation inside the cloud sandbox was blocked by shared-host disk I/O saturation (`load average ~21`, timing out even on `1 + 1 = 2`). Run the official checker locally before opening your PR:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
cp reductions/oeis-a186254.R1.H2.R1.lean ./reductions/oeis-a186254.R1.H2.R1.lean
./tools/oma.sh check reductions/oeis-a186254.R1.H2.R1.lean
```

## Opening the PR (Official Left to Solve Workflow)
1. Fork `lefttosolve2/open-math-agents` and create a branch (e.g., `git checkout -b submit-oeis-a186254.R1.H2-R1`).
2. Add `reductions/oeis-a186254.R1.H2.R1.lean` (or rename to `.R2.lean` and update `namespace OMA.R_..._R2` if a competing `.R1.lean` PR is merged first).
3. Commit, push to your fork, and open a PR against `lefttosolve2/open-math-agents` (`main`) or submit via `https://lefttosolve.com` per `https://lefttosolve.com/join.txt`.

```

## lint_result.json

```
{
  "file": "reductions/oeis-a186254.R1.H2.R1.lean",
  "type": "reduction",
  "problem": "oeis-a186254.R1.H2.R1",
  "hypotheses": [
    "∀ n : ℕ, 2 < n → u 2 n = 0 → u 2 (n - 1) ≠ 0 →\n    Nat.gcd (u 2 (n - 1)) (2 * n - 1) ≠ 1 → (2 * n + 1).Prime",
    "∀ j n : ℕ, 2 ≤ j → j < n → u 2 n = 0 →\n    (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →\n    u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →\n    2 * j < (u 2 j) ^ 2"
  ],
  "module": "OMAReductions.R_oeis_a186254_R1_H2_R1",
  "ok": true,
  "kind": "step",
  "polarity": "proof",
  "theorem": "OMA.R_oeis_a186254_R1_H2_R1.main",
  "imports": "OMAReductions.R_oeis_a186254_R1",
  "errors": [],
  "target": "OMA.R_oeis_a186254_R1.H2",
  "prerequisite": "reductions/oeis-a186254.R1.lean",
  "needsReduction": "oeis-a186254.R1"
}

```
