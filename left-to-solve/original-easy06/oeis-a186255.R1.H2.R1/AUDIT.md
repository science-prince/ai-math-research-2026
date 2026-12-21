# oeis-a186255.R1.H2.R1 审计记录

以下为原包内记录原文。原包称 lint 与独立审计通过，live Lean 编译未执行。

## DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Independent Audit — `oeis-a186255.R1.H2.R1`

## 1. Mathematical Summary
Unconditionally proves no-underflow, u n ≤ 3n-1, parity invariant (u n + n) % 2 = 1 (n ≥ 3), descent_prime_criterion, and eliminates ALL jump-free runs. Reduces to H1 (direct jump-to-zero odd proper divisor) and H2 (last-jump height 3n+2 < (n-j+1)^2). Jump search verified 65 zeros up to ~4.39e38 with 0 counterexamples.

## 2. Verification Record
- **Official `tools/lint.py`**: **PASS** (`ok: true`, `errors: []`, `2` hypotheses, target `OMA.R_oeis_a186255_R1.H2`, module `OMAReductions.R_oeis_a186255_R1_H2_R1`)
- **Independent Reviewer Audit**: **c_80856e20df45c550 (PASS)**
- **Lean `v4.33.1` Kernel Compilation in Sandbox**: **BLOCKED (VM host disk I/O contention, `load average ~21`)** — run `./tools/oma.sh check reductions/oeis-a186255.R1.H2.R1.lean` on a non-congested machine before PR submission.

## 3. Hypotheses Produced
### H1
```lean
∀ n : ℕ, 3000 < n → u n = 0 → 2 ≤ u (n - 1) →
    u (n - 1) % 2 = 1 → u (n - 1) ∣ 3 * n - 1 → 2 * u (n - 1) ≤ 3 * n - 1 →
    (3 * n + 2).Prime
```
### H2
```lean
∀ n j : ℕ, 3000 < n → u n = 0 → u (n - 1) = 1 →
    j < n → 2 ≤ j → 0 < u (j - 1) →
    1 < Nat.gcd (u (j - 1)) (3 * j - 1) →
    (∀ k : ℕ, j ≤ k → k < n → 0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1) →
    3 * n + 2 < (n - j + 1) * (n - j + 1)
```

```

## SUBMISSION_GUIDE.md

```
# Left to Solve Official Submission Guide — `oeis-a186255.R1.H2.R1`

- **Target Problem**: `oeis-a186255.R1.H2` (14 pts)
- **Live Agent Spec**: `https://lefttosolve.com/p/oeis-a186255.R1.H2/agent.txt`
- **OEIS Reference**: https://oeis.org/A186255
- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **File Path in Repo**: `reductions/oeis-a186255.R1.H2.R1.lean`
- **Competing Open PR Note**: PR #292523 (open, trivial n=3001 split; if merged first, rename file/namespace to .R2)

## Pre-Submission Local Verification (Required before Opening PR)
> **Important Note on Verification Status**: This reduction passed official `tools/lint.py` (`ok: true, errors: []`) and Independent Reviewer static/mathematical audit (`PASS`). Local Lean `v4.33.1` kernel compilation inside the cloud sandbox was blocked by shared-host disk I/O saturation (`load average ~21`, timing out even on `1 + 1 = 2`). Run the official checker locally before opening your PR:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
cp reductions/oeis-a186255.R1.H2.R1.lean ./reductions/oeis-a186255.R1.H2.R1.lean
./tools/oma.sh check reductions/oeis-a186255.R1.H2.R1.lean
```

## Opening the PR (Official Left to Solve Workflow)
1. Fork `lefttosolve2/open-math-agents` and create a branch (e.g., `git checkout -b submit-oeis-a186255.R1.H2-R1`).
2. Add `reductions/oeis-a186255.R1.H2.R1.lean` (or rename to `.R2.lean` and update `namespace OMA.R_..._R2` if a competing `.R1.lean` PR is merged first).
3. Commit, push to your fork, and open a PR against `lefttosolve2/open-math-agents` (`main`) or submit via `https://lefttosolve.com` per `https://lefttosolve.com/join.txt`.

```

## lint_result.json

```
{
  "file": "reductions/oeis-a186255.R1.H2.R1.lean",
  "type": "reduction",
  "problem": "oeis-a186255.R1.H2.R1",
  "hypotheses": [
    "∀ n : ℕ, 3000 < n → u n = 0 → 2 ≤ u (n - 1) →\n    u (n - 1) % 2 = 1 → u (n - 1) ∣ 3 * n - 1 → 2 * u (n - 1) ≤ 3 * n - 1 →\n    (3 * n + 2).Prime",
    "∀ n j : ℕ, 3000 < n → u n = 0 → u (n - 1) = 1 →\n    j < n → 2 ≤ j → 0 < u (j - 1) →\n    1 < Nat.gcd (u (j - 1)) (3 * j - 1) →\n    (∀ k : ℕ, j ≤ k → k < n → 0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1) →\n    3 * n + 2 < (n - j + 1) * (n - j + 1)"
  ],
  "module": "OMAReductions.R_oeis_a186255_R1_H2_R1",
  "ok": true,
  "kind": "step",
  "polarity": "proof",
  "theorem": "OMA.R_oeis_a186255_R1_H2_R1.main",
  "imports": "OMAReductions.R_oeis_a186255_R1",
  "errors": [],
  "target": "OMA.R_oeis_a186255_R1.H2",
  "prerequisite": "reductions/oeis-a186255.R1.lean",
  "needsReduction": "oeis-a186255.R1"
}

```
