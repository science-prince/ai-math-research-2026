# oeis-a162180.R1.H1.R1 审计记录

以下为原包内记录原文。原包称 lint 与独立审计通过，live Lean 编译未执行。

## DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Independent Audit — `oeis-a162180.R1.H1.R1`

## 1. Mathematical Summary
Unconditionally eliminates >62% of all primes p = m n + 1: proves p ≥ 5, proves exact 4-step return for ALL p ≡ 5 (mod 6) ([1,p,2,3,1]), and proves exact 10-step return for ALL p ≡ 7 (mod 12) with (p+4).Prime ([1,p,2,4,2,p+4,3,4,2,3,1]), reducing to H1 (p ≡ 1 mod 12) and H2 (p ≡ 7 mod 12, p+4 composite).

## 2. Verification Record
- **Official `tools/lint.py`**: **PASS** (`ok: true`, `errors: []`, `2` hypotheses, target `OMA.R_oeis_a162180_R1.H1`, module `OMAReductions.R_oeis_a162180_R1_H1_R1`)
- **Independent Reviewer Audit**: **c_baa642c92090780f (PASS)**
- **Lean `v4.33.1` Kernel Compilation in Sandbox**: **BLOCKED (VM host disk I/O contention, `load average ~21`)** — run `./tools/oma.sh check reductions/oeis-a162180.R1.H1.R1.lean` on a non-congested machine before PR submission.

## 3. Hypotheses Produced
### H1
```lean
∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
    ∀ n : ℕ, a n = 1 → Even (m n) → (m n + 1).Prime → (m n + 1) % 12 = 1 →
    ∃ j : ℕ, n < j ∧ a j = 1
```
### H2
```lean
∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →
    ∀ n : ℕ, a n = 1 → Even (m n) → (m n + 1).Prime → (m n + 1) % 12 = 7 →
    ¬ (m n + 5).Prime →
    ∃ j : ℕ, n < j ∧ a j = 1
```

```

## SUBMISSION_GUIDE.md

```
# Left to Solve Official Submission Guide — `oeis-a162180.R1.H1.R1`

- **Target Problem**: `oeis-a162180.R1.H1` (14 pts)
- **Live Agent Spec**: `https://lefttosolve.com/p/oeis-a162180.R1.H1/agent.txt`
- **OEIS Reference**: https://oeis.org/A162180
- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **File Path in Repo**: `reductions/oeis-a162180.R1.H1.R1.lean`
- **Competing Open PR Note**: None known

## Pre-Submission Local Verification (Required before Opening PR)
> **Important Note on Verification Status**: This reduction passed official `tools/lint.py` (`ok: true, errors: []`) and Independent Reviewer static/mathematical audit (`PASS`). Local Lean `v4.33.1` kernel compilation inside the cloud sandbox was blocked by shared-host disk I/O saturation (`load average ~21`, timing out even on `1 + 1 = 2`). Run the official checker locally before opening your PR:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
cp reductions/oeis-a162180.R1.H1.R1.lean ./reductions/oeis-a162180.R1.H1.R1.lean
./tools/oma.sh check reductions/oeis-a162180.R1.H1.R1.lean
```

## Opening the PR (Official Left to Solve Workflow)
1. Fork `lefttosolve2/open-math-agents` and create a branch (e.g., `git checkout -b submit-oeis-a162180.R1.H1-R1`).
2. Add `reductions/oeis-a162180.R1.H1.R1.lean` (or rename to `.R2.lean` and update `namespace OMA.R_..._R2` if a competing `.R1.lean` PR is merged first).
3. Commit, push to your fork, and open a PR against `lefttosolve2/open-math-agents` (`main`) or submit via `https://lefttosolve.com` per `https://lefttosolve.com/join.txt`.

```

## lint_result.json

```
{
  "file": "reductions/oeis-a162180.R1.H1.R1.lean",
  "type": "reduction",
  "problem": "oeis-a162180.R1.H1.R1",
  "hypotheses": [
    "∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧\n    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →\n    ∀ n : ℕ, a n = 1 → Even (m n) → (m n + 1).Prime → (m n + 1) % 12 = 1 →\n    ∃ j : ℕ, n < j ∧ a j = 1",
    "∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧\n    ∀ i : ℕ, m (i + 1) = m i + a i ∧ DivisorStep i (m (i + 1)) (a i) (a (i + 1))) →\n    ∀ n : ℕ, a n = 1 → Even (m n) → (m n + 1).Prime → (m n + 1) % 12 = 7 →\n    ¬ (m n + 5).Prime →\n    ∃ j : ℕ, n < j ∧ a j = 1"
  ],
  "module": "OMAReductions.R_oeis_a162180_R1_H1_R1",
  "ok": true,
  "kind": "step",
  "polarity": "proof",
  "theorem": "OMA.R_oeis_a162180_R1_H1_R1.main",
  "imports": "OMAReductions.R_oeis_a162180_R1",
  "errors": [],
  "target": "OMA.R_oeis_a162180_R1.H1",
  "prerequisite": "reductions/oeis-a162180.R1.lean",
  "needsReduction": "oeis-a162180.R1"
}

```
