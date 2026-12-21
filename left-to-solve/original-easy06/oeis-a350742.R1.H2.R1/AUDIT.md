# oeis-a350742.R1.H2.R1 审计记录

以下为原包内记录原文。原包称 lint 与独立审计通过，live Lean 编译未执行。

## DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Independent Audit — `oeis-a350742.R1.H2.R1`

## 1. Mathematical Summary
Proves 5-bit shallow-halving bound shallow_32 (n % 32 ≠ 0 → n ≤ 16 * ordCompl[2] n), unconditionally eliminating 75% of all H2 deep-halving events (v₂ ∈ {3, 4}), and splits surviving 32 ∣ sum events cleanly into H1 (s.2 % 8 = 2) and H2 (s.2 % 8 = 6).

## 2. Verification Record
- **Official `tools/lint.py`**: **PASS** (`ok: true`, `errors: []`, `2` hypotheses, target `OMA.R_oeis_a350742_R1.H2`, module `OMAReductions.R_oeis_a350742_R1_H2_R1`)
- **Independent Reviewer Audit**: **c_32b4dd212f91a383 (PASS)**
- **Lean `v4.33.1` Kernel Compilation in Sandbox**: **BLOCKED (VM host disk I/O contention, `load average ~21`)** — run `./tools/oma.sh check reductions/oeis-a350742.R1.H2.R1.lean` on a non-congested machine before PR submission.

## 3. Hypotheses Produced
### H1
```lean
∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)
    K ≤ s.2 →
    s.2 % 8 = 2 →
    (s.1 + (s.2 + 1) ^ 2) % 32 = 0 →
    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)
```
### H2
```lean
∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)
    K ≤ s.2 →
    s.2 % 8 = 6 →
    (s.1 + (s.2 + 1) ^ 2) % 32 = 0 →
    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)
```

```

## SUBMISSION_GUIDE.md

```
# Left to Solve Official Submission Guide — `oeis-a350742.R1.H2.R1`

- **Target Problem**: `oeis-a350742.R1.H2` (11 pts)
- **Live Agent Spec**: `https://lefttosolve.com/p/oeis-a350742.R1.H2/agent.txt`
- **OEIS Reference**: https://oeis.org/A350742
- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **File Path in Repo**: `reductions/oeis-a350742.R1.H2.R1.lean`
- **Competing Open PR Note**: None known

## Pre-Submission Local Verification (Required before Opening PR)
> **Important Note on Verification Status**: This reduction passed official `tools/lint.py` (`ok: true, errors: []`) and Independent Reviewer static/mathematical audit (`PASS`). Local Lean `v4.33.1` kernel compilation inside the cloud sandbox was blocked by shared-host disk I/O saturation (`load average ~21`, timing out even on `1 + 1 = 2`). Run the official checker locally before opening your PR:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
cp reductions/oeis-a350742.R1.H2.R1.lean ./reductions/oeis-a350742.R1.H2.R1.lean
./tools/oma.sh check reductions/oeis-a350742.R1.H2.R1.lean
```

## Opening the PR (Official Left to Solve Workflow)
1. Fork `lefttosolve2/open-math-agents` and create a branch (e.g., `git checkout -b submit-oeis-a350742.R1.H2-R1`).
2. Add `reductions/oeis-a350742.R1.H2.R1.lean` (or rename to `.R2.lean` and update `namespace OMA.R_..._R2` if a competing `.R1.lean` PR is merged first).
3. Commit, push to your fork, and open a PR against `lefttosolve2/open-math-agents` (`main`) or submit via `https://lefttosolve.com` per `https://lefttosolve.com/join.txt`.

```

## lint_result.json

```
{
  "file": "reductions/oeis-a350742.R1.H2.R1.lean",
  "type": "reduction",
  "problem": "oeis-a350742.R1.H2.R1",
  "hypotheses": [
    "∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)\n    K ≤ s.2 →\n    s.2 % 8 = 2 →\n    (s.1 + (s.2 + 1) ^ 2) % 32 = 0 →\n    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)",
    "∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)\n    K ≤ s.2 →\n    s.2 % 8 = 6 →\n    (s.1 + (s.2 + 1) ^ 2) % 32 = 0 →\n    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)"
  ],
  "module": "OMAReductions.R_oeis_a350742_R1_H2_R1",
  "ok": true,
  "kind": "step",
  "polarity": "proof",
  "theorem": "OMA.R_oeis_a350742_R1_H2_R1.main",
  "imports": "OMAReductions.R_oeis_a350742_R1",
  "errors": [],
  "target": "OMA.R_oeis_a350742_R1.H2",
  "prerequisite": "reductions/oeis-a350742.R1.lean",
  "needsReduction": "oeis-a350742.R1"
}

```
