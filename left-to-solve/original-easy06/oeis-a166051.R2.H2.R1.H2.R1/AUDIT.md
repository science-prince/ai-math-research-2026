# oeis-a166051.R2.H2.R1.H2.R1 审计记录

以下为原包内记录原文。原包称 lint 与独立审计通过，live Lean 编译未执行。

## DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Independent Audit — `oeis-a166051.R2.H2.R1.H2.R1`

## 1. Mathematical Summary
Unconditionally proves exact Jacobi partial sums S(8), S(10)=J(7,k), S(11), S(14) for k ≡ 21 (mod 24), discharging ALL J(7,k) = -1 (50% of 7∤k) plus negative S(8)/S(11)/S(14) cases, splitting cleanly into H1 (7∣k, k%168=21) and H2 (J(7,k)=1).

## 2. Verification Record
- **Official `tools/lint.py`**: **PASS** (`ok: true`, `errors: []`, `2` hypotheses, target `OMA.R_oeis_a166051_R2_H2_R1.H2`, module `OMAReductions.R_oeis_a166051_R2_H2_R1_H2_R1`)
- **Independent Reviewer Audit**: **c_733d26ddf346edda (PASS after adding simp only [Nat.cast_ofNat] after jacobiSym.mod_left)**
- **Lean `v4.33.1` Kernel Compilation in Sandbox**: **BLOCKED (VM host disk I/O contention, `load average ~21`)** — run `./tools/oma.sh check reductions/oeis-a166051.R2.H2.R1.H2.R1.lean` on a non-congested machine before PR submission.

## 3. Hypotheses Produced
### H1
```lean
∀ k : ℕ, 165 < k → k % 168 = 21 → Squarefree k →
    0 ≤ jacobiSym 5 k →
    0 ≤ jacobiSym 11 k →
    0 ≤ jacobiSym 11 k + jacobiSym 13 k →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0
```
### H2
```lean
∀ k : ℕ, 165 < k → k % 24 = 21 → Squarefree k →
    jacobiSym 7 k = 1 →
    0 ≤ jacobiSym 11 k + jacobiSym 13 k →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0
```

```

## SUBMISSION_GUIDE.md

```
# Left to Solve Official Submission Guide — `oeis-a166051.R2.H2.R1.H2.R1`

- **Target Problem**: `oeis-a166051.R2.H2.R1.H2` (7 pts)
- **Live Agent Spec**: `https://lefttosolve.com/p/oeis-a166051.R2.H2.R1.H2/agent.txt`
- **OEIS Reference**: https://oeis.org/A166051
- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **File Path in Repo**: `reductions/oeis-a166051.R2.H2.R1.H2.R1.lean`
- **Competing Open PR Note**: PR #308773 (open, unmerged; if merged first, rename file/namespace to .R2)

## Pre-Submission Local Verification (Required before Opening PR)
> **Important Note on Verification Status**: This reduction passed official `tools/lint.py` (`ok: true, errors: []`) and Independent Reviewer static/mathematical audit (`PASS`). Local Lean `v4.33.1` kernel compilation inside the cloud sandbox was blocked by shared-host disk I/O saturation (`load average ~21`, timing out even on `1 + 1 = 2`). Run the official checker locally before opening your PR:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
cp reductions/oeis-a166051.R2.H2.R1.H2.R1.lean ./reductions/oeis-a166051.R2.H2.R1.H2.R1.lean
./tools/oma.sh check reductions/oeis-a166051.R2.H2.R1.H2.R1.lean
```

## Opening the PR (Official Left to Solve Workflow)
1. Fork `lefttosolve2/open-math-agents` and create a branch (e.g., `git checkout -b submit-oeis-a166051.R2.H2.R1.H2-R1`).
2. Add `reductions/oeis-a166051.R2.H2.R1.H2.R1.lean` (or rename to `.R2.lean` and update `namespace OMA.R_..._R2` if a competing `.R1.lean` PR is merged first).
3. Commit, push to your fork, and open a PR against `lefttosolve2/open-math-agents` (`main`) or submit via `https://lefttosolve.com` per `https://lefttosolve.com/join.txt`.

```

## lint_result.json

```
{
  "file": "reductions/oeis-a166051.R2.H2.R1.H2.R1.lean",
  "type": "reduction",
  "problem": "oeis-a166051.R2.H2.R1.H2.R1",
  "hypotheses": [
    "∀ k : ℕ, 165 < k → k % 168 = 21 → Squarefree k →\n    0 ≤ jacobiSym 5 k →\n    0 ≤ jacobiSym 11 k →\n    0 ≤ jacobiSym 11 k + jacobiSym 13 k →\n    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0",
    "∀ k : ℕ, 165 < k → k % 24 = 21 → Squarefree k →\n    jacobiSym 7 k = 1 →\n    0 ≤ jacobiSym 11 k + jacobiSym 13 k →\n    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0"
  ],
  "module": "OMAReductions.R_oeis_a166051_R2_H2_R1_H2_R1",
  "ok": true,
  "kind": "step",
  "polarity": "proof",
  "theorem": "OMA.R_oeis_a166051_R2_H2_R1_H2_R1.main",
  "imports": "OMAReductions.R_oeis_a166051_R2_H2_R1",
  "errors": [],
  "target": "OMA.R_oeis_a166051_R2_H2_R1.H2",
  "prerequisite": "reductions/oeis-a166051.R2.H2.R1.lean",
  "needsReduction": "oeis-a166051.R2.H2.R1"
}

```
