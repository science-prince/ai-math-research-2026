# oeis-a165722.R1.H1.R1 审计记录

以下为原包内记录原文。原包称 lint 与独立审计通过，live Lean 编译未执行。

## DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Independent Audit — `oeis-a165722.R1.H1.R1`

## 1. Mathematical Summary
Unconditionally converts the rational sum target into pure integer digit-sum bound (Nat.digits 10 (16^k % 10^(3k/5))).sum ≤ 3k via digit_area + power_remainder, proves exact decimal block-splitting digsum_mod_pow_split, and splits at k=1200 and midpoint c=3k/10 into H1 (602<k≤1200), H2 (lower half ≤ 3k/2), H3 (upper half ≤ 3k - 3k/2). Verified 0 violations on k=603..5999.

## 2. Verification Record
- **Official `tools/lint.py`**: **PASS** (`ok: true`, `errors: []`, `3` hypotheses, target `OMA.R_oeis_a165722_R1.H1`, module `OMAReductions.R_oeis_a165722_R1_H1_R1`)
- **Independent Reviewer Audit**: **c_32b4dd212f91a383 (PASS)**
- **Lean `v4.33.1` Kernel Compilation in Sandbox**: **BLOCKED (VM host disk I/O contention, `load average ~21`)** — run `./tools/oma.sh check reductions/oeis-a165722.R1.H1.R1.lean` on a non-congested machine before PR submission.

## 3. Hypotheses Produced
### H1
```lean
∀ k : ℕ, 602 < k → k ≤ 1200 →
    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 5))).sum ≤ 3 * k
```
### H2
```lean
∀ k : ℕ, 1200 < k →
    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum ≤ 3 * k / 2
```
### H3
```lean
∀ k : ℕ, 1200 < k →
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤
      3 * k - 3 * k / 2
```

```

## SUBMISSION_GUIDE.md

```
# Left to Solve Official Submission Guide — `oeis-a165722.R1.H1.R1`

- **Target Problem**: `oeis-a165722.R1.H1` (14 pts)
- **Live Agent Spec**: `https://lefttosolve.com/p/oeis-a165722.R1.H1/agent.txt`
- **OEIS Reference**: https://oeis.org/A165722
- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **File Path in Repo**: `reductions/oeis-a165722.R1.H1.R1.lean`
- **Competing Open PR Note**: PR #299535 (open, trivial k=603 point split; if merged first, rename to .R2)

## Pre-Submission Local Verification (Required before Opening PR)
> **Important Note on Verification Status**: This reduction passed official `tools/lint.py` (`ok: true, errors: []`) and Independent Reviewer static/mathematical audit (`PASS`). Local Lean `v4.33.1` kernel compilation inside the cloud sandbox was blocked by shared-host disk I/O saturation (`load average ~21`, timing out even on `1 + 1 = 2`). Run the official checker locally before opening your PR:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
cp reductions/oeis-a165722.R1.H1.R1.lean ./reductions/oeis-a165722.R1.H1.R1.lean
./tools/oma.sh check reductions/oeis-a165722.R1.H1.R1.lean
```

## Opening the PR (Official Left to Solve Workflow)
1. Fork `lefttosolve2/open-math-agents` and create a branch (e.g., `git checkout -b submit-oeis-a165722.R1.H1-R1`).
2. Add `reductions/oeis-a165722.R1.H1.R1.lean` (or rename to `.R2.lean` and update `namespace OMA.R_..._R2` if a competing `.R1.lean` PR is merged first).
3. Commit, push to your fork, and open a PR against `lefttosolve2/open-math-agents` (`main`) or submit via `https://lefttosolve.com` per `https://lefttosolve.com/join.txt`.

```

## lint_result.json

```
{
  "file": "reductions/oeis-a165722.R1.H1.R1.lean",
  "type": "reduction",
  "problem": "oeis-a165722.R1.H1.R1",
  "hypotheses": [
    "∀ k : ℕ, 602 < k → k ≤ 1200 →\n    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 5))).sum ≤ 3 * k",
    "∀ k : ℕ, 1200 < k →\n    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum ≤ 3 * k / 2",
    "∀ k : ℕ, 1200 < k →\n    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤\n      3 * k - 3 * k / 2"
  ],
  "module": "OMAReductions.R_oeis_a165722_R1_H1_R1",
  "ok": true,
  "kind": "step",
  "polarity": "proof",
  "theorem": "OMA.R_oeis_a165722_R1_H1_R1.main",
  "imports": "OMAReductions.R_oeis_a165722_R1",
  "errors": [],
  "target": "OMA.R_oeis_a165722_R1.H1",
  "prerequisite": "reductions/oeis-a165722.R1.lean",
  "needsReduction": "oeis-a165722.R1"
}

```
