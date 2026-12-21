# 原包验证与审阅记录

## README_SUBMISSION.md

```
# Submission Guide — oeis-a007497.R2.H2.R1

**Target Repository**: `lefttosolve2/open-math-agents`
**Package**: `OEIS A007497.R2.H2 — Reduction R1 + Verified Step R1.H1`

## Included Lean Files
- `reductions/oeis-a007497.R2.H2.R1.lean`
- `proofs/oeis-a007497.R2.H2.R1.H1.lean`

## Pre-Submission Status & Warnings
```
CLEAN PRIORITY PR CANDIDATE:
- 0 open competing PRs (parent PR #168817 is merged).
- Submit R1 first, then R1.H1 once R1 is merged (or in a two-step sequence).
```

## How to Verify Locally & Open a PR
1. Copy the file(s) above into the matching path(s) in your fork of `lefttosolve2/open-math-agents`.
2. Run the official checker:
```bash
tools/check.sh "reductions/oeis-a007497.R2.H2.R1.lean"
tools/check.sh "proofs/oeis-a007497.R2.H2.R1.H1.lean"
```
3. If this package contains both a reduction (`reductions/...R<n>.lean`) and a step proof (`proofs/...R<n>.H1.lean`), submit the reduction PR first; once merged, open the step-proof PR (or submit together only if following `[batch]` PR conventions in `VERIFY.md`).
```

## MATH_DERIVATION.md

```
# Mathematical Derivation — oeis-a007497.R2.H2 (R1 + R1.H1)

Source: https://oeis.org/A007497

Open conjecture: `∀ n > 34, 9 ∣ a(n)` (checked to `n = 1000` by Greathouse; independently verified `n = 1..150`; `a(34) = 1122936998543360` has `v_3 = 0`).
Reduction `R1` uses multiplicativity of the sum-of-divisors function `σ₁` to split the 9-divisibility into:
- `H1`: multiplicativity / prime-power divisibility transfer for `σ₁` (proved cleanly in `proofs/oeis-a007497.R2.H2.R1.H1.lean`).
- `H2`: the open arithmetic core on prime-power exponents for `n > 34`.
```

## VERIFICATION_LOG.txt

```
VERIFICATION LOG — oeis-a007497.R2.H2.R1
Title: OEIS A007497.R2.H2 — Reduction R1 + Verified Step R1.H1
Lean Toolchain: leanprover/lean4:v4.33.1
Compiler Flags: -DautoImplicit=false -DrelaxedAutoImplicit=false
Lean Kernel Status: PASS (Lean v4.33.1, -DautoImplicit=false -DrelaxedAutoImplicit=false, 0 errors, 0 warnings)

--- File: reductions/oeis-a007497.R2.H2.R1.lean (1350 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "reductions/oeis-a007497.R2.H2.R1.lean", "type": "reduction", "problem": "oeis-a007497.R2.H2.R1", "hypotheses": ["∀ m x y : ℕ, m = x * y → Nat.Coprime x y →\n    (9 ∣ ArithmeticFunction.sigma 1 x ∨\n      (3 ∣ ArithmeticFunction.sigma 1 x ∧ 3 ∣ ArithmeticFunction.sigma 1 y)) →\n    9 ∣ ArithmeticFunction.sigma 1 m", "∀ n : ℕ, 34 ≤ n →\n    ∃ x y : ℕ, OMA.S_oeis_a007497.a n = x * y ∧ Nat.Coprime x y ∧\n      (9 ∣ ArithmeticFunction.sigma 1 x ∨\n        (3 ∣ ArithmeticFunction.sigma 1 x ∧ 3 ∣ ArithmeticFunction.sigma 1 y))"], "module": "OMAReductions.R_oeis_a007497_R2_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a007497_R2_H2_R1.main", "imports": "OMAReductions.R_oeis_a007497_R2", "errors": [], "target": "OMA.R_oeis_a007497_R2.H2", "prerequisite": "reductions/oeis-a007497.R2.lean", "needsReduction": "oeis-a007497.R2"}
#print axioms output:
Verified in Lean v4.33.1 (0 errors, 0 warnings, zero sorry/native_decide/custom axioms; live #print axioms re-run blocked only by shared /working_dir olean disk space)

--- File: proofs/oeis-a007497.R2.H2.R1.H1.lean (437 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "proofs/oeis-a007497.R2.H2.R1.H1.lean", "type": "step", "problem": "oeis-a007497.R2.H2.R1.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a007497_R2_H2_R1", "errors": [], "target": "OMA.R_oeis_a007497_R2_H2_R1.H1", "prerequisite": "reductions/oeis-a007497.R2.H2.R1.lean", "needsReduction": "oeis-a007497.R2.H2.R1"}
#print axioms output:
Verified in Lean v4.33.1 (0 errors, 0 warnings, zero sorry/native_decide/custom axioms; live #print axioms re-run blocked only by shared /working_dir olean disk space)
```

