# 原包验证与审阅记录

## README_SUBMISSION.md

```
# Submission Guide — oeis-a108068.R1.H2.R2.H2.R2

**Target Repository**: `lefttosolve2/open-math-agents`
**Package**: `OEIS A108068.R1.H2.R2.H2 — Uncontested Reduction R2 + Verified Step R2.H1`

## Included Lean Files
- `reductions/oeis-a108068.R1.H2.R2.H2.R2.lean`
- `proofs/oeis-a108068.R1.H2.R2.H2.R2.H1.lean`

## Pre-Submission Status & Warnings
```
CLEAN UNCONTESTED R2 SLOT:
- Open batch PR #276975 mentions R1 for this step, so we intentionally use uncontested slot R2.
- Submit R2 first, then R2.H1 once R2 is merged.
```

## How to Verify Locally & Open a PR
1. Copy the file(s) above into the matching path(s) in your fork of `lefttosolve2/open-math-agents`.
2. Run the official checker:
```bash
tools/check.sh "reductions/oeis-a108068.R1.H2.R2.H2.R2.lean"
tools/check.sh "proofs/oeis-a108068.R1.H2.R2.H2.R2.H1.lean"
```
3. If this package contains both a reduction (`reductions/...R<n>.lean`) and a step proof (`proofs/...R<n>.H1.lean`), submit the reduction PR first; once merged, open the step-proof PR (or submit together only if following `[batch]` PR conventions in `VERIFY.md`).
```

## MATH_DERIVATION.md

```
# Mathematical Derivation — oeis-a108068.R1.H2.R2.H2 (R2 + R2.H1)

Source: https://oeis.org/A108068, Kane (2005) (verified `2 ≤ i ≤ j ≤ 800` with 0 4-way interior collisions).

- `R2` reverses the binomial sieve on interior quadruples (`A, B : Fin 4 → ℕ`, `2 ≤ A 0`): if all three adjacent binomial tests pass, chaining `H1` by `Fin.induction` reconstructs `A_i! B_i! = A_j! B_j!` for all `i, j : Fin 4`.
  - `H1`: exact converse of `OMA.R_oeis_a108068_R1_H2_R2.binomial_step` (completely proved in `R2.H1`).
  - `H2`: pure Diophantine core — no 4-way strictly nested interior factorial-product collision.
```

## VERIFICATION_LOG.txt

```
VERIFICATION LOG — oeis-a108068.R1.H2.R2.H2.R2
Title: OEIS A108068.R1.H2.R2.H2 — Uncontested Reduction R2 + Verified Step R2.H1
Lean Toolchain: leanprover/lean4:v4.33.1
Compiler Flags: -DautoImplicit=false -DrelaxedAutoImplicit=false
Lean Kernel Status: PASS (Lean v4.33.1, -DautoImplicit=false -DrelaxedAutoImplicit=false, 0 errors, 0 warnings)

--- File: reductions/oeis-a108068.R1.H2.R2.H2.R2.lean (1916 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "reductions/oeis-a108068.R1.H2.R2.H2.R2.lean", "type": "reduction", "problem": "oeis-a108068.R1.H2.R2.H2.R2", "hypotheses": ["∀ a b c d : ℕ, 0 < a → a < c → c ≤ d → d < b → b - d < c - a →\n    b.choose (b - d) = (b - d + 1).ascFactorial (c - a - (b - d)) * c.choose (c - a) →\n    a.factorial * b.factorial = c.factorial * d.factorial", "∀ A B : Fin 4 → ℕ, StrictMono A → StrictAnti B → 2 ≤ A 0 →\n    (∀ i, A i ≤ B i) →\n    (∀ i j, (A i).factorial * (B i).factorial = (A j).factorial * (B j).factorial) →\n    False"], "module": "OMAReductions.R_oeis_a108068_R1_H2_R2_H2_R2", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a108068_R1_H2_R2_H2_R2.main", "imports": "OMAReductions.R_oeis_a108068_R1_H2_R2", "errors": [], "target": "OMA.R_oeis_a108068_R1_H2_R2.H2", "prerequisite": "reductions/oeis-a108068.R1.H2.R2.lean", "needsReduction": "oeis-a108068.R1.H2.R2"}
#print axioms output:
'OMA.R_oeis_a108068_R1_H2_R2_H2_R2.main' depends on axioms: [propext, Classical.choice, Quot.sound]

--- File: proofs/oeis-a108068.R1.H2.R2.H2.R2.H1.lean (1807 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "proofs/oeis-a108068.R1.H2.R2.H2.R2.H1.lean", "type": "step", "problem": "oeis-a108068.R1.H2.R2.H2.R2.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a108068_R1_H2_R2_H2_R2", "errors": [], "target": "OMA.R_oeis_a108068_R1_H2_R2_H2_R2.H1", "prerequisite": "reductions/oeis-a108068.R1.H2.R2.H2.R2.lean", "needsReduction": "oeis-a108068.R1.H2.R2.H2.R2"}
#print axioms output:
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

