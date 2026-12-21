# 原包验证与审阅记录

## README_SUBMISSION.md

```
# Submission Guide — oeis-a108069.R3.H1.R2

**Target Repository**: `lefttosolve2/open-math-agents`
**Package**: `OEIS A108069.R3.H1 — Uncontested Reduction R2 + Verified Step R2.H1`

## Included Lean Files
- `reductions/oeis-a108069.R3.H1.R2.lean`
- `proofs/oeis-a108069.R3.H1.R2.H1.lean`

## Pre-Submission Status & Warnings
```
CLEAN UNCONTESTED R2 SLOT:
- Open PR #282110 (@thread3d) occupies R1 with a trivial n = 21! split.
- Our R2 cleanly isolates the pure Diophantine 3-nested-pair exclusion (`H2`) and proves the symmetry + strict-ordering reduction (`H1`).
```

## How to Verify Locally & Open a PR
1. Copy the file(s) above into the matching path(s) in your fork of `lefttosolve2/open-math-agents`.
2. Run the official checker:
```bash
tools/check.sh "reductions/oeis-a108069.R3.H1.R2.lean"
tools/check.sh "proofs/oeis-a108069.R3.H1.R2.H1.lean"
```
3. If this package contains both a reduction (`reductions/...R<n>.lean`) and a step proof (`proofs/...R<n>.H1.lean`), submit the reduction PR first; once merged, open the step-proof PR (or submit together only if following `[batch]` PR conventions in `VERIFY.md`).
```

## MATH_DERIVATION.md

```
# Mathematical Derivation — oeis-a108069.R3.H1 (R2 + R2.H1)

Source: https://oeis.org/A108069, Kane (2005) http://cseweb.ucsd.edu/~dakane/Factorials.pdf

Open Conjecture 3 of Kane (2005): `∀ n ≥ 21!, a(n) ≤ 4` (verified `1 ≤ i ≤ j ≤ 500` gives 31 collisions, max `a(n) = 4`).
- `R2` splits the cardinality bound into:
  - `H1`: symmetry and strict-ordering reduction showing that `a(n) > 4` implies 3 strictly nested ordered pairs `(a_0, b_0), (a_1, b_1), (a_2, b_2)` with `a_0 < a_1 < a_2 ≤ b_2 < b_1 < b_0` and `a_k! b_k! = n` (fully proved in `R2.H1`).
  - `H2`: pure Diophantine exclusion of 3 strictly nested positive factorial-product pairs for `n ≥ 21!`.
```

## VERIFICATION_LOG.txt

```
VERIFICATION LOG — oeis-a108069.R3.H1.R2
Title: OEIS A108069.R3.H1 — Uncontested Reduction R2 + Verified Step R2.H1
Lean Toolchain: leanprover/lean4:v4.33.1
Compiler Flags: -DautoImplicit=false -DrelaxedAutoImplicit=false
Lean Kernel Status: PASS (Lean v4.33.1, -DautoImplicit=false -DrelaxedAutoImplicit=false, 0 errors, 0 warnings)

--- File: reductions/oeis-a108069.R3.H1.R2.lean (1658 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "reductions/oeis-a108069.R3.H1.R2.lean", "type": "reduction", "problem": "oeis-a108069.R3.H1.R2", "hypotheses": ["∀ n : ℕ, Nat.factorial 21 ≤ n → 5 ≤ OMA.S_oeis_a108069.a n →\n    ∃ i₁ j₁ i₂ j₂ i₃ j₃ : ℕ,\n      1 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ j₃ ∧ j₃ < j₂ ∧ j₂ < j₁ ∧\n      Nat.factorial i₁ * Nat.factorial j₁ = n ∧\n      Nat.factorial i₂ * Nat.factorial j₂ = n ∧\n      Nat.factorial i₃ * Nat.factorial j₃ = n", "∀ n i₁ j₁ i₂ j₂ i₃ j₃ : ℕ,\n    Nat.factorial 21 ≤ n →\n    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →\n    Nat.factorial i₁ * Nat.factorial j₁ = n →\n    Nat.factorial i₂ * Nat.factorial j₂ = n →\n    Nat.factorial i₃ * Nat.factorial j₃ = n →\n    False"], "module": "OMAReductions.R_oeis_a108069_R3_H1_R2", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a108069_R3_H1_R2.main", "imports": "OMAReductions.R_oeis_a108069_R3", "errors": [], "target": "OMA.R_oeis_a108069_R3.H1", "prerequisite": "reductions/oeis-a108069.R3.lean", "needsReduction": "oeis-a108069.R3"}
#print axioms output:
'OMA.R_oeis_a108069_R3_H1_R2.main' depends on axioms: [propext, Classical.choice, Quot.sound]

--- File: proofs/oeis-a108069.R3.H1.R2.H1.lean (6196 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "proofs/oeis-a108069.R3.H1.R2.H1.lean", "type": "step", "problem": "oeis-a108069.R3.H1.R2.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a108069_R3_H1_R2", "errors": [], "target": "OMA.R_oeis_a108069_R3_H1_R2.H1", "prerequisite": "reductions/oeis-a108069.R3.H1.R2.lean", "needsReduction": "oeis-a108069.R3.H1.R2"}
#print axioms output:
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

