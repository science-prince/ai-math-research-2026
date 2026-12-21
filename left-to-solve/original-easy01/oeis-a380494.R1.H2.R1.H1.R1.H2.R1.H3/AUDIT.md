# 原包验证与审阅记录

## README_SUBMISSION.md

```
# Submission Guide — oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3

**Target Repository**: `lefttosolve2/open-math-agents`
**Package**: `OEIS A380494 Step H3 — Direct Proof (First Trigger i ≥ 66 and a(i+2) = p)`

## Included Lean Files
- `proofs/oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3.lean`

## Pre-Submission Status & Warnings
```
CAUTION — COMPETING OPEN PR:
- Open PR #311088 (@vavo) targets this exact step (currently unmerged).
- Check whether #311088 is merged or rejected before submitting.
```

## How to Verify Locally & Open a PR
1. Copy the file(s) above into the matching path(s) in your fork of `lefttosolve2/open-math-agents`.
2. Run the official checker:
```bash
tools/check.sh "proofs/oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3.lean"
```
3. If this package contains both a reduction (`reductions/...R<n>.lean`) and a step proof (`proofs/...R<n>.H1.lean`), submit the reduction PR first; once merged, open the step-proof PR (or submit together only if following `[batch]` PR conventions in `VERIFY.md`).
```

## MATH_DERIVATION.md

```
# Mathematical Derivation — oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3

Source: https://oeis.org/A380494 (parent PR #298821 merged)

1. **Index lower bound (`66 ≤ i`)**: Computing the first 66 terms `a(1), ..., a(66)` explicitly via a kernel-checked table (`checkTableAux [1] prefix66.tail = true := rfl`) shows every term is `< 1000` and satisfies `digsum(a(k)) + 1 ≤ 19` (maximum 19 attained at `a(66) = 99`). Hence any first trigger for a prime `p > 19` must have `i ≥ 66`.
2. **Value at next step (`a(i + 2) = p`)**: If `p` had already appeared among `a(1), ..., a(i+1)`, then for some `j < i` we would have `(digsum(a(j+1)) + 1) ∣ p`. Since `a(j+1) > 0`, `digsum(a(j+1)) ≥ 1`, so `digsum(a(j+1)) + 1 ≥ 2`; by primality of `p`, it must equal `p`, contradicting minimality of `i`. Therefore `p` is the least unused positive multiple of `p`, giving `a(i + 2) = p`.
```

## VERIFICATION_LOG.txt

```
VERIFICATION LOG — oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3
Title: OEIS A380494 Step H3 — Direct Proof (First Trigger i ≥ 66 and a(i+2) = p)
Lean Toolchain: leanprover/lean4:v4.33.1
Compiler Flags: -DautoImplicit=false -DrelaxedAutoImplicit=false
Lean Kernel Status: PASS (Lean v4.33.1, -DautoImplicit=false -DrelaxedAutoImplicit=false, 0 errors, 0 warnings)

--- File: proofs/oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3.lean (11984 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "proofs/oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3.lean", "type": "step", "problem": "oeis-a380494.R1.H2.R1.H1.R1.H2.R1.H3", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1.H3", "prerequisite": "reductions/oeis-a380494.R1.H2.R1.H1.R1.H2.R1.lean", "needsReduction": "oeis-a380494.R1.H2.R1.H1.R1.H2.R1"}
#print axioms output:
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

