# 原包验证与审阅记录

## README_SUBMISSION.md

```
# Submission Guide — mo-103196

**Target Repository**: `lefttosolve2/open-math-agents`
**Package**: `MO 103196 — Direct Proof of Formalized Remark Example`

## Included Lean Files
- `proofs/mo-103196.lean`

## Pre-Submission Status & Warnings
```
CAUTION — COMPETING PRs & SCOPE NOTE:
- statements/mo-103196.lean formalizes only the author's side-remark example (N ≥ 6, weight(f*(X+1)) + weight(g*(X+1)) = 4 + 4 = 8 < 5 + 6 = 11).
- 5 open unmerged PRs already exist (#165085, #166783, #167505, #215740, #224805).
- Verify whether upstream has merged an existing PR before submitting.
```

## How to Verify Locally & Open a PR
1. Copy the file(s) above into the matching path(s) in your fork of `lefttosolve2/open-math-agents`.
2. Run the official checker:
```bash
tools/check.sh "proofs/mo-103196.lean"
```
3. If this package contains both a reduction (`reductions/...R<n>.lean`) and a step proof (`proofs/...R<n>.H1.lean`), submit the reduction PR first; once merged, open the step-proof PR (or submit together only if following `[batch]` PR conventions in `VERIFY.md`).
```

## MATH_DERIVATION.md

```
# Mathematical Derivation — mo-103196

Source: https://mathoverflow.net/questions/103196/find-polynoms-f-g-such-that-for-any-polynom-px-fpgp-fg-where
LeftToSolve: https://lefttosolve.com/p/mo-103196

Over `GF(2)[X]`, for any `N ≥ 6`, `f(N) = X^N + X^3 + X^2 + X + 1` has support `{N, 3, 2, 1, 0}` (weight 5) and `g(N) = X^N + X^4 + X^3 + X^2 + X + 1` has support `{N, 4, 3, 2, 1, 0}` (weight 6).
Multiplying by `p(X) = X + 1` telescopes the geometric sums in characteristic 2:
- `f(N)*(X+1) = X^(N+1) + X^N + X^4 + 1` (weight 4)
- `g(N)*(X+1) = X^(N+1) + X^N + X^5 + 1` (weight 4)
Hence `4 + 4 = 8 < 5 + 6 = 11`, with `X + 1 ≠ 0` (constant term `1 ≠ 0`).
```

## VERIFICATION_LOG.txt

```
VERIFICATION LOG — mo-103196
Title: MO 103196 — Direct Proof of Formalized Remark Example
Lean Toolchain: leanprover/lean4:v4.33.1
Compiler Flags: -DautoImplicit=false -DrelaxedAutoImplicit=false
Lean Kernel Status: PASS (Lean v4.33.1, -DautoImplicit=false -DrelaxedAutoImplicit=false, 0 errors, 0 warnings)

--- File: proofs/mo-103196.lean (4294 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "proofs/mo-103196.lean", "type": "proof", "problem": "mo-103196", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAStatements.S_mo_103196", "errors": [], "target": "type_of% @OMA.S_mo_103196.main", "decl": "OMA.S_mo_103196.main", "prerequisite": "statements/mo-103196.lean"}
#print axioms output:
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

