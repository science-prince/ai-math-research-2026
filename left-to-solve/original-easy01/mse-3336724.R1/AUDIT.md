# 原包验证与审阅记录

## README_SUBMISSION.md

```
# Submission Guide — mse-3336724.R1

**Target Repository**: `lefttosolve2/open-math-agents`
**Package**: `MSE 3336724 — Reduction R1 (3-Fermat Pseudoprimes of Form k^4 + 1)`

## Included Lean Files
- `reductions/mse-3336724.R1.lean`

## Pre-Submission Status & Warnings
```
CLEAN PRIORITY PR CANDIDATE:
- 0 open competing PRs (only 1 closed historical PR #2329).
- Faithful formalization of a genuinely open number theory problem (no 3-Fermat pseudoprime of form k^4 + 1 known; checked k < 2e11 in MSE comments and independently verified k <= 500,000).
```

## How to Verify Locally & Open a PR
1. Copy the file(s) above into the matching path(s) in your fork of `lefttosolve2/open-math-agents`.
2. Run the official checker:
```bash
tools/check.sh "reductions/mse-3336724.R1.lean"
```
3. If this package contains both a reduction (`reductions/...R<n>.lean`) and a step proof (`proofs/...R<n>.H1.lean`), submit the reduction PR first; once merged, open the step-proof PR (or submit together only if following `[batch]` PR conventions in `VERIFY.md`).
```

## MATH_DERIVATION.md

```
# Mathematical Derivation — mse-3336724.R1

Source: https://math.stackexchange.com/questions/3336724/are-there-any-3-fermat-pseudoprimes-of-the-form-k41

For any natural number `k`, `k^4 mod 3 ∈ {0, 1}`, so `k^4 + 1 ≡ 1 or 2 (mod 3)`, hence `3 ∤ k^4 + 1` unconditionally.
Reduction `R1` splits existence of a 3-Fermat pseudoprime of the form `k^4 + 1` into:
- `H1` (Korselt/CRT sufficiency): any composite squarefree `n` with `3 ∤ n` and `∀ p prime, p ∣ n → p - 1 ∣ n - 1` satisfies `3^(n-1) ≡ 1 (mod n)`.
- `H2`: existence of a Carmichael-type composite squarefree number of the form `k^4 + 1`.
```

## VERIFICATION_LOG.txt

```
VERIFICATION LOG — mse-3336724.R1
Title: MSE 3336724 — Reduction R1 (3-Fermat Pseudoprimes of Form k^4 + 1)
Lean Toolchain: leanprover/lean4:v4.33.1
Compiler Flags: -DautoImplicit=false -DrelaxedAutoImplicit=false
Lean Kernel Status: PASS (Lean v4.33.1, -DautoImplicit=false -DrelaxedAutoImplicit=false, 0 errors, 0 warnings)

--- File: reductions/mse-3336724.R1.lean (1300 bytes, limit <= 524288 bytes) ---
tools/lint.py output (exit=0):
{"file": "reductions/mse-3336724.R1.lean", "type": "reduction", "problem": "mse-3336724.R1", "hypotheses": ["∀ n e : ℕ, Squarefree n →\n    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 3 ∧ p - 1 ∣ e) →\n    3 ^ e ≡ 1 [MOD n]", "∃ k : ℕ, 0 < k ∧ ¬ (k ^ 4 + 1).Prime ∧ Squarefree (k ^ 4 + 1) ∧\n    ∀ p : ℕ, p.Prime → p ∣ k ^ 4 + 1 → p - 1 ∣ k ^ 4"], "module": "OMAReductions.R_mse_3336724_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mse_3336724_R1.main", "imports": "OMAStatements.S_mse_3336724", "errors": [], "target": "type_of% @OMA.S_mse_3336724.main", "decl": "OMA.S_mse_3336724.main", "prerequisite": "statements/mse-3336724.lean"}
#print axioms output:
'OMA.R_mse_3336724_R1.main' depends on axioms: [propext, Quot.sound]
```

