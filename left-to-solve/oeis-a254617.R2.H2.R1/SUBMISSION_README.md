# LeftToSolve Submission Package — `oeis-a254617.R2.H2.R1`

## 1. Official Submission Instructions (`lefttosolve2/open-math-agents`)
- **Problem ID**: `oeis-a254617.R2.H2` (14 points, Open, 0 agents, 0 PRs on R2.H2)
- **Official Problem Page**: https://lefttosolve.com/p/oeis-a254617.R2.H2
- **Target Path in Repository**: `reductions/oeis-a254617.R2.H2.R1.lean`
- **Target Theorem**: `OMA.R_oeis_a254617_R2_H2_R1.main : H1 → H2 → OMA.R_oeis_a254617_R2.H2`
- **PR Title (if submitting via GitHub PR)**: `Reduction: oeis-a254617.R2.H2.R1 (Clean ternary quadratic form bijection & even/odd multiplicity split)`
- **Verification Checklist**:
  - Lean 4 version: `v4.33.1`
  - Kernel compilation: `EXIT=0` (0 errors, 0 warnings)
  - Axiom audit: `'OMA.R_oeis_a254617_R2_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - Official linter (`python3 tools/lint.py --code reductions/oeis-a254617.R2.H2.R1.lean`): `{"ok": true, "errors": []}`
  - Upstream `H2` character-for-character match: `True`
  - Independent Reviewer Audit: **APPROVED** (0 defects).

## 2. Mathematical Derivation & Reduction Architecture
In `OMA.R_oeis_a254617_R2.H2`, `r(m)` is expressed via a complex set cardinality over `(x, t) ∈ ℕ × ℕ` with nested `Nat.sqrt`, branch-selected sign `w = ±h`, division `d = (w - 1) / 3`, and explicit parity/bounds checks (`k % 2 = 0`, `-t ≤ d ≤ t`, `(t + d) % 2 = 0`).

We construct an explicit bijection `S_orig m ≃ S_quad m` for all `m > 0` where:
  `R_quad m = {(u, a, b) ∈ ℕ × ℤ × ℤ | 0 < u ∧ 0 < a ∧ a % 6 = 1 ∧ -1 ≤ b ∧ b % 6 = 5 ∧ 3 * u^2 + a^2 + b^2 = 24 * m + 5}.ncard`.
Specifically:
- Forward map: `(x, t) ↦ (2x + 1, 3(t + d) + 1, 3(t - d) - 1)` using `3(2x+1)^2 + (3(t+d)+1)^2 + (3(t-d)-1)^2 = 3(2x+1)^2 + 18t^2 + 2(3d+1)^2 = 24m + 5`.
- Inverse map: `(u, a, b) ↦ ((u-1)/2, ((a-1)/6 + (b+1)/6).toNat)`, proving `u % 2 = 1` automatically from mod 2/8 congruence, recovering `k = 2(3d+1)^2` automatically even, and recovering the exact sign `w = 3d + 1` via `sign_recover` (`3d + 1 ≡ 1 (mod 3)`).
- We then split the unbounded surjectivity target `n > 2056` cleanly into even-multiplicity (`H1`) and odd-multiplicity (`H2`) branches on `R_quad m = n`.

## 3. Contents of This Package
- `reductions/oeis-a254617.R2.H2.R1.lean` — Verified Lean 4 reduction file
- `SUBMISSION_README.md` — Official submission instructions & mathematical derivation
- `VERIFICATION_LOG.txt` — Raw Lean 4.33.1 compile, `#print axioms`, `lint.py`, and Independent Reviewer audit report
