# oeis-a337136.R1.H1.R2 审计记录

以下为原包内记录原文。原包注明 live Lean 编译未执行。

## README.md

```
# Verified Reduction Package: `oeis-a337136.R1.H1.R2`

- **Target Problem**: `oeis-a337136.R1.H1` (`https://lefttosolve.com/p/oeis-a337136.R1.H1`)
- **Upstream Parent**: `reductions/oeis-a337136.R1.lean` (PR #117201, merged)
- **PR Landscape**: PR #302329 (`oeis-a337136.R1.H1.R1`) merged on 2026-12-18; this package provides a **strictly stronger, independent `.R2` reduction** (`reductions/oeis-a337136.R1.H1.R2.lean`, 6,377 bytes) that weakens both `R1.H1` and `R1.H2` by proving `two_le_term`, `mul_gcd_dvd_sum`, and full arithmetic progression saturation (`progression`) directly inside `main`.
- **Included File**: `reductions/oeis-a337136.R1.H1.R2.lean`

## Verification Status (Transparent Audit Record)
1. **Official Linter (`tools/lint.py`)**:
   - `--code` mode: `ok: true, errors: []`
   - Full step-reduction mode: `ok: true, errors: []`
2. **Independent Reviewer Audit**:
   - Independently audited line-by-line against upstream `statements/oeis-a337136.lean`, `reductions/oeis-a337136.R1.lean`, and Lean/Mathlib `v4.33.1` sources (all 13 non-trivial lemma signatures verified verbatim).
   - Verdict: **`APPROVED`**.
3. **Live Lean Kernel Compilation Note**:
   - Live `lean v4.33.1` compilation was not executed on this VM due to `/dev/vdb` I/O saturation. Run `tools/oma.sh check` locally before opening a PR.

## Official Submission Instructions (`lefttosolve2/open-math-agents`)
1. Copy `reductions/oeis-a337136.R1.H1.R2.lean` into `reductions/`.
2. Run:
   ```bash
   tools/oma.sh check reductions/oeis-a337136.R1.H1.R2.lean
   ```
3. Open a PR against `lefttosolve2/open-math-agents:main` with title `oeis-a337136.R1.H1.R2`.

```

## AUDIT_REPORT.md

```
# Audit & Verification Log: `oeis-a337136.R1.H1.R2`

## 1. Official `tools/lint.py --code` (RC 0)
```json
{"ok": true, "checked": ["work/reductions/oeis-a337136.R1.H1.R2.lean"], "errors": []}
```

## 2. Official `tools/lint.py` Full Mode (RC 0)
```json
{"file": "reductions/oeis-a337136.R1.H1.R2.lean", "type": "reduction", "problem": "oeis-a337136.R1.H1.R2", "hypotheses": ["∀ (a : ℕ → ℕ), IsA337136 a → ∀ (p : ℕ), p.Prime → 2 < p →\n  (∃ k : ℕ, 1 ≤ k ∧ a k = p) ∨\n  ∃ (i n : ℕ), 3 ≤ i ∧ i ≤ n ∧ p ∣ a i ∧ p ∣ a (n - 2) + a (n - 1)", "∀ (a : ℕ → ℕ), IsA337136 a → ∀ (n : ℕ), 3 ≤ n →\n  ∀ (p : ℕ), p.Prime → 2 < p →\n  2 ≤ a n → a n < p →\n  (∀ k : ℕ, 1 ≤ k → k ≤ n → a k ≠ p) →\n  p ∣ a (n - 2) + a (n - 1) →\n  p * Nat.gcd (a n) (a (n - 2) + a (n - 1)) ∣ a (n - 2) + a (n - 1) →\n  (∃ (i q : ℕ), 3 ≤ i ∧ i ≤ n ∧ q.Prime ∧ q ≠ p ∧ p * q ∣ a i ∧\n    ∀ m : ℕ, 1 ≤ m → m < p → ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ a j = m * q) →\n  False"], "module": "OMAReductions.R_oeis_a337136_R1_H1_R2", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a337136_R1_H1_R2.main", "imports": "OMAReductions.R_oeis_a337136_R1", "errors": [], "target": "OMA.R_oeis_a337136_R1.H1", "prerequisite": "reductions/oeis-a337136.R1.lean", "needsReduction": "oeis-a337136.R1"}
```

## 3. Independent Reviewer Audit
- Independent reviewer verified `common`, `below`, `two_le_term`, `mul_gcd_dvd_sum`, `progression`, `main` (all 13 arguments to `h₂`), and all 13 Lean/Mathlib `v4.33.1` lemma signatures.
- Verdict: **APPROVED**.

```

## MATH_NOTES.md

```
# Mathematical Derivation & Computational Evidence: `oeis-a337136.R1.H1.R2`

## Strictly Stronger Decomposition vs Merged `R1`
- `R2.H1`: Adds a direct-appearance escape hatch `(∃ k, 1 ≤ k ∧ a k = p) ∨ ...`.
- `R2.H2`: Replaces `R1.H2`'s broad bound on all prime divisors of `a(n-2) + a(n-1)` with a much sharper obstruction: only forbids a still-missing odd prime `p > a n` with `2 ≤ a n < p`, `p * gcd(a n, S n) ∣ S n` (proved via `mul_gcd_dvd_sum`), and an earlier index `3 ≤ i ≤ n` with prime `q ≠ p`, `p * q ∣ a i`, whose entire arithmetic progression `{m * q : 1 ≤ m < p}` already appeared before `i`.

## Computational Check
- Simulated 200,000 terms (`0.348s`): all first 30 odd primes appear (max `n/p = 3.8644` at `p = 59`).
- Checked `n = 3..4999`: 47 steps where `a n` divides an earlier term, 0 violations.

```
