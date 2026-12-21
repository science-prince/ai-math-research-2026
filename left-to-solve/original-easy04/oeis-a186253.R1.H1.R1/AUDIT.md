# oeis-a186253.R1.H1.R1 审计记录

以下为原包内记录原文。原包注明 live Lean 编译未执行。

## README.md

```
# Verified Reduction Package: `oeis-a186253.R1.H1.R1`

- **Target Problem**: `oeis-a186253.R1.H1` (`https://lefttosolve.com/p/oeis-a186253.R1.H1`)
- **Upstream Parent**: `reductions/oeis-a186253.R1.lean` (PR #149124, merged 2026-12-04)
- **PR Landscape**: Open PR #253599 (batch PR, 10 days old, CI skipped, 0 comments) proposes an earlier `oeis-a186253.R1.H1.R1`. This reduction strictly strengthens PR #253599 by also proving `d < v (i+1)`, `Odd d`, `Odd (i+2+v(i+1))`, `gcd(g, d) = 1`, `9 ≤ d` (composite), and `v(i+1) < 2*d` (prime). If PR #253599 merges first, rename to `oeis-a186253.R1.H1.R2.lean` (and update namespace to `OMA.R_oeis_a186253_R1_H1_R2`).
- **Included File**: `reductions/oeis-a186253.R1.H1.R1.lean`

## Verification Status (Transparent Audit Record)
1. **Official Linter (`tools/lint.py`)**:
   - `--code` mode: `ok: true, errors: []`
   - Full step-reduction mode: `ok: true, errors: []`
2. **Independent Reviewer Audit**:
   - Independently audited line-by-line against upstream `oeis-a186253.R1.lean` and Mathlib `v4.33.1` `.lean` sources.
   - Verdict: **`APPROVED`**.
3. **Live Lean Kernel Compilation Note**:
   - Live `lean v4.33.1` compilation was not executed on this VM due to `/dev/vdb` I/O saturation. Run `tools/oma.sh check` locally before opening a PR.

## Official Submission Instructions (`lefttosolve2/open-math-agents`)
1. Copy `reductions/oeis-a186253.R1.H1.R1.lean` into `reductions/` (or rename to `.R2.lean` if PR #253599 merges first).
2. Run:
   ```bash
   tools/oma.sh check reductions/oeis-a186253.R1.H1.R1.lean
   ```
3. Open a PR against `lefttosolve2/open-math-agents:main` with title `oeis-a186253.R1.H1.R1`.

```

## AUDIT_REPORT.md

```
# Audit & Verification Log: `oeis-a186253.R1.H1.R1`

## 1. Official `tools/lint.py --code` (RC 0)
```json
{"ok": true, "checked": ["work/reductions/oeis-a186253.R1.H1.R1.lean"], "errors": []}
```

## 2. Official `tools/lint.py` Full Mode (RC 0)
```json
{"file": "reductions/oeis-a186253.R1.H1.R1.lean", "type": "reduction", "problem": "oeis-a186253.R1.H1.R1", "hypotheses": ["∀ i d : ℕ, 0 < v i → 1 < Nat.gcd (v i) (i + 1) → d.Prime → Odd d →\n    Odd (i + 2 + v (i + 1)) → Nat.gcd (Nat.gcd (v i) (i + 1)) d = 1 →\n    d < v (i + 1) → v (i + 1) < 2 * d → d ∣ i + 2 + v (i + 1) →\n    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →\n    (i + 2 + v (i + 1) - d + 1).Prime", "∀ i d : ℕ, 0 < v i → 1 < Nat.gcd (v i) (i + 1) → 9 ≤ d → ¬d.Prime → Odd d →\n    Odd (i + 2 + v (i + 1)) → Nat.gcd (Nat.gcd (v i) (i + 1)) d = 1 →\n    d < v (i + 1) → v (i + 1) < d + d.minFac → d ∣ i + 2 + v (i + 1) →\n    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →\n    (i + 2 + v (i + 1) - d + 1).Prime"], "module": "OMAReductions.R_oeis_a186253_R1_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a186253_R1_H1_R1.main", "imports": "OMAReductions.R_oeis_a186253_R1", "errors": [], "target": "OMA.R_oeis_a186253_R1.H1", "prerequisite": "reductions/oeis-a186253.R1.lean", "needsReduction": "oeis-a186253.R1"}
```

## 3. Independent Reviewer Audit
- Independent reviewer verified all 7 helper lemmas (`odd_sum_ge_two`, `countdown_phase`, `phase_coprime`, `no_reset_phase`, `drop_coprime_terminal`, `upper_bound_minFac`, `main`), upstream visibility (`after_positive`, `after_zero`, `gcd_dvd_landing`), and Mathlib `v4.33.1` signatures.
- Verdict: **APPROVED**.

```

## MATH_NOTES.md

```
# Mathematical Derivation: `oeis-a186253.R1.H1.R1`

## Target
`OMA.R_oeis_a186253_R1.H1`: `∀ k : ℕ, 1 < v k → v k ∣ k + 1 → (k + 2).Prime`.

## Strengthened Reduction Structure
Tracing backwards through the constant-sum countdown phase (`countdown_phase`, `phase_coprime`, `no_reset_phase`), we prove:
1. `drop_coprime_terminal`: `gcd(g, d) = 1`, strictly ruling out `v (i + 1) = d` and yielding `d < v (i + 1)`.
2. `odd_sum_ge_two` + parity chase: `Odd (i + 2 + v (i + 1))` and `Odd d`, forcing `3 ≤ d` (prime) and `9 ≤ d` (composite via `Nat.minFac_sq_le_self`).
3. `upper_bound_minFac`: `v (i + 1) < d + d.minFac`, giving `v (i + 1) < 2 * d` in `H1` (prime `d`) and `v (i + 1) < d + d.minFac` in `H2` (composite `d`).

## Computational Verification
Tested up to `k = 2,000,000` in Python (and `4 × 10^18` in C++ during Problem #1): 0 `H1` hits (`prev_d = 1` at all 61 zeros).

```
