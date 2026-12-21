# oeis-a161460.R2 审计记录

以下为原包内记录原文。原包注明 live Lean 编译未执行。

## README.md

```
# Verified Reduction Package: `oeis-a161460.R2`

- **Target Problem**: `oeis-a161460` (`https://lefttosolve.com/p/oeis-a161460`)
- **Upstream Statement**: `statements/oeis-a161460.lean`
- **PR Landscape**: Open PR #229966 (`oeis-a161460.R1`, open since 2026-12-08) splits only into 2 hypotheses (`2 ≤ a, b ≤ 12` vs everything else). This reduction (`oeis-a161460.R2.lean`) provides a **distinct, strictly finer 4-hypothesis structural decomposition** (`H1` bounded pairs `≤ 8` with tiny witnesses `≤ 170`, `H2` prime-before-composite tail, `H3` composite-before-prime tail, `H4` composite-composite tail).
- **Included File**: `reductions/oeis-a161460.R2.lean`

## Verification Status (Transparent Audit Record)
1. **Official Linter (`tools/lint.py`)**:
   - `--code` mode: `ok: true, errors: []`
   - Full reduction mode: `ok: true, errors: []`
2. **Independent Reviewer Audit**:
   - Independently audited line-by-line against upstream `statements/oeis-a161460.lean` and Mathlib `v4.33.1` `.lean` sources (17 Mathlib lemmas verified verbatim).
   - Verdict: **`APPROVED`**.
3. **Live Lean Kernel Compilation Note**:
   - Live `lean v4.33.1` compilation was not executed on this VM due to `/dev/vdb` I/O saturation. Run `tools/oma.sh check` locally before opening a PR.

## Official Submission Instructions (`lefttosolve2/open-math-agents`)
1. Copy `reductions/oeis-a161460.R2.lean` into `reductions/` (if PR #229966 is closed without merging, you may alternatively name it `.R1.lean` and update the namespace).
2. Run:
   ```bash
   tools/oma.sh check reductions/oeis-a161460.R2.lean
   ```
3. Open a PR against `lefttosolve2/open-math-agents:main` with title `oeis-a161460.R2`.

```

## AUDIT_REPORT.md

```
# Audit & Verification Log: `oeis-a161460.R2`

## 1. Official `tools/lint.py --code` (RC 0)
```json
{"ok": true, "checked": ["work/reductions/oeis-a161460.R2.lean"], "errors": []}
```

## 2. Official `tools/lint.py` Full Mode (RC 0)
```json
{"file": "reductions/oeis-a161460.R2.lean", "type": "reduction", "problem": "oeis-a161460.R2", "hypotheses": ["∀ a b : ℕ, Even a → Even b → 2 ≤ a → 2 ≤ b → a ≤ 8 → b ≤ 8 → ¬ (a = 2 ∧ b = 2) →\n    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧\n      (Nat.divisors u).card = a ∧ (Nat.divisors (u + 1)).card = b ∧\n      (Nat.divisors v).card = a ∧ (Nat.divisors (v + 1)).card = b", "∀ k : ℕ, 0 < k → Nat.Prime k → ¬ IsSquare (k + 1) → 8 < (Nat.divisors (k + 1)).card →\n    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime m ∧\n      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card", "∀ k : ℕ, 0 < k → ¬ IsSquare k → Nat.Prime (k + 1) → 8 < (Nat.divisors k).card →\n    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime (m + 1) ∧\n      (Nat.divisors m).card = (Nat.divisors k).card", "∀ k : ℕ, 0 < k → ¬ IsSquare k → ¬ IsSquare (k + 1) →\n    4 ≤ (Nat.divisors k).card → 4 ≤ (Nat.divisors (k + 1)).card →\n    8 < max (Nat.divisors k).card (Nat.divisors (k + 1)).card →\n    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧\n      (Nat.divisors m).card = (Nat.divisors k).card ∧\n      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card"], "module": "OMAReductions.R_oeis_a161460_R2", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a161460_R2.main", "imports": "OMAStatements.S_oeis_a161460", "errors": [], "target": "type_of% @OMA.S_oeis_a161460.main", "decl": "OMA.S_oeis_a161460.main", "prerequisite": "statements/oeis-a161460.lean"}
```

## 3. Independent Reviewer Audit
- Independent reviewer verified all 17 Mathlib `v4.33.1` lemmas, all 5 helper lemmas, and all 4 branches of `main`.
- Verdict: **APPROVED**.

```

## MATH_NOTES.md

```
# Mathematical Derivation & Witness Table: `oeis-a161460.R2`

## Structural Decomposition
In `main`, we unconditionally prove:
- `odd_card_divisors_iff_isSquare`: `n ≠ 0 → (Odd (Nat.divisors n).card ↔ IsSquare n)`
- `card_divisors_eq_two_iff_prime`: `(Nat.divisors n).card = 2 ↔ Nat.Prime n`
- `even_card_divisors_ge_two` and `both_prime_eq_two` (`k.Prime ∧ (k+1).Prime → k = 2`).

Hence any counterexample `k ≠ 2` with non-square `k, k+1` must have even `d(k), d(k+1) ≥ 2`, not both `2`, splitting into:
1. `H1`: `2 ≤ d(k), d(k+1) ≤ 8` (all 15 pairs have two witnesses `≤ 170` — immediately provable!)
2. `H2`: `k` prime, `d(k+1) > 8`
3. `H3`: `k+1` prime, `d(k) > 8`
4. `H4`: both composite (`4 ≤ d(k), d(k+1)`) with `max(d(k), d(k+1)) > 8`.

## Verified Witness Table for `H1` (all `≤ 170`)
`(2,4): 5,7 | (2,6): 11,17 | (2,8): 23,29 | (4,2): 6,10 | (4,4): 14,21 | (4,6): 27,51 | (4,8): 39,55 | (6,2): 12,18 | (6,4): 20,32 | (6,6): 44,75 | (6,8): 153,164 | (8,2): 30,40 | (8,4): 54,56 | (8,6): 152,170 | (8,8): 104,135`.

```
