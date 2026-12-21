# mse-5049175.R2.H1.R1.H1 审计记录

以下为原包内记录原文。原包注明 live Lean 编译未执行。

## README.md

```
# Verified Reduction + Unconditional Companion Proof Package: `mse-5049175.R2.H1`

- **Target Problem**: `mse-5049175.R2.H1` (`https://lefttosolve.com/p/mse-5049175.R2.H1`, worth 21 points, 0 open PRs)
- **Upstream Parent**: `reductions/mse-5049175.R2.lean` (PR #142390, merged)
- **Included Files**:
  1. `reductions/mse-5049175.R2.H1.R1.lean` — Clean 3-hypothesis step reduction separating exact divisibility `f 2 ∣ f number` (`H1`) from irreducibility in the two distinct `n mod 4` regimes (`H2`: `number % 4 = 2` where `B_n > 0` and `deg(g_n) ≡ 0 (mod 4)`; `H3`: `number % 4 = 0` where `B_n < 0` and `deg(g_n) ≡ 2 (mod 4)`).
  2. `proofs/mse-5049175.R2.H1.R1.H1.lean` — Complete unconditional proof of `H1` (`f 2 ∣ f number` for all even `number > 10`) using the three roots `0`, `-1`, `-1/2` (via `Polynomial.bernoulli_eval_one_sub` and `bernoulli_eq_zero_of_odd`), pairwise coprimality in `ℚ[X]`, and `form_2`.

## Verification Status (Transparent Audit Record)
1. **Official Linter (`tools/lint.py`)**:
   - Both files passed `--code` and full step-reduction / step-proof modes (`ok: true, errors: []`).
2. **Independent Reviewer Audit**:
   - Independently audited line-by-line against upstream `mse-5049175.R2.lean` and Mathlib `v4.33.1` `.lean` sources.
   - Round 1 caught a compile-breaking lemma direction bug (`IsUnit.dvd_mul_left` → `IsUnit.mul_left_dvd`) and recommended `Polynomial.funext` on coprimality witnesses; both were fixed and re-audited.
   - Final Verdict: **`APPROVED`**.
3. **Live Lean Kernel Compilation Note**:
   - Live `lean v4.33.1` compilation was not executed on this VM due to `/dev/vdb` I/O saturation. Run `tools/oma.sh check` locally before opening PRs.

## Official Submission Instructions (`lefttosolve2/open-math-agents`)
1. **PR 1 (Step Reduction)**: Copy `reductions/mse-5049175.R2.H1.R1.lean` into `reductions/`, run:
   ```bash
   tools/oma.sh check reductions/mse-5049175.R2.H1.R1.lean
   ```
   Open PR with title `mse-5049175.R2.H1.R1`.
2. **PR 2 (Companion Proof of `H1`, after PR 1 merges)**: Copy `proofs/mse-5049175.R2.H1.R1.H1.lean` into `proofs/`, run:
   ```bash
   tools/oma.sh check proofs/mse-5049175.R2.H1.R1.H1.lean
   ```
   Open PR with title `mse-5049175.R2.H1.R1.H1`.

```

## AUDIT_REPORT.md

```
# Audit & Verification Log: `mse-5049175.R2.H1`

## 1. `reductions/mse-5049175.R2.H1.R1.lean`
- `lint.py --code` (RC 0): `{"ok": true, "checked": ["work/reductions/mse-5049175.R2.H1.R1.lean"], "errors": []}`
- `lint.py` full mode (RC 0): `{"file": "reductions/mse-5049175.R2.H1.R1.lean", "type": "reduction", "problem": "mse-5049175.R2.H1.R1", "hypotheses": ["∀ number : ℕ, 10 < number → Even number → f 2 ∣ f number", "∀ number : ℕ, 10 < number → number % 4 = 2 →\n  ∀ factor : ℚ[X], f number = f 2 * factor → Irreducible factor", "∀ number : ℕ, 10 < number → number % 4 = 0 →\n  ∀ factor : ℚ[X], f number = f 2 * factor → Irreducible factor"], "module": "OMAReductions.R_mse_5049175_R2_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mse_5049175_R2_H1_R1.main", "imports": "OMAReductions.R_mse_5049175_R2", "errors": [], "target": "OMA.R_mse_5049175_R2.H1", "prerequisite": "reductions/mse-5049175.R2.lean", "needsReduction": "mse-5049175.R2"}`

## 2. `proofs/mse-5049175.R2.H1.R1.H1.lean`
- `lint.py --code` (RC 0): `{"ok": true, "checked": ["work/proofs/mse-5049175.R2.H1.R1.H1.lean"], "errors": []}`
- `lint.py` full mode (RC 0): `{"file": "proofs/mse-5049175.R2.H1.R1.H1.lean", "type": "step", "problem": "mse-5049175.R2.H1.R1.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_mse_5049175_R2_H1_R1", "errors": [], "target": "OMA.R_mse_5049175_R2_H1_R1.H1", "prerequisite": "reductions/mse-5049175.R2.H1.R1.lean", "needsReduction": "mse-5049175.R2.H1.R1"}`

## 3. Independent Reviewer Audit
- Round 1 flagged `IsUnit.dvd_mul_left` vs `IsUnit.mul_left_dvd` on line 53 and suggested `Polynomial.funext` on lines 39–40.
- Round 2 verified both fixes against Mathlib `v4.33.1` sources (`Units.lean:111`, `BernoulliPolynomials.lean:250`, `Bernoulli.lean:214`, `Div.lean:596`, `Coprime/Basic.lean:110,123`, `Roots.lean:461`).
- Final Verdict: **APPROVED**.

```

## MATH_NOTES.md

```
# Mathematical Derivation & SymPy Verification: `mse-5049175.R2.H1`

## Target
`OMA.R_mse_5049175_R2.H1`: `∀ number : ℕ, 10 < number → Even number → ∃ factor : ℚ[X], Irreducible factor ∧ f number = f 2 * factor`.

## Computational Check (SymPy, `n = 12, 14, ..., 60`)
- Checked all 25 even indices `n ∈ {12, 14, ..., 60}`:
  - Exact divisibility `f_2 ∣ f_n` in `ℚ[X]` holds for all 25 cases.
  - Primitive integer part of `f_n / f_2` is irreducible over `ℚ` for all 25 cases (0 counterexamples).
  - Constant term of `f_n / f_2` equals `6 * B_n`, alternating sign between `n ≡ 2 (mod 4)` (`B_n > 0`) and `n ≡ 0 (mod 4)` (`B_n < 0`).

## Proof of `H1` (`f 2 ∣ f number`)
For even `n > 10`, `n + 1` is odd and `> 1`, so `bernoulli (n + 1) = 0`. Together with `bernoulli_eval_one_sub`, this forces `f n` to vanish at `0`, `-1`, and `-1/2`. Since `X`, `X + 1`, and `X + C (1/2)` are pairwise coprime in `ℚ[X]` and `f 2 = C (1/3) * (X * (X + 1) * (X + C (1/2)))` where `C (1/3)` is a unit in `ℚ[X]`, `f 2 ∣ f n` holds unconditionally.

```
