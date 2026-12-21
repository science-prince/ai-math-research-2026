# mse-3534503.R3.H1.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过。

## INDEPENDENT_AUDIT_REPORT.md

```
# Independent Reviewer Audit Report: `mse-3534503.R3.H1.R1`

- **Date**: `2026-12-21`
- **Target File**: `/working_dir/c_2226a062d3cdca80/oma_repo/reductions/mse-3534503.R3.H1.R1.lean`
- **Parent Reduction**: `/working_dir/c_2226a062d3cdca80/oma_repo/reductions/mse-3534503.R3.lean` (`OMA.R_mse_3534503_R3.H1`)
- **Verification Log**: `/working_dir/c_2226a062d3cdca80/build_mse3534503/VERIFICATION_LOG.txt`
- **Verdict**: **`PASS`**

---

## 1. Exact Target Preservation
- `OMA.R_mse_3534503_R3.H1`:
  ```lean
  def H1 : Prop :=
    ∀ k : ℕ, 1 ≤ k → ¬ Common (2*k+1) → ∀ m : ℕ,
      ¬ σ 1 ((2*k+1)^2) ∣ ((2*k+1)^2)^m
  ```
- Verified `#check` in `VERIFICATION_LOG.txt`:
  ```lean
  OMA.R_mse_3534503_R3_H1_R1.main :
    OMA.R_mse_3534503_R3_H1_R1.H1 →
    OMA.R_mse_3534503_R3_H1_R1.H2 →
    OMA.R_mse_3534503_R3.H1
  ```
- **Result**: Exact match; target statement is neither altered nor weakened.

## 2. Mathematical Soundness & Non-Triviality
- **`one_prime_impossible`**: For `b.primeFactors = {p}`, `S = ∑_{i=0}^{2 v_p(b)} p^i > 1` divides `σ 1 (b^2) ∣ (b^2)^m`, yet `p ∤ S` (`S ≡ 1 mod p`). Any prime divisor of `S` would have to equal `p`, contradiction. Sound.
- **`two_prime_geom_sum_eq_pow`**: For `b.primeFactors = {p, q}` (`p ≠ q` prime), `S = ∑_{i=0}^{2 v_q(b)} q^i > 1` divides `(b^2)^m` and is coprime to `q`, forcing `S.primeFactors = {p}`, hence `S = p ^ v_p(S)` and `p ∣ S`. Sound.
- **`two_prime_not_dvd_sub_one`** (Lifting the Exponent): Assuming `p ∣ q - 1` (`p` odd prime, `q ≠ p` prime), `q^L - 1 = S * (q - 1)` with `L = 2 v_q(b) + 1 ≥ 3`. `padicValNat.pow_sub_pow` yields `v_p(S) = v_p(L)`. Since `S = p ^ v_p(S)`, `S ∣ L`, so `S ≤ L`, contradicting `geom_sum_gt_length` (`L < S`). Sound and genuinely non-trivial.
- **`two_prime_order_props`**: From `p ∣ S` and `q^L - 1 = S * (q - 1)`, `q^L ≡ 1 (mod p)`, so `ord_p(q) ∣ L` (`L` odd). Hence `ord_p(q)` is odd and nonzero, `≠ 1` by `two_prime_not_dvd_sub_one`, so `ord_p(q) ≥ 3`. Since `ord_p(q) ∣ p - 1`, `p = 3` (`3 ≰ 2`) and `p = 5` (only odd `≥ 3` and `≤ 4` is `3`, and `3 ∤ 4`) are eliminated, proving `7 ≤ p`. Sound.
- **`H1` vs `H2` split (`main`)**: For odd `b = 2k + 1 ≥ 3`, `b.primeFactors.card = 1` is eliminated unconditionally; `card = 2` orders `{a, c}` symmetrically to `p < q` and supplies all proven constraints (`7 ≤ p`, `¬ p ∣ q - 1`, `¬ q ∣ p - 1`, odd orders `≥ 3` dividing local lengths) to `H1`; `card ≥ 3` goes to `H2`. Exhaustive and sound.

## 3. Hygiene, Axioms & Lint Check
- **Forbidden token scan** (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `"`): **CLEAN** (0 hits).
- **Axiom check** (`VERIFICATION_LOG.txt`, `FINAL_COMPILE_EXIT=0`, `AXIOM_EXIT=0`):
  `'OMA.R_mse_3534503_R3_H1_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Lint check** (`python3 -I tools/lint.py reductions/mse-3534503.R3.H1.R1.lean data/catalog.json`, `LINT_EXIT=0`):
  `ok: true`, `errors: []`, `type: "reduction"`, `problem: "mse-3534503.R3.H1.R1"`, `module: "OMAReductions.R_mse_3534503_R3_H1_R1"`, `theorem: "OMA.R_mse_3534503_R3_H1_R1.main"`, `target: "OMA.R_mse_3534503_R3.H1"`.

## 4. Non-Blocking Note
- `H1` and `H2` drop the unused `¬ Common (2 * k + 1)` hypothesis from `OMA.R_mse_3534503_R3.H1` (which is clean and safe; for `H2`, it leaves the ≥ 3-prime case phrased without the `Common` predicate).

## 5. Final Verdict
**`PASS`** — No defects found.

```

## MATH_DERIVATION.md

```
# Mathematical Derivation — `mse-3534503.R3.H1.R1`

## Target Statement (`OMA.R_mse_3534503_R3.H1`)
For every odd integer $b = 2k + 1 \ge 3$ with `¬ Common b`, prove that $\sigma_1(b^2) \nmid (b^2)^m$ for all $m \in \mathbb{N}$.

## Unconditional Eliminations & Branch Split
1. **One-Prime Odd Squares (`one_prime_impossible`)**:
   If $\omega(b) = 1$ ($b = p^a$, $a \ge 1$), then $\sigma_1(b^2) = \sum_{i=0}^{2a} p^i > 1$ and $\sigma_1(b^2) \equiv 1 \pmod p$, so $\sigma_1(b^2)$ has a prime factor $\ne p$ and cannot divide $b^{2m}$.
2. **Two-Prime LTE Obstruction (`two_prime_not_dvd_sub_one`)**:
   If $\omega(b) = 2$ ($b = p^a q^c$ with distinct odd primes $p, q$), then $S_q = \sum_{i=0}^{2c} q^i \mid \sigma_1(b^2) \mid b^{2m}$ and $q \nmid S_q$, forcing $S_q = p^{v_p(S_q)}$ with $S_q > 2c + 1$. If $p \mid (q - 1)$, Lifting the Exponent (`padicValNat.pow_sub_pow`) applied to $q^{2c+1} - 1 = (q - 1) S_q$ yields $v_p(S_q) = v_p(2c + 1)$, forcing $S_q = p^{v_p(2c+1)} \le 2c + 1$, contradiction.
3. **Multiplicative Order & Fermat-Prime Elimination (`two_prime_order_props`)**:
   Since $p \mid S_q$ and $p \nmid (q - 1)$, the multiplicative order $\operatorname{ord}_p(q)$ is an odd divisor $\ge 3$ of both $2c + 1$ and $p - 1$. In particular, $p - 1$ cannot be a power of $2$, eliminating all Fermat primes (including $p = 3$ and $p = 5$) and forcing $7 \le p < q$ symmetrically for both primes.
4. **Residual Partition (`main`)**:
   - **`H1`**: Two-prime odd bases $b = p^a q^c$ with $7 \le p < q$, $p \nmid q - 1$, $q \nmid p - 1$, and both $\operatorname{ord}_p(q), \operatorname{ord}_q(p)$ odd integers $\ge 3$ dividing the respective local geometric-sum lengths.
   - **`H2`**: Odd bases with $\omega(b) \ge 3$ distinct prime factors.

```

## README_SUBMISSION.md

```
# LeftToSolve Official Submission Package — `mse-3534503.R3.H1.R1`

- **Problem URL**: https://lefttosolve.com/p/mse-3534503.R3.H1 (22 pts)
- **Target Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target File Path**: `reductions/mse-3534503.R3.H1.R1.lean`
- **Lean Version**: `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Official Linter**: `python3 -I tools/lint.py reductions/mse-3534503.R3.H1.R1.lean data/catalog.json` → `ok: true, errors: []`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (standard axioms only; zero `sorry`/`admit`/`native_decide`)
- **Independent Reviewer Audit**: **PASS** (see `INDEPENDENT_AUDIT_REPORT.md`)

## How to Submit via PR
1. Fork/clone `lefttosolve2/open-math-agents` and checkout a branch from `main`.
2. Copy `reductions/mse-3534503.R3.H1.R1.lean` into `reductions/mse-3534503.R3.H1.R1.lean` (note: check whether open PR #266055 has been merged; if merged, rename to `R2`).
3. Run `python3 -I tools/lint.py reductions/mse-3534503.R3.H1.R1.lean data/catalog.json` and `lake env lean reductions/mse-3534503.R3.H1.R1.lean`.
4. Open a PR titled `Reduce mse-3534503.R3.H1 (R1)` with `reductions/mse-3534503.R3.H1.R1.lean` as the only changed file.

```

## VERIFICATION_LOG.txt

```
FINAL_COMPILE_EXIT=0
'OMA.R_mse_3534503_R3_H1_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]
OMA.R_mse_3534503_R3_H1_R1.main : OMA.R_mse_3534503_R3_H1_R1.H1 →
  OMA.R_mse_3534503_R3_H1_R1.H2 → OMA.R_mse_3534503_R3.H1
AXIOM_EXIT=0
{"file": "reductions/mse-3534503.R3.H1.R1.lean", "type": "reduction", "problem": "mse-3534503.R3.H1.R1", "hypotheses": ["∀ k m p q : ℕ, 1 ≤ k →\n    (2 * k + 1).primeFactors = {p, q} →\n    p.Prime → q.Prime → 7 ≤ p → p < q →\n    ¬ p ∣ q - 1 → ¬ q ∣ p - 1 →\n    3 ≤ orderOf (q : ZMod p) → Odd (orderOf (q : ZMod p)) →\n    orderOf (q : ZMod p) ∣ 2 * (2 * k + 1).factorization q + 1 →\n    3 ≤ orderOf (p : ZMod q) → Odd (orderOf (p : ZMod q)) →\n    orderOf (p : ZMod q) ∣ 2 * (2 * k + 1).factorization p + 1 →\n    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m", "∀ k m : ℕ, 1 ≤ k → 3 ≤ (2 * k + 1).primeFactors.card →\n    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m"], "module": "OMAReductions.R_mse_3534503_R3_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mse_3534503_R3_H1_R1.main", "imports": "OMAReductions.R_mse_3534503_R3", "errors": [], "target": "OMA.R_mse_3534503_R3.H1", "prerequisite": "reductions/mse-3534503.R3.lean", "needsReduction": "mse-3534503.R3"}
LINT_EXIT=0

```
