# False-Step Review Report: `OeisA93818.conjecture.R1.H2`

## Summary
The merged reduction `reductions/OeisA93818.conjecture.R1.lean` (on `main`, Credit: `@dogaozden`) defines the open hypothesis `H2` **without** the primality and oddness hypotheses `p.Prime` and `p ≠ 2` from `OeisA93818.conjecture`:

```lean
-- reductions/OeisA93818.conjecture.R1.lean (lines 19–20)
def H2 : Prop :=
  ∀ p : ℕ, 13 < p → ∃ n > 0, OeisA93818.a n = p
```

Because `H2` quantifies over **all** `p > 13` (including even numbers such as `p = 14`), `OMA.R_OeisA93818_conjecture_R1.H2` is **provably false** (`¬ H2`), even though the underlying root conjecture `OeisA93818.conjecture` (quantifying over odd primes `p`) remains open.

## Counterexample & Mathematical Proof
- **Counterexample**: `p = 14` (`13 < 14`).
- **Proof (`harmonic_num_odd`)**: For every `n ≥ 1`, the numerator of the `n`-th harmonic number `H_n = ∑_{i=1}^n 1/i` (in lowest terms) is **odd**:
  - For `n = 1`, `H_1 = 1`, whose numerator is `1` (odd).
  - For `n ≥ 2`, let `k = ⌊log_2 n⌋ ≥ 1`. Then `2^k` is the unique multiple of `2^k` in `{1, ..., n}`. Writing each `i ∈ {1, ..., n}` as `2^{v_2(i)} · oddPart(i)` and setting `B = ∏_{i=1}^n oddPart(i)` (odd), we have
    $$(2^k B) H_n = B + 2 \sum_{\substack{1 \le i \le n \\ i \ne 2^k}} \frac{2^{k-1} B}{i} = B + 2T,$$
    which is an odd integer. Hence `2^k B · (H_n).num = (B + 2T) · (H_n).den`. Since `2 ∣ 2^k` and `2 ∤ (B + 2T)`, we get `2 ∣ (H_n).den`. By coprimality `(H_n).reduced`, `2 ∤ (H_n).num.natAbs`.
  - Consequently, `2 ∤ a(n) = gcd((H_n).num.natAbs, n!)` for every `n ≥ 1`, so `a(n)` is never `14` (or any even integer `> 13`).

## Machine-Verified Lean 4 Disproof
The attached `OeisA93818.conjecture.R1.H2.disproof.lean` proves `OMA.Disproof_OeisA93818_conjecture_R1_H2.main : ¬ OMA.R_OeisA93818_conjecture_R1.H2` with:
- **Lean version**: `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`), exit code `0`, zero warnings.
- **Zero `sorry`**, **zero `native_decide`**, **zero custom axioms**.
- **Axiom audit**: `#print axioms main` → `[propext, Classical.choice, Quot.sound]`.
- **Independent Reviewer Audit**: APPROVED.

## Recommended Fix
Restore `p.Prime → p ≠ 2 →` in `OMA.R_OeisA93818_conjecture_R1.H2`:
```lean
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → 13 < p → ∃ n > 0, OeisA93818.a n = p
```
and update `main` (`exact h2 p hy0 hy1 hN`), or retire `R1` once step disproofs are enabled (`tools/step-disproofs-enabled`).
