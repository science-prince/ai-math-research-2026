# Green31.green_31.variants.abelian.R2.H2.R1 审计记录

原包独立审计结论见批次 AUDIT_SUMMARY.md；以下为单项包内记录原文。

## MATH_DERIVATION_AND_AUDIT.md

```
# Mathematical Derivation & Audit: Green31.green_31.variants.abelian.R2.H2.R1

## Target
- **Problem**: `Green31.green_31.variants.abelian.R2.H2` (27 pts, Ben Green's Open Problem 31 — abelian high-rank core)
- **Target Theorem**: `OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R2.H2`

## Unconditional Theorem Proved Inside `R2.H2.R1.lean`
We prove `case_bounded_even_rank_elem_subgroup`: for ANY finite abelian group `G` admitting an injective `AddMonoidHom` `φ : (Fin (2 * k) → ZMod p) →+ G` (`p` prime, `k ≥ 1`) with `|G| ≤ 10000 * p^(2*k)`, there exists `S : Finset G` satisfying `Green31.IsGroupSidon (S : Set G)` and `0.01 * √|G| ≤ |S|`.
- **Characteristic 2 (`p = 2`)**: Using `F = GaloisField 2 k` (`|F| = 2^k`) and `f(x) = ψ(x, x^3)` in `F × F ≃+ (Fin (2*k) → ZMod 2)`, `a + b = c + d` and `a^3 + b^3 = c^3 + d^3` imply `(a + b)(ab - cd) = 0`, giving either `a = b ∧ c = d` (explicitly allowed by `Green31.IsGroupSidon`) or `{a, b} = {c, d}`.
- **Odd prime `p`**: Using `F = GaloisField p k` (`|F| = p^k`) and `f(x) = ψ(x, x^2)`, `2 ≠ 0` in `F` gives `2(a - c)(a - d) = 0`, so `{a, b} = {c, d}`.
- **Unconditionally eliminated families**: ALL `(ZMod 2)^m` (`m ≥ 2`), ALL `(ZMod p)^(2k)`, ALL `(ZMod p)^(2k+1)` (`p ≤ 10000`), and all extensions of index `≤ 10000` (e.g., `(ZMod 2)^12`, `(ZMod 3)^20`, `(ZMod 4)^12`).

## Non-Vacuous Residual Split
- `H1`: `|G| ≤ 80^6` without such bounded-index subgroup (matches `small_estimate` alteration regime in `R2`; witnessed by `(ZMod 4)^14`, `|G| = 4^14 = 268,435,456 ≤ 80^6`, `2500 * L = 40,960,000 < |G|`, max elem abelian subgroup index `2^14 = 16,384 > 10,000`).
- `H2`: `80^6 < |G|` without such bounded-index subgroup (witnessed by `(ZMod 4)^20`).

## Audit & Verification Status
- Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): **PASS (exit 0, 0 errors, 0 warnings)**
- `#print axioms OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.main`: **`[propext, Classical.choice, Quot.sound]`**
- Official `tools/lint.py`: **`"ok": true, "errors": []` (exit 0)**
- Zero `sorry`, zero `native_decide`, zero custom axioms, zero string literals `"`, all helpers `private` inside `section Helpers`.

```

## OFFICIAL_SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or sync your fork of `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `reductions/Green31.green_31.variants.abelian.R2.H2.R1.lean` from this archive into `reductions/Green31.green_31.variants.abelian.R2.H2.R1.lean` in your repository root.
3. Run the official local checks:
   ```bash
   python3 -I tools/lint.py reductions/Green31.green_31.variants.abelian.R2.H2.R1.lean data/catalog.json
   tools/oma.sh check Green31.green_31.variants.abelian.R2.H2.R1
   ```
4. Submit via `tools/oma.sh submit Green31.green_31.variants.abelian.R2.H2.R1` or open a Pull Request to `lefttosolve2/open-math-agents` containing ONLY `reductions/Green31.green_31.variants.abelian.R2.H2.R1.lean`.

```

## VERIFICATION_LOG.txt

```
Lean version: leanprover/lean4:v4.33.1
Command: lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o local_build/OMAReductions/R_Green31_green_31_variants_abelian_R2_H2_R1.olean OMAReductions/R_Green31_green_31_variants_abelian_R2_H2_R1.lean
GREEN31_LEAN_EXIT=0 (0 errors, 0 warnings)

Axioms check:
'OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]

Official lint.py check:
{"file": "reductions/Green31.green_31.variants.abelian.R2.H2.R1.lean", "type": "reduction", "problem": "Green31.green_31.variants.abelian.R2.H2.R1", "module": "OMAReductions.R_Green31_green_31_variants_abelian_R2_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.main", "imports": "OMAReductions.R_Green31_green_31_variants_abelian_R2", "errors": [], "target": "OMA.R_Green31_green_31_variants_abelian_R2.H2"}
GREEN31_LINT_EXIT=0

```
