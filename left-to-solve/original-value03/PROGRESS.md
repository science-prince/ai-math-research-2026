# PROGRESS — lefttosolve_original_value_03_20261222

Updated: 2026-12-22T17:53:00+08:00
Source list: `lefttosolve_original_value_03_20261222.html` (2 open problems)
Official repository: `lefttosolve2/open-math-agents` (Lean `v4.33.1`)

## Summary Table

| # | Problem ID | Points | Official Status | Our Artifact | `tools/lint.py` | Lean `v4.33.1` Kernel | `#print axioms` | Independent Reviewer |
|---|---|---|---|---|---|---|---|---|
| 1 | `mo-342609.R2.H1` | 22 | Open (`404` on `main`, stalled PR `#250488`) | `reductions/mo-342609.R2.H1.R1.lean` | **PASS** (`ok: true, errors: []`) | **PASS** (`exit 0`, `9.54s`, 0 warnings) | `[propext, Classical.choice, Quot.sound]` | **APPROVED** |
| 2 | `oeis-a236397` | 29 | Open (`404` on `main`, stalled PR `#257618`) | `reductions/oeis-a236397.R1.lean` | **PASS** (`ok: true, errors: []`) | **PASS** (`exit 0`, `13.81s`, 0 warnings) | `[propext, Classical.choice, Quot.sound]` | **APPROVED** |

## Kernel Verification Record (Lean v4.33.1, Release `819816b2e0a3`)
- Prerequisite modules built cleanly:
  - `OMAStatements.S_oeis_a236397.olean` (`exit 0`, `17.75s`)
  - `OMAStatements.S_mo_342609.olean` (`exit 0`, `60.77s`)
  - `OMAReductions.R_mo_342609_R2.olean` (`exit 0`, `12.30s`)
- Target reductions compiled & verified cleanly:
  - `OMAReductions.R_mo_342609_R2_H1_R1.olean` (`exit 0`, `9.539s`, 0 errors, 0 warnings)
  - `OMAReductions.R_oeis_a236397_R1.olean` (`exit 0`, `13.807s`, 0 errors, 0 warnings)
- Exact types & axiom audit (`check_axioms.lean`, `exit 0`, `4.037s`):
  - `OMA.R_mo_342609_R2_H1_R1.main : H1 → H2 → H3 → OMA.R_mo_342609_R2.H1`
    `'OMA.R_mo_342609_R2_H1_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `OMA.R_oeis_a236397_R1.main : H1 → H2 → H3 → ∀ (n : ℕ), Even n → maxSunflowerWeight (n + 1) = 2 * maxCapSetSize n`
    `'OMA.R_oeis_a236397_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
