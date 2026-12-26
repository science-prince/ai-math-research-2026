# mo-233369.R2.H2.R1 — Full Official Verification Package

- **Lean Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- **Target Theorem**: `OMA.R_mo_233369_R2_H2_R1.main`
- **File SHA-256**: `32548c2c8b898b6e6ff65686d1729ba32686c0e696cdb91a66d8ccbbcd74d612`

## Verification Results (5/5 Passed)
1. **Real Lean Compilation (`lean reductions/mo-233369.R2.H2.R1.lean`)**: `EXIT=0`, 0 errors, 0 warnings.
2. **Official Statement Guard (`#oma_guard reduction ...`)**: `EXIT=0` -> `OMA guard: ok`
3. **Axiom Audit (`#print axioms OMA.R_mo_233369_R2_H2_R1.main`)**: `EXIT=0` -> `'OMA.R_mo_233369_R2_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
4. **Official Code Lint (`tools/lint.py --code`)**: `EXIT=0` -> `{"ok": true, "checked": ["reductions/mo-233369.R2.H2.R1.lean"], "errors": []}`
5. **Official Full Catalog Lint (`tools/lint.py <file> data/catalog.json`)**: `EXIT=0` -> `{"file": "reductions/mo-233369.R2.H2.R1.lean", "type": "reduction", "problem": "mo-233369.R2.H2.R1", "hypotheses": ["∀ (P : ℝ → ℕ → ℕ → ℝ), IsTransitionFunction P →\n    (∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ r : ℕ, P s r r < a) →\n    ∀ i j : ℕ, i ≠ j →\n      ¬ ((∀ s : ℝ, 1 ≤ s → P s i = P s j) ∧\n         (∀ s : ℝ, 1 ≤ s → P s i i + P s j j ≤ 1) ∧\n         (∀ s : ℝ, 0 ≤ s → 0 < P s i i ∧ 0 < P s j j) ∧\n         (P 1 i i ≤ 1 / 2 ∧ P 1 j j ≤ 1 / 2))", "∀ (P : ℝ → ℕ → ℕ → ℝ), IsTransitionFunction P →\n    (∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ r : ℕ, P s r r < a) →\n    ∀ i j : ℕ, i ≠ j →\n      ¬ ((∀ s : ℝ, 1 ≤ s → P s i = P s j) ∧\n         (∀ s : ℝ, 1 ≤ s → P s i i + P s j j ≤ 1) ∧\n         (∀ s : ℝ, 0 ≤ s → 0 < P s i i ∧ 0 < P s j j) ∧\n         (1 / 2 < P 1 i i ∨ 1 / 2 < P 1 j j))"], "module": "OMAReductions.R_mo_233369_R2_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mo_233369_R2_H2_R1.main", "imports": "OMAReductions.R_mo_233369_R2", "errors": [], "target": "OMA.R_mo_233369_R2.H2", "prerequisite": "reductions/mo-233369.R2.lean", "needsReduction": "mo-233369.R2"}`
