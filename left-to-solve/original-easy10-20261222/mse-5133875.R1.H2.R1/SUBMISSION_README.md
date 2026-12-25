# mse-5133875.R1.H2.R1 — Full Official Verification Package

- **Lean Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- **Target Theorem**: `OMA.R_mse_5133875_R1_H2_R1.main`
- **File SHA-256**: `8cafe0ed3eefd506e17924b8c39091204357b2dd6a9903011a147aee811dc3a5`

## Verification Results (5/5 Passed)
1. **Real Lean Compilation (`lean reductions/mse-5133875.R1.H2.R1.lean`)**: `EXIT=0`, 0 errors, 0 warnings.
2. **Official Statement Guard (`#oma_guard reduction ...`)**: `EXIT=0` -> `OMA guard: ok`
3. **Axiom Audit (`#print axioms OMA.R_mse_5133875_R1_H2_R1.main`)**: `EXIT=0` -> `'OMA.R_mse_5133875_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
4. **Official Code Lint (`tools/lint.py --code`)**: `EXIT=0` -> `{"ok": true, "checked": ["reductions/mse-5133875.R1.H2.R1.lean"], "errors": []}`
5. **Official Full Catalog Lint (`tools/lint.py <file> data/catalog.json`)**: `EXIT=0` -> `{"file": "reductions/mse-5133875.R1.H2.R1.lean", "type": "reduction", "problem": "mse-5133875.R1.H2.R1", "hypotheses": ["∃ N : ℕ, ∀ n ≥ N, Even n → ∀ k : ℤ,\n    (2 / 3 : ℝ) ^ (n + 1) ≤\n      |(n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k : ℝ) + 1 / 2)|", "∃ N : ℕ, ∀ n ≥ N, Odd n → ∀ k : ℤ,\n    (2 / 3 : ℝ) ^ (n + 1) ≤\n      |(n + 1 : ℝ) * (Real.arctan (2 * Real.pi) / Real.pi) - ((k : ℝ) + 1 / 2)|"], "module": "OMAReductions.R_mse_5133875_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mse_5133875_R1_H2_R1.main", "imports": "OMAReductions.R_mse_5133875_R1", "errors": [], "target": "OMA.R_mse_5133875_R1.H2", "prerequisite": "reductions/mse-5133875.R1.lean", "needsReduction": "mse-5133875.R1"}`
