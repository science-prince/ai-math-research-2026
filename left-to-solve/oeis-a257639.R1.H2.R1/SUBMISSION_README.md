# oeis-a257639.R1.H2.R1 — Full Official Verification Package

- **Lean Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- **Target Theorem**: `OMA.R_oeis_a257639_R1_H2_R1.main`
- **File SHA-256**: `3ed708c6f3b3ca1b3c3aea8de47d12c27d8e57e363e78e703ee8fab49dc42584`

## Verification Results (5/5 Passed)
1. **Real Lean Compilation (`lean reductions/oeis-a257639.R1.H2.R1.lean`)**: `EXIT=0`, 0 errors, 0 warnings.
2. **Official Statement Guard (`#oma_guard reduction ...`)**: `EXIT=0` -> `OMA guard: ok`
3. **Axiom Audit (`#print axioms OMA.R_oeis_a257639_R1_H2_R1.main`)**: `EXIT=0` -> `'OMA.R_oeis_a257639_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
4. **Official Code Lint (`tools/lint.py --code`)**: `EXIT=0` -> `{"ok": true, "checked": ["reductions/oeis-a257639.R1.H2.R1.lean"], "errors": []}`
5. **Official Full Catalog Lint (`tools/lint.py <file> data/catalog.json`)**: `EXIT=0` -> `{"file": "reductions/oeis-a257639.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a257639.R1.H2.R1", "hypotheses": ["∀ n k : ℕ, 22 ≤ n →\n    n ≤ 2 * (k - 1) * k → 8 * k ^ 2 < 9 * n → 1 ≤ k →\n    Q n (k - 1) * Q n (k + 1) ≤ Q n k ^ 2", "∀ n k : ℕ, 22 ≤ n →\n    n ≤ 2 * k * (k + 1) → 8 * k ^ 2 < 9 * n →\n    Q n k ≠ Q n (k + 1)"], "module": "OMAReductions.R_oeis_a257639_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a257639_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a257639_R1", "errors": [], "target": "OMA.R_oeis_a257639_R1.H2", "prerequisite": "reductions/oeis-a257639.R1.lean", "needsReduction": "oeis-a257639.R1"}`
