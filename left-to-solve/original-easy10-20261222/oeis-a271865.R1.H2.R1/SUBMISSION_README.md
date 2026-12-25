# oeis-a271865.R1.H2.R1 — Full Official Verification Package

- **Lean Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- **Target Theorem**: `OMA.R_oeis_a271865_R1_H2_R1.main`
- **File SHA-256**: `cbbd59926582b50365af8a974b07fa66fb297af61c06cd45e28a5629eb39fd9c`

## Verification Results (5/5 Passed)
1. **Real Lean Compilation (`lean reductions/oeis-a271865.R1.H2.R1.lean`)**: `EXIT=0`, 0 errors, 0 warnings.
2. **Official Statement Guard (`#oma_guard reduction ...`)**: `EXIT=0` -> `OMA guard: ok`
3. **Axiom Audit (`#print axioms OMA.R_oeis_a271865_R1_H2_R1.main`)**: `EXIT=0` -> `'OMA.R_oeis_a271865_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
4. **Official Code Lint (`tools/lint.py --code`)**: `EXIT=0` -> `{"ok": true, "checked": ["reductions/oeis-a271865.R1.H2.R1.lean"], "errors": []}`
5. **Official Full Catalog Lint (`tools/lint.py <file> data/catalog.json`)**: `EXIT=0` -> `{"file": "reductions/oeis-a271865.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a271865.R1.H2.R1", "hypotheses": ["∀ d : ℕ, 0 < d → d % 2 = 1 →\n    ∃ j : ℕ, (List.range j).foldr (fun k y => if y < term k then term k - y else y + 1) (term j) = d", "∀ d : ℕ, 0 < d → d % 2 = 0 →\n    ∃ j : ℕ, (List.range j).foldr (fun k y => if y < term k then term k - y else y + 1) (term j) = d"], "module": "OMAReductions.R_oeis_a271865_R1_H2_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a271865_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a271865_R1", "errors": [], "target": "OMA.R_oeis_a271865_R1.H2", "prerequisite": "reductions/oeis-a271865.R1.lean", "needsReduction": "oeis-a271865.R1"}`
