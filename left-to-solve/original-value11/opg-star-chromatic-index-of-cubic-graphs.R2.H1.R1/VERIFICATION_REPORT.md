# Verification Report — `opg-star-chromatic-index-of-cubic-graphs.R2.H1.R1`

- **Date**: 2026-12-25
- **Lean Toolchain**: `leanprover/lean4:v4.33.1`
- **File**: `reductions/opg-star-chromatic-index-of-cubic-graphs.R2.H1.R1.lean` (403 lines, 21,344 bytes)
- **SHA-256**: `c4b1b08dc9843ae518f5c2760aa7c307f2ea986041521d8d06d57af24c925a95`
- **Independent Reviewer Audit**: **PASS** (0 defects; cross-group independent audit confirmed all 7 `private` helpers precede `def H1`, `H1` = 360 chars, `H2` = 358 chars, zero `sorry`/`admit`/`axiom`/`native_decide`, exact target type match).

## 1. Strict Lean Kernel Compilation
Command:
```bash
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o /tmp/oma_olean/OMAReductions/R_opg_star_chromatic_index_of_cubic_graphs_R2_H1_R1.olean work/opg-star-chromatic-index-of-cubic-graphs.R2.H1.R1.lean
```
Result: **Exit code 0** (0 errors, 0 warnings).

## 2. Official OMA Guard & Axiom Check
```text
OMA guard: ok
'OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2_H1_R1.main' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 3. Official `tools/lint.py` Output
```json
{"file": "reductions/opg-star-chromatic-index-of-cubic-graphs.R2.H1.R1.lean", "type": "reduction", "problem": "opg-star-chromatic-index-of-cubic-graphs.R2.H1.R1", "hypotheses": ["∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), 7 ≤ G.edgeSet.ncard → G.Loopless →\n    (∀ v, (G.incidenceSet v).ncard ≤ 3) →\n    (∃ v, (G.incidenceSet v).ncard ≤ 2) →\n    (∃ v, (G.incidenceSet v).ncard = 3) →\n    (∀ e f : G.edgeSet, e ≠ f → ¬ ∃ u v, G.IsLink e.val u v ∧ G.IsLink f.val u v) →\n    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col", "∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), 7 ≤ G.edgeSet.ncard → G.Loopless →\n    (∀ v, (G.incidenceSet v).ncard ≤ 3) →\n    (∃ v, (G.incidenceSet v).ncard ≤ 2) →\n    (∃ v, (G.incidenceSet v).ncard = 3) →\n    (∃ e f : G.edgeSet, e ≠ f ∧ ∃ u v, G.IsLink e.val u v ∧ G.IsLink f.val u v) →\n    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col"], "module": "OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R2_H1_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2_H1_R1.main", "imports": "OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R2", "errors": [], "target": "OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2.H1", "prerequisite": "reductions/opg-star-chromatic-index-of-cubic-graphs.R2.lean", "needsReduction": "opg-star-chromatic-index-of-cubic-graphs.R2"}
```
