# Research milestones and checked formal targets

- MO 141744: independently kernel-replayed geometry bounds, including the shortest/longest-edge inequality and a Lean-checked restricted region equivalent to the frozen H2. One infinite family passes the earlier arithmetic hypotheses but is excluded by the new region. No proof or disproof of perfect cuboid existence. The exact whitespace-normalized R2 file separately passed the official pinned stock check against the root statement (guard and standard axioms), not the H1/H2 children or upstream review.
- MSE 3202090: the exact R2 candidate passed the pinned stock OMA checker in 174.49 seconds (Lean 4.33.1; statement guard passed; standard axioms only). This is a reduction; both stated hypotheses remain open.
- MO 131787: the exact closure bound proof passed the pinned stock OMA checker in 50.49 seconds (Lean 4.33.1; statement guard passed; standard axioms only). Companion Lean independently proves fixed-closed-shape subset counts, not a classification of all unlabeled tree shapes.

A pinned checker pass is not a statement about upstream CI, review, or merge. The original mathematical problems remain independently tracked.
